import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s33971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1958111) (lf 9002749773083725561864) (lf 57349)) (node (lf 10478020867438799912972) (lf 107214866432040) (lf 1098976173398556722) (lf 10478020867438799912972)) (node (lf 94905178124558541550665754) (lf 954865386053386268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827427) (lf 1004410478170505224) (lf 827427) (lf 827427))) (node (node (lf 9740061028098951421958) (lf 3490079) (lf 7748434228663000907788) (lf 9740061028098951421958)) (node (lf 1351843) (lf 131954482479168) (lf 1351843) (lf 1351843)) (node (lf 12027736546106338197510) (lf 136353669906472) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255266891) (lf 1004413777510744084) (lf 8255266891) (lf 8255266891))) (node (node (lf 44531361882121) (lf 3162451) (lf 882786896194338836) (lf 44531361882121)) (node (lf 4094009381) (lf 927820693310373904) (lf 4094009381) (lf 4094009381)) (node (lf 1513262256791076880) (lf 963865983540789294) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662547) (lf 846770192662364202) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 3506559) (lf 8707755005684329529380) (lf 12282159251)) (node (lf 12416606373) (lf 7895990173451506008088) (lf 12416606373) (lf 12416606373)) (node (lf 14564384981) (lf 1080987063388209216) (lf 14564384981) (lf 14564384981)) (node (lf 16712114393) (lf 1098986074036666436) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1597579) (lf 17249050849) (lf 6936804508817045258248) (lf 1597579)) (node (lf 6936696433977169445004) (lf 4496818220) (lf 1098979471933440056) (lf 6936696433977169445004)) (node (lf 68723839311931) (lf 8265105201110486532124) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 738667311078342668) (lf 1925315) (lf 1925315))) (node (node (lf 2885902347) (lf 3359023) (lf 7305793435686459179020) (lf 2885902347)) (node (lf 56628540137479) (lf 136353670520952) (lf 56628540137479) (lf 56628540137479)) (node (lf 1777801) (lf 1116988373152940076) (lf 1777801) (lf 1777801)) (node (lf 68726792478765) (lf 1004400584444756004) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3422740499) (lf 3539291) (lf 6789149506826970382372) (lf 3422740499)) (node (lf 91277957943849737030778894) (lf 1008885487811166224) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605361344659) (lf 837769590544482358) (lf 133605361344659) (lf 133605361344659)) (node (lf 1675407239156768868) (lf 1004411580500721714) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 84628054252200188107210772) (lf 116561319952400) (lf 6936804525309719674918) (lf 84628054252200188107210772)) (node (lf 16443220133) (lf 963853888912883736) (lf 16443220133) (lf 16443220133)) (node (lf 67626072694859) (lf 9150566958536455831630) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 972888583004946506) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11074084997) (lf 3211529) (lf 6567707499954620760076) (lf 11074084997)) (node (lf 1826977) (lf 95668450885678) (lf 972880879511273532) (lf 1826977)) (node (lf 532543) (lf 837765192095219752) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 1004413776973873164) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997286160605194) (lf 3440955) (lf 738671708118220820) (lf 9887652997286160605194)) (node (lf 2751782921) (lf 1117024662070427760) (lf 2751782921) (lf 2751782921)) (node (lf 1663173) (lf 119852807749676) (lf 1663173) (lf 1663173)) (node (lf 7584211023) (lf 122606553006116) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 3178861) (lf 9002776810074652622884) (lf 1220629)) (node (lf 4362461201) (lf 9150548910053085855760) (lf 4362461201) (lf 4362461201)) (node (lf 16443416773) (lf 1080966172667019322) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 945860937456959544) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 927848735823216664) (lf 7231952432688632627242) (lf 119309428007049)) (node (lf 101717107957911) (lf 8855401009271242670104) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794205) (lf 9150566962934502342742) (lf 1794205) (lf 1794205)) (node (lf 139105067245805) (lf 1098993765584617535) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10134560903) (lf 3178773) (lf 738667310071709708) (lf 10134560903)) (node (lf 2214797329) (lf 1116999922186387510) (lf 1098986069003206724) (lf 2214797329)) (node (lf 1663171) (lf 1135009369000722472) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 747678908379611156) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3342661) (lf 801722102901522452) (lf 5301985295)) (node (lf 129204361715851) (lf 9297861653864642740240) (lf 129204361715851) (lf 129204361715851)) (node (lf 44535523106831) (lf 1080987063388209196) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 1004403883113906214) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 3408249) (lf 7231970443788607258660) (lf 10268876933)) (node (lf 11289668611578869858322) (lf 963853888912687128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804116164807) (lf 981897974504865856) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393817) (lf 972882535489667132) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12550643867) (lf 878301993364799516) (lf 7231952437086679138354) (lf 12550643867)) (node (lf 66524279136297) (lf 1080949679992406044) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 118760074371160) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 630578719991365640) (lf 974959) (lf 974959))))) (node (node (node (node (lf 90119) (lf 8658067577) (lf 747672310303211528) (lf 90119)) (node (lf 103914386186381) (lf 14228676648) (lf 7231970454783723536440) (lf 103914386186381)) (node (lf 138001394393259) (lf 9297996768450533867548) (lf 138001394393259) (lf 138001394393259)) (node (lf 876579) (lf 122604673957896) (lf 876579) (lf 876579))) (node (node (lf 10268778631) (lf 3227941) (lf 6936804511016068513804) (lf 10268778631)) (node (lf 1351717) (lf 116562058567758) (lf 1351717) (lf 1351717)) (node (lf 13893165191) (lf 1117010363385823272) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 972882532805312532) (lf 16846266603) (lf 16846266603))) (node (node (lf 79724190736521) (lf 3359063) (lf 8707754996888236507156) (lf 79724190736521)) (node (lf 7315365933) (lf 1008885487811002384) (lf 7315365933) (lf 7315365933)) (node (lf 50033618214931) (lf 1116988373153087534) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 909820589593149482) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 136352529055779) (lf 8707773020082839044132) (lf 14429905047)) (node (lf 12685041813) (lf 7600878297068635340824) (lf 12685041813) (lf 12685041813)) (node (lf 16711885015) (lf 1135039055815114816) (lf 16711885015) (lf 16711885015)) (node (lf 17249018041) (lf 1004413780866187334) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 872488965) (lf 1157563659344281824) (lf 8707691939896383438856) (lf 872488965)) (node (lf 778273) (lf 14228676652) (lf 7748515319844572790844) (lf 778273)) (node (lf 35738221912093) (lf 95660598984744) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 860280996711710732) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3227955) (lf 8707745985290935238668) (lf 10403029131)) (node (lf 88859811120682653817520134) (lf 1008923977362178134) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519692063694914) (lf 1008906378532012076) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314407980) (lf 860290893927120932) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5570453523) (lf 3440993) (lf 7969741127546529169444) (lf 5570453523)) (node (lf 855780147877691534) (lf 954876380364521488) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 1116992771199598646) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 972882534818578482) (lf 16980549875) (lf 16980549875))) (node (node (lf 119307280507029) (lf 1080953530431176720) (lf 8707691956389057855526) (lf 119307280507029)) (node (lf 1098981675520901284) (lf 1134990677303099416) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14698569931) (lf 981902380738756694) (lf 14698569931) (lf 14698569931)) (node (lf 16846119099) (lf 1098989367538212938) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074183301) (lf 3326217) (lf 666609716033650700) (lf 11074183301)) (node (lf 1826971) (lf 116561320198190) (lf 9002983988851651575868) (lf 1826971)) (node (lf 1564859) (lf 963865983540641832) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 1004418175020449804) (lf 1892455) (lf 1892455))) (node (node (lf 9731940491) (lf 3350935) (lf 9002749779680795328532) (lf 9731940491)) (node (lf 31338833158153) (lf 684626310882066448) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663117) (lf 138546787123244) (lf 1663117) (lf 1663117)) (node (lf 7449927727) (lf 1004421475165995044) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182728842672787832836) (lf 3342701) (lf 7305712384087305895972) (lf 10182728842672787832836)) (node (lf 3020234769) (lf 702645107706527768) (lf 3020234769) (lf 3020234769)) (node (lf 1761367) (lf 1117009268303659066) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 1062954527768805432) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822186296669536392) (lf 981891931351760920) (lf 7305757423382114566186) (lf 7969822186296669536392)) (node (lf 100617327796375) (lf 9150566928849641881624) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843357) (lf 9298167937122211463254) (lf 1843357) (lf 1843357)) (node (lf 141304224719085) (lf 1062972122102333528) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355835527) (lf 3326229) (lf 9002749775282748817420) (lf 13355835527)) (node (lf 6509830161) (lf 963877535123947578) (lf 9002983993249698086980) (lf 6509830161)) (node (lf 178125514752004) (lf 119852807749672) (lf 178125514752004) (lf 178125514752004)) (node (lf 16712081639) (lf 1004400583371014164) (lf 16712081639) (lf 16712081639))) (node (node (lf 13892722831) (lf 3260743) (lf 8707691946493453205524) (lf 13892722831)) (node (lf 1053944578863022218) (lf 837748699420753936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929432590) (lf 1135039055815114796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248952557) (lf 1004411579695415334) (lf 17248952557) (lf 17248952557))) (node (node (lf 14295408773) (lf 3539321) (lf 7748479277853414228004) (lf 14295408773)) (node (lf 12550856883) (lf 783709901133545496) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 1135020364117164096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305946681) (lf 1099000917242314812) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 963877533110681628) (lf 7969822200036403380274) (lf 14698111115)) (node (lf 66524816023577) (lf 837755296490553372) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 666607518017028104) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 6567707497755597504520) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1106053) (lf 8658034801) (lf 8707628889501600137224) (lf 1106053)) (node (lf 10805813397) (lf 131952334995496) (lf 7969876246530466807864) (lf 10805813397)) (node (lf 7010609527555859234970) (lf 1080949679992602652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 1004421473286946824) (lf 1990885) (lf 1990885))) (node (node (lf 10268844169) (lf 3162407) (lf 7231970430594467725324) (lf 10268844169)) (node (lf 10773348923200854310916) (lf 1117005970372755534) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 1117024657037197352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 1062972117538930708) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724123619464) (lf 3211609) (lf 9002920916466635718676) (lf 79724123619464)) (node (lf 59926403915789) (lf 783705504295010320) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953392339) (lf 1008922876441264174) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 1062954526829281322) (lf 2007157) (lf 2007157))) (node (node (lf 48929945346069) (lf 89619861700624) (lf 7969939285930133831716) (lf 48929945346069)) (node (lf 16443138197) (lf 9150404799263056248856) (lf 16443138197) (lf 16443138197)) (node (lf 14564368537) (lf 1008922878588747854) (lf 14564368537) (lf 14564368537)) (node (lf 8389615723) (lf 972886383981690950) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 8707709954294892953608) (lf 1409392645)) (node (lf 188431) (lf 123156241842220) (lf 7453376421863937851452) (lf 188431)) (node (lf 11658900736126696767532) (lf 113254932512808) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7315693605) (lf 1004403881369075724) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3359031) (lf 7969939272735994298380) (lf 13624270987)) (node (lf 1035927981531652258) (lf 1008926174237950042) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 102258876825644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177963) (lf 882795693293994020) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013707411) (lf 3539297) (lf 6789167521225479897124) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 963886878154211344) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416787) (lf 1135023666544738358) (lf 16443416787) (lf 16443416787)) (node (lf 16980582645) (lf 1099000916571226162) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954912905) (lf 878287699444989976) (lf 7969876236634862157862) (lf 88520954912905)) (node (lf 1098981675520786580) (lf 9150512885654113337368) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 120410684874907) (lf 1135024768069632086) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084797) (lf 122610042732624) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1105927) (lf 3195149) (lf 6125057699778824273932) (lf 1105927)) (node (lf 1564815) (lf 1080971124630487086) (lf 7748524331441874059332) (lf 1564815)) (node (lf 96718788228421268288241696) (lf 1135002771930857512) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7986798631) (lf 1062972117002059788) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537279629) (lf 3506497) (lf 6936741465019331723284) (lf 10537279629)) (node (lf 32438613270539) (lf 954846693550129168) (lf 32438613270539) (lf 32438613270539)) (node (lf 15906414733) (lf 131955623329836) (lf 15906414733) (lf 15906414733)) (node (lf 16175194319) (lf 1098983323445657636) (lf 16175194319) (lf 16175194319))) (node (node (lf 1243008891927830532) (lf 3178869) (lf 8707664933691781955620) (lf 1243008891927830532)) (node (lf 7583670289) (lf 7895909108658213191704) (lf 7583670289) (lf 7583670289)) (node (lf 65426915254343) (lf 9150548933142830039098) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130743) (lf 882810542942093372) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378259) (lf 1008913529116033048) (lf 8707709972986590625834) (lf 1946378259)) (node (lf 9076653869361651925142) (lf 9150666008041444212760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980287645) (lf 9150666047623862812768) (lf 16980287645) (lf 16980287645)) (node (lf 16980549869) (lf 1099008064269221996) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 7305658333200028598407) (lf 3375389) (lf 7305676342096147333132) (lf 7305658333200028598407)) (node (lf 10805780625) (lf 113262784528448) (lf 9002983994349209714758) (lf 10805780625)) (node (lf 1745093) (lf 138546787123240) (lf 1745093) (lf 1745093)) (node (lf 1974501) (lf 846758098034458644) (lf 1974501) (lf 1974501))) (node (node (lf 13892706439) (lf 3195211) (lf 7453331363877431509012) (lf 13892706439)) (node (lf 3020251149) (lf 963849490866176016) (lf 3020251149) (lf 3020251149)) (node (lf 1071978770998050958) (lf 954863188238057518) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255348851) (lf 122606687223846) (lf 8255348851) (lf 8255348851))) (node (node (lf 1677910023) (lf 3391869) (lf 7305793448880598712356) (lf 1677910023)) (node (lf 16308986035) (lf 116558433452056) (lf 16308986035) (lf 16308986035)) (node (lf 66526963769431) (lf 131955623329856) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 122608700489796) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15944730714125) (lf 1116999920441557020) (lf 9002857882564526833714) (lf 15944730714125)) (node (lf 12416639129) (lf 981870486713892892) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450596896) (lf 1004392885984198664) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105535) (lf 6125057697579801018376) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138823) (lf 8657969217) (lf 7748434226463977652232) (lf 1138823)) (node (lf 103914386137229) (lf 95668450738220) (lf 7969903268128231079992) (lf 103914386137229)) (node (lf 9224227823600260169882) (lf 9150512887853136592924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1099000913752653832) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3162411) (lf 7748479264659274694668) (lf 2885787659)) (node (lf 25841275035655) (lf 119860996104282) (lf 25841275035655) (lf 25841275035655)) (node (lf 1630345) (lf 95661806960684) (lf 1630345) (lf 1630345)) (node (lf 9224444023324234301610) (lf 1004393987374891044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3359067) (lf 8707809040083765051412) (lf 1204243)) (node (lf 3154436111) (lf 9297996761853464100880) (lf 3154436111) (lf 3154436111)) (node (lf 133604958691475) (lf 8265105211006091182126) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936103172250681444) (lf 1004403883919212594) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 48929945329673) (lf 89619861864464) (lf 9002983975657512042532) (lf 48929945329673)) (node (lf 12416491669) (lf 8264979098121896673304) (lf 12416491669) (lf 12416491669)) (node (lf 136904298930329) (lf 8855401038958056620110) (lf 136904298930329) (lf 136904298930329)) (node (lf 8255135803) (lf 1098987168514957382) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 1062924286098538504) (lf 4630683653)) (node (lf 1319067) (lf 136352529055788) (lf 9002902924058358759484) (lf 1319067)) (node (lf 139100906021021) (lf 123151745122344) (lf 139100906021021) (lf 139100906021021)) (node (lf 1941733) (lf 882782499154460684) (lf 1941733) (lf 1941733))) (node (node (lf 1155085) (lf 3211577) (lf 6567779561946705330196) (lf 1155085)) (node (lf 2751782949) (lf 1135026965952036954) (lf 2751782949) (lf 2751782949)) (node (lf 15772377291) (lf 1135009369000722476) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 909832139095752740) (lf 16980517101) (lf 16980517101))) (node (node (lf 12013756563) (lf 3424615) (lf 7453250307880231714852) (lf 12013756563)) (node (lf 7583686701) (lf 1135023663994601488) (lf 7583686701) (lf 7583686701)) (node (lf 14564368581) (lf 8265123229802647207990) (lf 14564368581) (lf 14564368581)) (node (lf 139104664461525) (lf 1004410481391730744) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119309428007061) (lf 878297595049787416) (lf 9002983976757023670310) (lf 119309428007061)) (node (lf 93694038668630720082395158) (lf 1117009266021957656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794261) (lf 1135030265627770976) (lf 1794261) (lf 1794261)) (node (lf 14020102025499227619436) (lf 972892974609006674) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 4764852231) (lf 3457297) (lf 6936714439023520940044) (lf 4764852231)) (node (lf 2214830105) (lf 927848737836482614) (lf 7748542345840383574084) (lf 2214830105)) (node (lf 614467) (lf 102258876825640) (lf 614467) (lf 614467)) (node (lf 2023655) (lf 860277698713649172) (lf 2023655) (lf 2023655))) (node (node (lf 3154255887) (lf 3195205) (lf 6936777493816350752788) (lf 3154255887)) (node (lf 90068884478223274941366282) (lf 702640709660016656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 1080981565829988396) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 1004396186532397094) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 3309941) (lf 828752496758816804) (lf 14295408787)) (node (lf 7583834129) (lf 783709901133512728) (lf 7583834129) (lf 7583834129)) (node (lf 103366625961301253300994070) (lf 9298167921729048674362) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781943) (lf 909832140706365500) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107127827) (lf 1135014318682636312) (lf 1062942977796210730) (lf 6107127827)) (node (lf 35737953558569) (lf 837755296490520604) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 122607895044152) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 6051162634893771505672) (lf 1056887) (lf 1056887)))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 6789203536828359393292) (lf 22541666230281)) (node (lf 303139) (lf 119859854393408) (lf 1099008059235991632) (lf 303139)) (node (lf 47834057990151) (lf 1080977167783411752) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 882810540257738772) (lf 1925227) (lf 1925227))) (node (node (lf 1140973581) (lf 3211601) (lf 8707709960891962720276) (lf 1140973581)) (node (lf 59926403964965) (lf 1134986279256391696) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412305) (lf 954865387261345838) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 1062972118746890278) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268893331) (lf 3359103) (lf 8707745998485074772004) (lf 10268893331)) (node (lf 133602945163411) (lf 1116976278525018136) (lf 133602945163411) (lf 133602945163411)) (node (lf 1549304248956297302) (lf 1008923970718318656) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130777) (lf 1004421477313478724) (lf 16712130777) (lf 16712130777))) (node (node (lf 33537050976269) (lf 4496654376) (lf 9002893911361545863218) (lf 33537050976269)) (node (lf 136351858475160) (lf 783712101364776988) (lf 136351858475160) (lf 136351858475160)) (node (lf 843877) (lf 860288693024784392) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 7231862342004387381256) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 90117) (lf 1958079) (lf 6789149491433807593480) (lf 90117)) (node (lf 86322065875085) (lf 10939269160) (lf 8707836078174203740210) (lf 86322065875085)) (node (lf 94905178124558541550600218) (lf 8264979100320919928860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 1004411577682149384) (lf 876647) (lf 876647))) (node (node (lf 9740061028098951421956) (lf 3522847) (lf 7969795157547918180364) (lf 9740061028098951421956)) (node (lf 1368227) (lf 136352529055808) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 138552693194792) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 81370236452884) (lf 7181262891) (lf 7181262891))) (node (node (lf 5435957261) (lf 3277139) (lf 7748515297854340235284) (lf 5435957261)) (node (lf 3020201997) (lf 116557896581136) (lf 3020201997) (lf 3020201997)) (node (lf 1513271052884099088) (lf 981880382318706734) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662515) (lf 860290894329774122) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 3539327) (lf 9002902910864219226148) (lf 14429642899)) (node (lf 12416606357) (lf 8264925054926368129048) (lf 12416606357) (lf 12416606357)) (node (lf 119311441764505) (lf 1117015860944044096) (lf 119311441764505) (lf 119311441764505)) (node (lf 16712114361) (lf 1098986069003329604) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597587) (lf 17249018097) (lf 7231952413996934955016) (lf 1597587)) (node (lf 270363) (lf 13086752812) (lf 8707836081472738623544) (lf 270363)) (node (lf 33539064438813) (lf 9150548916650155622428) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 1004392886252634124) (lf 1925283) (lf 1925283))) (node (node (lf 5033517067) (lf 3326257) (lf 882782498147827724) (lf 5033517067)) (node (lf 88858040197222780681601030) (lf 138552693776508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118760544960648) (lf 1135002771930857516) (lf 118760544960648) (lf 118760544960648)) (node (lf 68727060930605) (lf 860288694903832612) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5570224147) (lf 3318163) (lf 6936723459416915230756) (lf 5570224147)) (node (lf 96218744414351) (lf 1080943082922835984) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056162730178) (lf 954865387798216758) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028083) (lf 1004413779524010034) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 84628054252200188107210760) (lf 963877532305375248) (lf 7231952430489609371686) (lf 84628054252200188107210760)) (node (lf 16443220117) (lf 1008889885857677336) (lf 16443220117) (lf 16443220117)) (node (lf 12765696389844703002698) (lf 8855446074954330406990) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16846315707) (lf 972888576562495562) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000375941) (lf 3227913) (lf 6789068428839538032652) (lf 10000375941)) (node (lf 1269911) (lf 107214061174830) (lf 1062952873400860732) (lf 1269911)) (node (lf 516155) (lf 95661806960680) (lf 516155) (lf 516155)) (node (lf 15906676901) (lf 122604942393356) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887652997285959254020) (lf 3506491) (lf 7748371182666264117268) (lf 9887652997285959254020)) (node (lf 31338833174537) (lf 1135039060579942512) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906463941) (lf 123151745286188) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 945860936114782244) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944596496403) (lf 3244397) (lf 6789203550022498926628) (lf 15944596496403)) (node (lf 7583834159) (lf 8265123208911926280208) (lf 7583834159) (lf 7583834159)) (node (lf 14295802005) (lf 1116994970222854202) (lf 14295802005) (lf 14295802005)) (node (lf 8121147479) (lf 1004418177973239864) (lf 8121147479) (lf 8121147479))) (node (node (lf 6789122479188201341064) (lf 116561320017944) (lf 7969822195638356869162) (lf 6789122479188201341064)) (node (lf 135802102669491) (lf 9150548914451132366872) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843413) (lf 9298140915524447191126) (lf 1843413) (lf 1843413)) (node (lf 16980599021) (lf 1098993770618060882) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 7748371178268217606156) (lf 11208302727)) (node (lf 4362346521) (lf 1135014320695902262) (lf 7969939303522319876164) (lf 4362346521)) (node (lf 1728707) (lf 113254932676648) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1004393986301149204) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 3162439) (lf 7969795161945964691476) (lf 9731956875)) (node (lf 837765199679471754) (lf 79167790317584) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 61028197556295) (lf 1117015860944044076) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194641) (lf 860290894061338662) (lf 7584194641) (lf 7584194641))) (node (node (lf 14295441557) (lf 3424633) (lf 7305757420083579682852) (lf 14295441557)) (node (lf 11289920815357227327522) (lf 1008889885857480728) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 118211661586583) (lf 1008919572671742016) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393785) (lf 1004421476776607804) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627475) (lf 107212853215260) (lf 7305739413381651562546) (lf 12550627475)) (node (lf 66524279136281) (lf 1134992876326158364) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 129755190755423) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 7969624018563054534664) (lf 974943) (lf 974943))))) (node (node (node (node (lf 155655) (lf 8658067569) (lf 7969741112153366380552) (lf 155655)) (node (lf 10537361549) (lf 117660831105064) (lf 846777890384609336) (lf 10537361549)) (node (lf 102816351084699) (lf 927827290380304412) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 945830694914506760) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3260709) (lf 828739302619283468) (lf 84122371432581)) (node (lf 10773096719422698307588) (lf 963883583041880142) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503909063) (lf 1080983764853276712) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 1004421474092253204) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417976457) (lf 3424599) (lf 9002902902068126203924) (lf 88520417976457)) (node (lf 7315234829) (lf 1080943082922672144) (lf 7315234829) (lf 7315234829)) (node (lf 12470512453668972421186) (lf 1135002771931004974) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315699) (lf 945860936517435434) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 878285499884830736) (lf 972867685371740196) (lf 1253401)) (node (lf 16443220147) (lf 954863186761662488) (lf 16443220147) (lf 16443220147)) (node (lf 14564384921) (lf 1135043453861691456) (lf 14564384921) (lf 14564384921)) (node (lf 16711884985) (lf 122608834707526) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 7231970428395444469768) (lf 1409359877)) (node (lf 221207) (lf 117658683621420) (lf 7969876248729490063420) (lf 221207)) (node (lf 68723839311917) (lf 100059182366760) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 1004396184787566604) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3277107) (lf 9002893890470824935436) (lf 11476770955)) (node (lf 100617059360903) (lf 1080981571400237142) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175256455500754599946) (lf 1080963973643681836) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788191944845590572) (lf 846766896274964516) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 82814444134824463330082835) (lf 3473761) (lf 8707610890496253411364) (lf 82814444134824463330082835)) (node (lf 1071961176664260774) (lf 7896134284241535614992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564368595) (lf 963886880704348214) (lf 14564368595) (lf 14564368595)) (node (lf 16443662549) (lf 1004421476105519154) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094462601) (lf 1080971122617221136) (lf 846767994779959334) (lf 101715094462601)) (node (lf 1098981675520901268) (lf 954876380901392408) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14698569883) (lf 1008923978503028822) (lf 14698569883) (lf 14698569883)) (node (lf 9298289549712696230074) (lf 1099000918181838922) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13221666949) (lf 3440907) (lf 7969660049559096819724) (lf 13221666949)) (node (lf 1237135) (lf 963877534318641198) (lf 9003074060844199149628) (lf 1237135)) (node (lf 1564855) (lf 1008901980485435432) (lf 1564855) (lf 1564855)) (node (lf 7449927751) (lf 972882532268441612) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537246859) (lf 3375425) (lf 6936723450620822208532) (lf 10537246859)) (node (lf 3825541129) (lf 684626311150501904) (lf 3825541129) (lf 3825541129)) (node (lf 15906463885) (lf 1135020364117164076) (lf 15906463885) (lf 15906463885)) (node (lf 7449731119) (lf 1062954526426628132) (lf 7449731119) (lf 7449731119))) (node (node (lf 1243008891927830546) (lf 3285391) (lf 801730898994544676) (lf 1243008891927830546)) (node (lf 7583670313) (lf 6715317487938654404632) (lf 7583670313) (lf 7583670313)) (node (lf 48934106587207) (lf 1135023666813173818) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130803) (lf 1062972119954849848) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969822190145161576584) (lf 1008889885857439768) (lf 7453331375972059414570) (lf 7969822190145161576584)) (node (lf 135801968418983) (lf 8855446045267516456984) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980385949) (lf 9150666042126304673878) (lf 16980385949) (lf 16980385949)) (node (lf 17249050861) (lf 1098997069152944216) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 11208417415) (lf 3375385) (lf 6936723446222775697420) (lf 11208417415)) (node (lf 6510092321) (lf 1008913531397734458) (lf 9003074065242245660740) (lf 6510092321)) (node (lf 1459221259480481796) (lf 123151745286184) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974503) (lf 860288693830090772) (lf 1974503) (lf 1974503))) (node (node (lf 11745222795) (lf 3293511) (lf 9002839851673342902292) (lf 11745222795)) (node (lf 8633913991695749628042) (lf 79169132494864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 1135043453861691436) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541484) (lf 909832139229970470) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7969840206738331500580) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 819738698689380376) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 117661971955776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710259515480) (lf 1004411581708681284) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698373275) (lf 981891931620196380) (lf 9002839868166017318962) (lf 14698373275)) (node (lf 66524279021593) (lf 85766202294300) (lf 66524279021593) (lf 66524279021593)) (node (lf 70925010280529) (lf 1004384089891045384) (lf 70925010280529) (lf 70925010280529)) (node (lf 2105591) (lf 6936642379230459625480) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1138821) (lf 8658034785) (lf 6936777487219280986120) (lf 1138821)) (node (lf 103914654638221) (lf 131954482479144) (lf 8707746009480191049784) (lf 103914654638221)) (node (lf 9224227824150620029098) (lf 1116978477548437532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 1062924286098661384) (lf 1876163) (lf 1876163))) (node (node (lf 684626317392527492) (lf 3211559) (lf 7305757406889440149516) (lf 684626317392527492)) (node (lf 125355399856260) (lf 1135020368882270286) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630405) (lf 1135039055815114792) (lf 1630405) (lf 1630405)) (node (lf 16846250187) (lf 1098959680724262932) (lf 16846250187) (lf 16846250187))) (node (node (lf 87970662170764) (lf 3277145) (lf 972858889278717972) (lf 87970662170764)) (node (lf 59927477723149) (lf 8855220860888101011472) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092925651) (lf 1080980470479323182) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867123) (lf 1062972119015325738) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 18143619751945) (lf 107212047745040) (lf 8707809048879858073636) (lf 18143619751945)) (node (lf 12685090981) (lf 837753097870065688) (lf 12685090981) (lf 12685090981)) (node (lf 136903762026649) (lf 1117009269645836366) (lf 136903762026649) (lf 136903762026649)) (node (lf 8389615707) (lf 1004421477447696454) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 9002857859474782650376) (lf 2483134469)) (node (lf 778263) (lf 123158389325868) (lf 891816085681651772) (lf 778263)) (node (lf 11658900734477227884572) (lf 14227439656) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7852564549) (lf 846753699987947532) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3424567) (lf 8707836057283482812428) (lf 11476885643)) (node (lf 1035923583015338118) (lf 1008926176385433690) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 116560715268140) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 1004410480049553444) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161191059) (lf 3162467) (lf 6936741473815424745508) (lf 14161191059)) (node (lf 3154485289) (lf 1008922874427998224) (lf 3154485289) (lf 3154485289)) (node (lf 14295916693) (lf 8043744286519220420662) (lf 14295916693) (lf 14295916693)) (node (lf 136905641205973) (lf 860290895269298232) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 119307817394325) (lf 107212584583192) (lf 972868784883367974) (lf 119307817394325)) (node (lf 1499191) (lf 963886878691082264) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1008926177526284378) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926889558125) (lf 129757338239056) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2617319431) (lf 3260685) (lf 6272631652368769122316) (lf 2617319431)) (node (lf 1826959) (lf 1116999921649516590) (lf 7969885260326791331908) (lf 1826959)) (node (lf 1597507) (lf 100059853537320) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 1098983321835044876) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246853) (lf 3522881) (lf 7969759133148945661972) (lf 10537246853)) (node (lf 58827831877675) (lf 8855121781696298680336) (lf 58827831877675) (lf 58827831877675)) (node (lf 1941645) (lf 136353669906476) (lf 1941645) (lf 1941645)) (node (lf 16175194287) (lf 1098968476817285156) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321931657363) (lf 3195253) (lf 9002812838871671652388) (lf 86321931657363)) (node (lf 4362412049) (lf 8264843990133075312664) (lf 4362412049) (lf 4362412049)) (node (lf 48934106488855) (lf 8265123232001670463546) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 1004410481660166204) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378251) (lf 1080971123154092056) (lf 9002857878166480322602) (lf 1946378251)) (node (lf 9076653869361651826838) (lf 9298275989428408090648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072733) (lf 9298276029010826690656) (lf 2072733) (lf 2072733)) (node (lf 139104664527037) (lf 1099008059235991647) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122313) (lf 3391773) (lf 7748398199865981878284) (lf 1122313)) (node (lf 15100813465) (lf 14228414528) (lf 1098989367538090058) (lf 15100813465)) (node (lf 1876165) (lf 116562057609256) (lf 1876165) (lf 1876165)) (node (lf 2040037) (lf 860290892853379092) (lf 2040037) (lf 2040037))) (node (node (lf 13892968591) (lf 3359055) (lf 846758099175309332) (lf 13892968591)) (node (lf 7315234859) (lf 1008885487810969616) (lf 7315234859) (lf 7315234859)) (node (lf 1071978770998018190) (lf 8264961095818015064110) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 1004418176765280294) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691192343) (lf 3416479) (lf 882795692287361060) (lf 3691192343)) (node (lf 16308920467) (lf 963853888912719896) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348761) (lf 136353669906496) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872528070710259286072) (lf 945863679390810175) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 33537051025421) (lf 1135014318951071772) (lf 7305793456577180106802) (lf 33537051025421)) (node (lf 16711622839) (lf 1008892084880769052) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471083827036192) (lf 860278797419986952) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056439) (lf 6272631650169745866760) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 7969795155348894924808) (lf 1204359)) (node (lf 10537312397) (lf 107214061027372) (lf 945857082321141816) (lf 10537312397)) (node (lf 1548349) (lf 1117009266290393116) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 860268902083624972) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3244331) (lf 7969840193544191967244) (lf 5033271307)) (node (lf 30239321546759) (lf 123159530725472) (lf 30239321546759) (lf 30239321546759)) (node (lf 1777861) (lf 116559909863468) (lf 1777861) (lf 1777861)) (node (lf 1941613) (lf 860280998322323492) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3391835) (lf 8707836061681529323540) (lf 1543675923)) (node (lf 7449468967) (lf 927820693310537744) (lf 7449468967) (lf 7449468967)) (node (lf 133605361377491) (lf 9150548926545760272430) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407239156768882) (lf 1004406082942500914) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 48932092846101) (lf 107212047908880) (lf 9003074047650059616292) (lf 48932092846101)) (node (lf 16443187365) (lf 9150422813661565763608) (lf 16443187365) (lf 16443187365)) (node (lf 16711884953) (lf 9150548944137946316878) (lf 16711884953) (lf 16711884953)) (node (lf 16980599027) (lf 1099000917913403462) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630814725) (lf 3326211) (lf 1098953083654373384) (lf 4630814725)) (node (lf 1319063) (lf 138549404860460) (lf 7748542341442337062972) (lf 1319063)) (node (lf 16980091037) (lf 131948911886376) (lf 16980091037) (lf 16980091037)) (node (lf 2007269) (lf 1004410478438940684) (lf 2007269) (lf 2007269))) (node (node (lf 15944059559947) (lf 3277113) (lf 6789140490831622602772) (lf 15944059559947)) (node (lf 31338833174565) (lf 1080987068958376032) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772246155) (lf 113254932676652) (lf 15772246155) (lf 15772246155)) (node (lf 16980484325) (lf 909817291058266148) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161240211) (lf 3506535) (lf 765702101975515172) (lf 14161240211)) (node (lf 4362461225) (lf 8043744265628499492880) (lf 4362461225) (lf 4362461225)) (node (lf 16443449557) (lf 927843783054721082) (lf 16443449557) (lf 16443449557)) (node (lf 16980549861) (lf 1004411580903374904) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349897) (lf 878301993096364056) (lf 6936777505910978658346) (lf 101715631349897)) (node (lf 93696104730989123407855638) (lf 1135023664531472408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980336853) (lf 1135043459767304312) (lf 16980336853) (lf 16980336853)) (node (lf 14020102025499227619388) (lf 1004421478253002834) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 2617434119) (lf 3391763) (lf 7231862344203410636812) (lf 2617434119)) (node (lf 2214830097) (lf 116561320263734) (lf 7969903274725300846660) (lf 2214830097)) (node (lf 680003) (lf 116560715268136) (lf 680003) (lf 680003)) (node (lf 1892551) (lf 738671709124853780) (lf 1892551) (lf 1892551))) (node (node (lf 5301739535) (lf 3227973) (lf 7231925398996240449556) (lf 5301739535)) (node (lf 90068884532266470469812234) (lf 6862891436130552741904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806795) (lf 1117010363385823276) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911023) (lf 860285396503117862) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657349) (lf 3342709) (lf 7969822192339821985828) (lf 86321931657349)) (node (lf 11216124835161132335120) (lf 819738698689347608) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 103367511432038939215151126) (lf 9298276008120105762874) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 103360469008444) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 107212853018652) (lf 8707836073776157229098) (lf 6107389979)) (node (lf 35737953558553) (lf 85766202261532) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 122608700391487) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 6789032397843495747592) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9739988966106397196292) (lf 3359007) (lf 6936777489418304241676) (lf 9739988966106397196292)) (node (lf 319523) (lf 123156241842240) (lf 9002984000946279481426) (lf 319523)) (node (lf 56630151012359) (lf 117661971955752) (lf 56630151012359) (lf 56630151012359)) (node (lf 7315742795) (lf 1004410478975811604) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361898505) (lf 3244369) (lf 9002857866071852417044) (lf 44531361898505)) (node (lf 33538124898317) (lf 783705503087034384) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434513) (lf 8264979110216524578862) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 1098983323579875366) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268893319) (lf 3383707) (lf 7453376408669798318116) (lf 10268893319)) (node (lf 133603213598867) (lf 1134990677302935576) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549291054346977304) (lf 1080981565829988416) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16712130745) (lf 1062957277017636932) (lf 16712130745) (lf 16712130745))) (node (node (lf 10478020867438799962132) (lf 13086588968) (lf 9002902918560800620594) (lf 10478020867438799962132)) (node (lf 1531963) (lf 954858788983521308) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 1004403881100640264) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 738665111048454152) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 155653) (lf 9445859000902036996286) (lf 6936723444023752441864) (lf 155653)) (node (lf 103914386186389) (lf 13086752808) (lf 9002983983354093436978) (lf 103914386186389)) (node (lf 103916399648939) (lf 8855274910680699322396) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 909801897895477256) (lf 942183) (lf 942183))) (node (node (lf 84122371432583) (lf 3178789) (lf 8707664920497642422284) (lf 84122371432583)) (node (lf 1400995) (lf 138549404860480) (lf 1400995) (lf 1400995)) (node (lf 14430101703) (lf 1008923970718318632) (lf 14430101703) (lf 14430101703)) (node (lf 109412288176133265261412394) (lf 122605479264276) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957257) (lf 3293523) (lf 8707745989688981749780) (lf 5435957257)) (node (lf 7315234853) (lf 963849490866208784) (lf 7315234853) (lf 7315234853)) (node (lf 1513271053890756624) (lf 1008901980485582894) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880275) (lf 882810541734133802) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 14228676643) (lf 7748542328248197529636) (lf 12282159239)) (node (lf 16443187379) (lf 9150368770466037219352) (lf 16443187379) (lf 16443187379)) (node (lf 15101272279) (lf 1135030259721961536) (lf 15101272279) (lf 15101272279)) (node (lf 136905641107641) (lf 1099000917779185732) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 7158066364012550996100) (lf 17249018081) (lf 828737103596027912) (lf 7158066364012550996100)) (node (lf 270359) (lf 113262784528428) (lf 7305793462074738245692) (lf 270359)) (node (lf 68723570860077) (lf 9298167905236374257692) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 860278797688422412) (lf 1990851) (lf 1990851))) (node (node (lf 80396297311661228071944203) (lf 3162419) (lf 7748515293456293724172) (lf 80396297311661228071944203)) (node (lf 88859811120685952419553314) (lf 981902379597906006) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 100059853537324) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 1004403882979688484) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3422773267) (lf 3375457) (lf 7231871364596804927524) (lf 3422773267)) (node (lf 131403384971431) (lf 1116971880478670864) (lf 131403384971431) (lf 131403384971431)) (node (lf 8043744303020015894674) (lf 116560446881846) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320661) (lf 122607492530226) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 84628054252200188107194376) (lf 981891930814890000) (lf 828753596270444582) (lf 84628054252200188107194376)) (node (lf 16443023509) (lf 1080947480969347096) (lf 16443023509) (lf 16443023509)) (node (lf 12765696389844703002650) (lf 9150593980134220103758) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846250203) (lf 1004421477716131914) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11074117765) (lf 3260681) (lf 6936642381429482881036) (lf 11074117765)) (node (lf 1269903) (lf 927848737299611694) (lf 8707809062073997606972) (lf 1269903)) (node (lf 516151) (lf 927837185984806952) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 945860934504169484) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652997286160605188) (lf 3522875) (lf 7969732111551181389844) (lf 9887652997286160605188)) (node (lf 3825541157) (lf 1135043458626453624) (lf 3825541157) (lf 3825541157)) (node (lf 13624713357) (lf 131948912050220) (lf 13624713357) (lf 13624713357)) (node (lf 7449960527) (lf 1004418176631062564) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944596496389) (lf 3260781) (lf 6936777502612443775012) (lf 15944596496389)) (node (lf 7583686673) (lf 9150593946049359642640) (lf 7583686673) (lf 7583686673)) (node (lf 16443416725) (lf 1135009369000771642) (lf 16443416725) (lf 16443416725)) (node (lf 8121147447) (lf 972882535221231672) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969714099905612644488) (lf 963859940656201752) (lf 8707691958588081111082) (lf 7969714099905612644488)) (node (lf 101717107859607) (lf 9298122867041077215256) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101239453) (lf 8855446079352376918102) (lf 15101239453) (lf 15101239453)) (node (lf 139105067180221) (lf 1099000918718709842) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 7969732107153134878732) (lf 13355786375)) (node (lf 6509830169) (lf 107214866481210) (lf 9002956971651933814852) (lf 6509830169)) (node (lf 1613893) (lf 14227603496) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 860280997248581652) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3211591) (lf 8707664924895688933396) (lf 9731956871)) (node (lf 1053944579064422562) (lf 783705503087001616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 43435743043599) (lf 1135030259721961516) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132323242064) (lf 882810541465698342) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10537312389) (lf 3449251) (lf 7453331372673524531236) (lf 10537312389)) (node (lf 11289920813158002606098) (lf 1080947480969150488) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061571270) (lf 1080977167783411776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621122649) (lf 1062954528037240892) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14698111123) (lf 927848736091652124) (lf 828760193340211250) (lf 14698111123)) (node (lf 35737953443865) (lf 783712100156801052) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827031) (lf 630578720997998600) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 8707493781512778776584) (lf 909407) (lf 909407))))) (node (node (node (node (lf 155659) (lf 8658067553) (lf 8707610875103090622472) (lf 155659)) (node (lf 12684861595) (lf 119859854393384) (lf 8707709980683172020280) (lf 12684861595)) (node (lf 138001260109995) (lf 116558702051356) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1004418174752014344) (lf 1892581) (lf 1892581))) (node (node (lf 9731907717) (lf 3309861) (lf 7969822179145682452492) (lf 9731907717)) (node (lf 88255274378863047984037892) (lf 1008919579315667022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036103) (lf 1080987063388209192) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 1062930883168165908) (lf 15906726059) (lf 15906726059))) (node (node (lf 720655664502898824) (lf 3490135) (lf 909808493958610964) (lf 720655664502898824)) (node (lf 33538124849165) (lf 1116971880478507024) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470512451469747699730) (lf 8265069182209072152622) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16309182643) (lf 1004418177033715754) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 878287698908119056) (lf 1062939679261327396) (lf 13745439023113)) (node (lf 12013838485) (lf 7896026202248525037592) (lf 12013838485) (lf 12013838485)) (node (lf 15101272277) (lf 963886882314960974) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302812229816) (lf 945864779774967878) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 846751502105542664) (lf 2483101701)) (node (lf 221199) (lf 117660831105068) (lf 8707746011679214305340) (lf 221199)) (node (lf 68723839311901) (lf 102258474057768) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 1004400582834143244) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3309875) (lf 972854491232206860) (lf 13624254603)) (node (lf 127005875364007) (lf 1117010368419266646) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 1116992771199516716) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314358828) (lf 1004406082002976804) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10134659219) (lf 3490145) (lf 9002758795676143108132) (lf 10134659219)) (node (lf 1071961176664260750) (lf 8265069165716397735952) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307530389) (lf 1080980471016194102) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104933028069) (lf 1062972119552196658) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 119307280507017) (lf 1116999919636250640) (lf 7969840207837843128358) (lf 119307280507017)) (node (lf 1098979476094877844) (lf 7896134288639582126104) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 16846119115) (lf 1080981572541087830) (lf 16846119115) (lf 16846119115)) (node (lf 2072701) (lf 122609640030288) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3522827) (lf 8707529812508821061644) (lf 13221798021)) (node (lf 1564823) (lf 1008901984982138926) (lf 7453376426261984362564) (lf 1564823)) (node (lf 1564847) (lf 1080959575597105192) (lf 1564847) (lf 1564847)) (node (lf 7449927719) (lf 1004421473555382284) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 3408193) (lf 8707610881700160389140) (lf 86321394720901)) (node (lf 1400875) (lf 6715299469142098378768) (lf 1400875) (lf 1400875)) (node (lf 1941701) (lf 117661971955756) (lf 1941701) (lf 1941701)) (node (lf 16175194347) (lf 1062939679261450276) (lf 16175194347) (lf 16175194347))) (node (node (lf 1243006692703223812) (lf 3457393) (lf 7748434241857140441124) (lf 1243006692703223812)) (node (lf 4362444817) (lf 6862891440528599253016) (lf 4362444817) (lf 4362444817)) (node (lf 65426915254355) (lf 8043744288718243676218) (lf 65426915254355) (lf 65426915254355)) (node (lf 16712130791) (lf 1098983324787834936) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161560200) (lf 1008895936929988632) (lf 846770193803214890) (lf 7969822190145161560200)) (node (lf 7010591510958326464662) (lf 9150593950447406153752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2072789) (lf 9298276023513268551766) (lf 2072789) (lf 2072789)) (node (lf 141304224653501) (lf 1098997064119607384) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355901063) (lf 3424537) (lf 8707610877302113878028) (lf 13355901063)) (node (lf 10805813401) (lf 1080971125435793466) (lf 972886377069412422) (lf 10805813401)) (node (lf 1459221259480481796) (lf 131948912050216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2040039) (lf 828743701672427540) (lf 2040039) (lf 2040039))) (node (node (lf 13892706443) (lf 3342663) (lf 7231970434992514236436) (lf 13892706443)) (node (lf 3020251173) (lf 927820693310341136) (lf 3020251173) (lf 3020251173)) (node (lf 1071978770998051014) (lf 6863008546213539004462) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 1004413778718703654) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 3219847) (lf 8707709969688055742500) (lf 1237015)) (node (lf 16308953267) (lf 837753097467297816) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 119860995244096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 909834883244310596) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043618171440365453450) (lf 1008913529384468508) (lf 7748479285549995622450) (lf 8043618171440365453450)) (node (lf 11511056563710617518104) (lf 116558701887516) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12987084341976450662480) (lf 860277697908342792) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 2105583) (lf 8707529810309797806088) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1204357) (lf 8658034753) (lf 7305712368694143107080) (lf 1204357)) (node (lf 10805813389) (lf 136352529055784) (lf 891813886658396216) (lf 10805813389)) (node (lf 9224227824150620029082) (lf 1134992876326354972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 1062972116733624328) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3309863) (lf 7453331359479384997900) (lf 1138699)) (node (lf 1368103) (lf 117661972848726) (lf 1368103) (lf 1368103)) (node (lf 1777863) (lf 819750793317302316) (lf 1777863) (lf 1777863)) (node (lf 16846250155) (lf 1099000914557960212) (lf 16846250155) (lf 16846250155))) (node (node (lf 87970662170760) (lf 3293529) (lf 1062930883168305172) (lf 87970662170760)) (node (lf 1433647) (lf 819734301314039824) (lf 1433647) (lf 1433647)) (node (lf 118211795902611) (lf 1135023666007867438) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867109) (lf 1098983323848310826) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 31338296188949) (lf 878297594512916496) (lf 9002956954059747770404) (lf 31338296188949)) (node (lf 12685090965) (lf 954865385784950808) (lf 12685090965) (lf 12685090965)) (node (lf 16711950553) (lf 8043744299713359953998) (lf 16711950553) (lf 16711950553)) (node (lf 8389615675) (lf 1062958370959122502) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 9002893888271801679880) (lf 4630618117)) (node (lf 778255) (lf 131954482479148) (lf 7748524327043827548220) (lf 778255)) (node (lf 12685107357) (lf 117653515894824) (lf 12685107357) (lf 12685107357)) (node (lf 7852564517) (lf 860290892316508172) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624369291) (lf 3506487) (lf 9003074034455920082956) (lf 13624369291)) (node (lf 1035927981061849222) (lf 1080983770423492698) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 1080966172666970156) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 891817740586237988) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 3228003) (lf 7231889378995314442276) (lf 12013723795)) (node (lf 4362461229) (lf 1080980468466057232) (lf 4362461229) (lf 4362461229)) (node (lf 117112149942421) (lf 8265105215404137693238) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712114405) (lf 1004406083345154104) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715094446217) (lf 89620398571544) (lf 1062940778772955174) (lf 101715094446217)) (node (lf 31339772796967) (lf 1008922874964869144) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843419) (lf 1080987070099226720) (lf 1843419) (lf 1843419)) (node (lf 70926889558077) (lf 134155384815696) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 6567779557548658819084) (lf 4764803079)) (node (lf 8191210140627507527822) (lf 1135014320159031342) (lf 9002902928456405270596) (lf 8191210140627507527822)) (node (lf 565315) (lf 1080963973643681832) (lf 565315) (lf 565315)) (node (lf 13208400242012120989734) (lf 1098955282677751820) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 702640716170477700) (lf 3547567) (lf 8707628896098669903892) (lf 702640716170477700)) (node (lf 90067113590792198824411146) (lf 9150269686876188377104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129755929673868) (lf 138552693194796) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943823) (lf 1099000915631702052) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268876947) (lf 3228021) (lf 6936804524210208047140) (lf 10268876947)) (node (lf 7583834153) (lf 9297861658262689251352) (lf 7583834153) (lf 7583834153)) (node (lf 65426781003847) (lf 9150566947541339553850) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 891816085010505788) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 1116976278524944408) (lf 7969876238833885413418) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 85764860084252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266031145116) (lf 122604673818632) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 16980549821) (lf 1099008066416705644) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13745036271623) (lf 3440925) (lf 7969759128750899150860) (lf 13745036271623)) (node (lf 15100813457) (lf 14228676672) (lf 9002983996548232970314) (lf 15100813457)) (node (lf 1630279) (lf 963883575726948392) (lf 1630279) (lf 1630279)) (node (lf 2040049) (lf 846758100181942292) (lf 2040049) (lf 2040049))) (node (node (lf 1187857) (lf 3457359) (lf 7748479269057321205780) (lf 1187857)) (node (lf 33538124898341) (lf 1080943082922639376) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 9297978763947629002798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 1004421475300212774) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838675991) (lf 3506557) (lf 7748515306650433257508) (lf 5838675991)) (node (lf 102816619585683) (lf 1008889885857513496) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882073) (lf 138552693194816) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872528070710125068344) (lf 1004418178778546244) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 18143888187405) (lf 2953117731) (lf 7748515314347014651954) (lf 18143888187405)) (node (lf 136901614297241) (lf 1080949679992438812) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272225) (lf 1004393985495842824) (lf 15101272225) (lf 15101272225)) (node (lf 2056431) (lf 6789140484234552836104) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1597575) (lf 17249050873) (lf 8707664918298619166728) (lf 1597575)) (node (lf 12684861589) (lf 100066497314860) (lf 972878680488017976) (lf 12684861589)) (node (lf 35738222026797) (lf 1135023664799907868) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 1004384090159480844) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3260715) (lf 8707709956493916209164) (lf 2885804043)) (node (lf 56628540153895) (lf 123159530987616) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564237449) (lf 1008901980485435436) (lf 14564237449) (lf 14564237449)) (node (lf 68727060930667) (lf 1004396186398179364) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422724115) (lf 3440987) (lf 9003074038853966594068) (lf 3422724115)) (node (lf 25841409253391) (lf 116557896744976) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953375891) (lf 9150593962542034059310) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675405039932162148) (lf 882810542271004722) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 48932092846089) (lf 927820693310300176) (lf 6936741474914936373286) (lf 48932092846089)) (node (lf 16443187349) (lf 9297996766251510611992) (lf 16443187349) (lf 16443187349)) (node (lf 9150593986187843240088) (lf 9298122896727891165262) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 16980599019) (lf 122609103142986) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 8707836055084459556872) (lf 9463472261)) (node (lf 1319055) (lf 138551552344108) (lf 8707773033276978577468) (lf 1319055)) (node (lf 138551150198940) (lf 136347495268392) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876165) (lf 1004411577950584844) (lf 1876165) (lf 1876165))) (node (node (lf 24740957921293) (lf 3359035) (lf 6936714443421567451156) (lf 24740957921293)) (node (lf 22542605918217) (lf 1117015865977405536) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 14227603500) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 1004413778584485924) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161436819) (lf 3539303) (lf 7969759141945038684196) (lf 14161436819)) (node (lf 3154452497) (lf 8265105194513416765456) (lf 3154452497) (lf 3154452497)) (node (lf 14564368533) (lf 116560715317306) (lf 14564368533) (lf 14564368533)) (node (lf 16980549845) (lf 1004413779926663224) (lf 16980549845) (lf 16980549845))) (node (node (lf 119307817394313) (lf 89620398735384) (lf 9002812842170206535722) (lf 119307817394313)) (node (lf 93696104730989123407757334) (lf 8043744270026546003992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698586269) (lf 8265123247394833252438) (lf 14698586269) (lf 14698586269)) (node (lf 14020102025499227553852) (lf 1062964968028889170) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 4765048839) (lf 3424531) (lf 7305649320498383061004) (lf 4765048839)) (node (lf 4362346525) (lf 1008913531129298998) (lf 972885277557784644) (lf 4362346525)) (node (lf 1614019) (lf 1008908577555300392) (lf 1614019) (lf 1614019)) (node (lf 1892519) (lf 1004392886789505044) (lf 1892519) (lf 1892519))) (node (node (lf 5301723147) (lf 3260741) (lf 7305712375291212873748) (lf 5301723147)) (node (lf 102816082649227) (lf 702640711002193936) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139599) (lf 1135024762163740716) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040714415) (lf 1004400584578973734) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537345173) (lf 3252619) (lf 8707691955289546227748) (lf 10537345173)) (node (lf 1466419) (lf 83567179005976) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 116562057609280) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9150697582724241866934) (lf 945860937725395004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 89620667007004) (lf 9002983978956046925866) (lf 10537361555)) (node (lf 66524816023607) (lf 116558701854748) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 107764958093380) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 6936606350433440595976) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9740061023700435124228) (lf 3408159) (lf 7231925394598193938444) (lf 9740061023700435124228)) (node (lf 352291) (lf 123158389325888) (lf 352291) (lf 352291)) (node (lf 12027736550504854511682) (lf 123159530176552) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742763) (lf 891794096455729172) (lf 7315742763) (lf 7315742763))) (node (node (lf 18143082815497) (lf 3293521) (lf 7305793440084505690132) (lf 18143082815497)) (node (lf 59927477723179) (lf 819734300642869264) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192721) (lf 927837185984954414) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 1099000915765919782) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282175639) (lf 3408255) (lf 7748524313849688014884) (lf 12282175639)) (node (lf 8929061901273685835922) (lf 6715398552731947221016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486510616) (lf 1117010363385823296) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17249018101) (lf 1062957271447494724) (lf 17249018101) (lf 17249018101))) (node (node (lf 10478020867438799962124) (lf 95668450738216) (lf 9002920932959310135346) (lf 10478020867438799962124)) (node (lf 33539064487979) (lf 954863187030097948) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 1004406080123928584) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 7969732104954111623176) (lf 2023647) (lf 2023647)))))) (node (node (node (node (node (lf 286725) (lf 2105473) (lf 7231871349203642138632) (lf 286725)) (node (lf 10537361557) (lf 113262784528424) (lf 9003074055346641010738) (lf 10537361557)) (node (lf 103916399583387) (lf 9150422815860589019164) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 1004413776705437704) (lf 942187) (lf 942187))) (node (node (lf 9731907719) (lf 3195173) (lf 9002812825677532119052) (lf 9731907719)) (node (lf 1466531) (lf 138551552344128) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 1080981565829988392) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 1004418175557320724) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907356971112272592904) (lf 3342675) (lf 9002893894868871446548) (lf 82209907356971112272592904)) (node (lf 4094009357) (lf 981863889644126224) (lf 4094009357) (lf 4094009357)) (node (lf 1728595) (lf 1080959575597252654) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 1004410480452206634) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 123158389325859) (lf 7969903257133114802212) (lf 14429642887)) (node (lf 12685041829) (lf 819738699360550936) (lf 12685041829) (lf 12685041829)) (node (lf 123709622509721) (lf 1117024657037197376) (lf 123709622509721) (lf 123709622509721)) (node (lf 17249018073) (lf 909835982755938374) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 1089541) (lf 17248952545) (lf 7969822176946659196936) (lf 1089541)) (node (lf 516129) (lf 14228414508) (lf 882808886426894396) (lf 516129)) (node (lf 68723570860061) (lf 9298275991627431346204) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1004393985764278284) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3195187) (lf 7969876222341210996748) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 1008923975214694486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081278475) (lf 116560446799916) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429734148749317144620) (lf 846766894127480868) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5570256915) (lf 3408225) (lf 747687703466000420) (lf 5570256915)) (node (lf 131403384938639) (lf 1134986279256588304) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206032956583854226) (lf 1080963973643763766) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114419) (lf 1004418177570586674) (lf 16712114419) (lf 16712114419))) (node (node (lf 84122774184073) (lf 1008913528579162128) (lf 7969822193439333613606) (lf 84122774184073)) (node (lf 846777896962130068) (lf 1116976278525181976) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 12765696389844702937114) (lf 9298276019115222040654) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846250171) (lf 1062960569982378058) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 3293449) (lf 7453151215494289850380) (lf 13221601413)) (node (lf 1564827) (lf 116559910035502) (lf 8707836083671761879100) (lf 1564827)) (node (lf 516143) (lf 116559909863464) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 945832893937762316) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720907) (lf 3277117) (lf 8707601874500905631764) (lf 86321394720907)) (node (lf 2751766537) (lf 5756068777307456864272) (lf 2751766537) (lf 2751766537)) (node (lf 1941707) (lf 136347495432236) (lf 1941707) (lf 1941707)) (node (lf 7449927759) (lf 972882533879054372) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182728842672787832836) (lf 3309933) (lf 7231925407792333471780) (lf 10182728842672787832836)) (node (lf 4362444841) (lf 9150666003643397701648) (lf 4362444841) (lf 4362444841)) (node (lf 9002984002601856041108) (lf 1008922877246570554) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 1004421476508172344) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822190145161576596) (lf 963877532842246168) (lf 7231970447087142141994) (lf 7969822190145161576596)) (node (lf 135802102669479) (lf 8265123213309972791320) (lf 135802102669479) (lf 135802102669479)) (node (lf 2072801) (lf 9150593984532266614870) (lf 2072801) (lf 2072801)) (node (lf 16980598973) (lf 1062968272133914712) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11208351879) (lf 3293461) (lf 8707601870102859120652) (lf 11208351879)) (node (lf 4362346513) (lf 116561320296506) (lf 8707836088069808390212) (lf 4362346513)) (node (lf 178127595151426) (lf 117653516058664) (lf 178127595151426) (lf 178127595151426)) (node (lf 15503777959) (lf 801722103908155412) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 3227975) (lf 9002812830075578630164) (lf 11745239183)) (node (lf 1053937981793255562) (lf 819734300642836496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644900102929465358) (lf 1117024657037197356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194349) (lf 1004410480183771174) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295474325) (lf 3506553) (lf 846766895268331556) (lf 14295474325)) (node (lf 11289920815357025861650) (lf 1116976278524985368) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191327264458147414166) (lf 1117005965339246656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926621122617) (lf 1098983325056270396) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12550627467) (lf 116561320050716) (lf 7748461271151486107698) (lf 12550627467)) (node (lf 66524816023593) (lf 819740897712635932) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 1004379691844468744) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 6051198663690790535176) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067521) (lf 6936741458422261956616) (lf 77978150488493595035746308)) (node (lf 88521223348365) (lf 123158389325864) (lf 882806687403638840) (lf 88521223348365)) (node (lf 138001260044443) (lf 1008892084880932892) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 972882532000006152) (lf 1925349) (lf 1925349))) (node (node (lf 10268778629) (lf 3326245) (lf 8707691942095406694412) (lf 10268778629)) (node (lf 10773348921001831055364) (lf 1080977173353726030) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 1117015860944044072) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 1062930883168428052) (lf 16040943819) (lf 16040943819))) (node (node (lf 720655664502898824) (lf 3539287) (lf 8707773011286746021908) (lf 720655664502898824)) (node (lf 59927477723173) (lf 1134986279256424464) (lf 59927477723173) (lf 59927477723173)) (node (lf 12470512453668770955282) (lf 981901278676992046) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9224480056519836713138) (lf 972882534281707562) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301653) (lf 107212047712272) (lf 1098968476817162276) (lf 31337759301653)) (node (lf 16443138213) (lf 8264961083723387158552) (lf 16443138213) (lf 16443138213)) (node (lf 16711885013) (lf 981901280824475726) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 1004418178912763974) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 7969840191345168711688) (lf 4630585349)) (node (lf 778267) (lf 119859854393388) (lf 9002893916859104002108) (lf 778267)) (node (lf 68723570745373) (lf 4295327784) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 860288693293219852) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3326259) (lf 1062926485121794060) (lf 11476787339)) (node (lf 819750800901554310) (lf 1135024766928781398) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328519691862294538) (lf 1135007169977434156) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 882810541331480612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403094675) (lf 3514795) (lf 6567806592340562624548) (lf 10403094675)) (node (lf 1071961176664227982) (lf 9150512881256066826256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 1117009268035223606) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028053) (lf 1098983324385181746) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119309428007063) (lf 1135014318145765392) (lf 8707709970787567370278) (lf 119309428007063)) (node (lf 1098981675118133396) (lf 8265069170114444247064) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14698504347) (lf 1117010369560117334) (lf 14698504347) (lf 14698504347)) (node (lf 68727732084845) (lf 118760074313808) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 7231862348606289805445) (lf 3178765) (lf 9002677717688710758412) (lf 7231862348606289805445)) (node (lf 1826967) (lf 1008913530592428078) (lf 891820483728162884) (lf 1826967)) (node (lf 4362575929) (lf 1116988373152940072) (lf 4362575929) (lf 4362575929)) (node (lf 7986798663) (lf 1062954524816015372) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731940485) (lf 3440961) (lf 9002758786880050085908) (lf 9731940485)) (node (lf 32438747504683) (lf 684626312492679184) (lf 32438747504683) (lf 32438747504683)) (node (lf 1613965) (lf 123159530176556) (lf 1613965) (lf 1613965)) (node (lf 16175194343) (lf 1062972118612672548) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243008891726479364) (lf 3482023) (lf 7969795170742057713700) (lf 1243008891726479364)) (node (lf 7583834157) (lf 702645109048705048) (lf 7583834157) (lf 7583834157)) (node (lf 48934106587159) (lf 8265105217603160948794) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130775) (lf 1099000916973879352) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 1008889885857701912) (lf 7969840210036866383914) (lf 1269787)) (node (lf 9076653869361651925158) (lf 9298167903037351002136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745053) (lf 9150593986731289870426) (lf 1745053) (lf 1745053)) (node (lf 17249050813) (lf 1099000919121363032) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 6936741460621285212172) (lf 13356032135)) (node (lf 10805813393) (lf 1135014320964337722) (lf 1098987168514834502) (lf 10805813393)) (node (lf 1459221259480481796) (lf 136347495432232) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081637) (lf 1004403881905946644) (lf 16712081637) (lf 16712081637))) (node (node (lf 11745222791) (lf 3162443) (lf 7305757411287486660628) (lf 11745222791)) (node (lf 4094009387) (lf 116557896548368) (lf 4094009387) (lf 4094009387)) (node (lf 999912930287337614) (lf 819750793988456494) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986913395) (lf 105014501179430) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677910035) (lf 3375485) (lf 9002857874867945439268) (lf 1677910035)) (node (lf 12550824083) (lf 83567179038744) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 123159530176576) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 1004413780731969604) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 1080971123422527516) (lf 8707709977384637136946) (lf 1286173)) (node (lf 11511308769138242404392) (lf 963856087935975452) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12987084341976450662432) (lf 738665112055087112) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105567) (lf 9002677715489687502856) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1597573) (lf 8657969249) (lf 801715505831755784) (lf 1597573)) (node (lf 12684894365) (lf 138551552344104) (lf 7969885253729721565240) (lf 12684894365)) (node (lf 9224227824150619963546) (lf 7896134290838605381660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 1098953083654496264) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3326247) (lf 846753701128798220) (lf 1006739467)) (node (lf 30239724216359) (lf 119860995842138) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564253833) (lf 837765192095219756) (lf 14564253833) (lf 14564253833)) (node (lf 15772246187) (lf 860278799299035172) (lf 15772246187) (lf 15772246187))) (node (node (lf 87970662154376) (lf 3342681) (lf 1098959680724140052) (lf 87970662154376)) (node (lf 3154468903) (lf 837748699823554576) (lf 3154468903) (lf 3154468903)) (node (lf 133605361361107) (lf 8043744282121173909550) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250681444) (lf 1099000916034355242) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 31337759285257) (lf 878301992559493136) (lf 8707836070477622345764) (lf 31337759285257)) (node (lf 16443220153) (lf 7896044216647034552344) (lf 16443220153) (lf 16443220153)) (node (lf 15101272217) (lf 8265105228598277226574) (lf 15101272217) (lf 15101272217)) (node (lf 8255332443) (lf 1062972120894373958) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 972852292208951304) (lf 2483200005)) (node (lf 86441664369572614215221262) (lf 136350381572140) (lf 8707755018878469062716) (lf 86441664369572614215221262)) (node (lf 16980091067) (lf 119852807585832) (lf 16980091067) (lf 16980091067)) (node (lf 6778560549) (lf 882810539720867852) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3522871) (lf 6272631656766815633428) (lf 13624500363)) (node (lf 8486322024707295297670) (lf 1117012567442522202) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197963) (lf 1116994970222805036) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 1004411579561197604) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 3309923) (lf 7305676355290286866468) (lf 14161207443)) (node (lf 3154485265) (lf 1117009265485086736) (lf 3154485265) (lf 3154485265)) (node (lf 134704470319253) (lf 9150548930943806783542) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114389) (lf 882810542673657912) (lf 16712114389) (lf 16712114389))) (node (node (lf 119307280490633) (lf 107212584615960) (lf 1098969576328790054) (lf 119307280490633)) (node (lf 30239992635415) (lf 1080980469002928152) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101288605) (lf 1117015867118256224) (lf 15101288605) (lf 15101288605)) (node (lf 68727329366077) (lf 972892981051457618) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617368583) (lf 3326221) (lf 6789140486433576091660) (lf 2617368583)) (node (lf 1318945) (lf 107214598045750) (lf 909834882237677636) (lf 1318945)) (node (lf 581699) (lf 1116992771199516712) (lf 581699) (lf 581699)) (node (lf 1958119) (lf 1099000914021089292) (lf 1958119) (lf 1958119))) (node (node (lf 1171471) (lf 3178821) (lf 6789203541226405904404) (lf 1171471)) (node (lf 90068884532267570048622626) (lf 702640709391581200) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 1008923970718318636) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 860280998456541222) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 3277173) (lf 7231952429390097743908) (lf 10537312403)) (node (lf 7583637521) (lf 83565836828696) (lf 7583637521) (lf 7583637521)) (node (lf 47834326425623) (lf 9150593969139103825978) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 1004411581171810364) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 1116999920173121560) (lf 8707746001783609655338) (lf 6107144219)) (node (lf 1515577) (lf 783712100156768284) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 122606552866852) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 5460866824533992112136) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 22541129293831) (lf 3490077) (lf 8707628891700623392780) (lf 22541129293831)) (node (lf 1008894837687255184) (lf 117660831105088) (lf 1062968266563715152) (lf 1008894837687255184)) (node (lf 56630687948871) (lf 1008919572671741992) (lf 56630687948871) (lf 56630687948871)) (node (lf 136355549855972) (lf 1004406080929234964) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 9346855575561) (lf 3178833) (lf 7969840197942238478356) (lf 9346855575561)) (node (lf 24741897609229) (lf 1116971880478474256) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 837765192497971246) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896947) (lf 1062954526560845862) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838921751) (lf 3539325) (lf 7969876235535350530084) (lf 5838921751)) (node (lf 133603213631667) (lf 1080947480969183256) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769369) (lf 981902372551442496) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130805) (lf 972885284470063172) (lf 16712130805) (lf 16712130805))) (node (node (lf 33537319477269) (lf 10939105320) (lf 7969876243231931924530) (lf 33537319477269)) (node (lf 16711622809) (lf 1116978477548273692) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564909216) (lf 1004400582565707784) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056415) (lf 6936714436824497684488) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1204363) (lf 17249050865) (lf 9002812823478508863496) (lf 1204363)) (node (lf 12684861581) (lf 10939269164) (lf 1062950674377605176) (lf 12684861581)) (node (lf 35738222026781) (lf 8043744272225569259548) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 860277698176778252) (lf 1990891) (lf 1990891))) (node (node (lf 5033287691) (lf 3309867) (lf 9002857861673805905932) (lf 5033287691)) (node (lf 56628003266567) (lf 131955624009840) (lf 56628003266567) (lf 56628003266567)) (node (lf 1613961) (lf 1080959575597105196) (lf 1613961) (lf 1613961)) (node (lf 62129722712109) (lf 860285396368900132) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5570207763) (lf 3490139) (lf 6272640672762163413028) (lf 5570207763)) (node (lf 61026049810471) (lf 963849490866372624) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092909203) (lf 9298167915131978907694) (lf 133605092909203) (lf 133605092909203)) (node (lf 1675407238955417700) (lf 1004410480989077554) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 84628054144109948558278664) (lf 927848735286345744) (lf 9002812839971183280166) (lf 84628054144109948558278664)) (node (lf 12684927125) (lf 116558433615896) (lf 12684927125) (lf 12684927125)) (node (lf 1794139) (lf 8265123242996786741326) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 1004418179181199434) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 3178761) (lf 6051198665889813790732) (lf 10000343173)) (node (lf 1564833) (lf 878301994572759086) (lf 945859281344397372) (lf 1564833)) (node (lf 1564735) (lf 138546786959400) (lf 1564735) (lf 1564735)) (node (lf 1876133) (lf 909804096918732812) (lf 1876133) (lf 1876133))) (node (node (lf 9887652990688889487364) (lf 3391803) (lf 7305649324896429572116) (lf 9887652990688889487364)) (node (lf 3825541159) (lf 1135030264486920288) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 117653516058668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 105014366961700) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 3391851) (lf 8707628904894762926116) (lf 7748434236364146507923)) (node (lf 7583686697) (lf 8855401004873196158992) (lf 7583686697) (lf 7583686697)) (node (lf 134704738771093) (lf 1008908577555349562) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298276040563618513108) (lf 122607895183416) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 119309428072601) (lf 107212584779800) (lf 6936804527508742930474) (lf 119309428072601)) (node (lf 101717107957927) (lf 8265105198911463276568) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072795) (lf 8855419057754612645974) (lf 2072795) (lf 2072795)) (node (lf 14020102025498824900668) (lf 1062972121699680338) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 9597689991) (lf 3490067) (lf 7453223273088327909388) (lf 9597689991)) (node (lf 6509830173) (lf 1080971125167358006) (lf 1062957271447371844) (lf 6509830173)) (node (lf 1630403) (lf 1080966172666970152) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 860278798225293332) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723143) (lf 3293509) (lf 7453286327881157722132) (lf 5301723143)) (node (lf 129205167055019) (lf 954848892573417488) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028331806791) (lf 1080983764853276716) (lf 61028331806791) (lf 61028331806791)) (node (lf 8855513644349823500462) (lf 860288695038050342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525703317) (lf 3375481) (lf 9002839860469435924516) (lf 117108525703317)) (node (lf 63225878470707) (lf 116558433419288) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748167) (lf 963883575726948416) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 1004418178241675324) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 107212853051420) (lf 9003074050948594499626) (lf 10537361547)) (node (lf 31339772715033) (lf 1008892084880736284) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 122608834625599) (lf 778319) (lf 778319)) (node (lf 1007679) (lf 7231754255613330292744) (lf 1007679) (lf 1007679)))) (node (node (node (lf 9740061028098481635332) (lf 3440927) (lf 7305712370893166362636) (lf 9740061028098481635332)) (node (lf 417827) (lf 131952334995520) (lf 417827) (lf 417827)) (node (lf 12027664488512300269574) (lf 131955623329832) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449960523) (lf 1004411578487455764) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140957193) (lf 3342673) (lf 7453367392674450538516) (lf 1140957193)) (node (lf 59926403964941) (lf 79169132527632) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513271053890756686) (lf 116559910010926) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846332147) (lf 1004400584847409194) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429659287) (lf 3441023) (lf 7969885242734605287460) (lf 14429659287)) (node (lf 12685090995) (lf 783709902341521432) (lf 12685090995) (lf 12685090995)) (node (lf 1549304248956297240) (lf 1080983764853276736) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 141303956283609) (lf 1062972120760156228) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10478020865789331144716) (lf 107214061027368) (lf 1062947375842721842) (lf 10478020865789331144716)) (node (lf 67623924949035) (lf 837755296893321244) (lf 67623924949035) (lf 67623924949035)) (node (lf 827459) (lf 882810539452432392) (lf 827459) (lf 827459)) (node (lf 2023615) (lf 8707601867903835865096) (lf 2023615) (lf 2023615)))))))
set_option maxRecDepth 524288 in
private def p33971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1e03382b2a78b06849e1c92910db259443653c18cba0ad243ec87d046d4efe0a793bda68211b2486c92f121922ce4b288b2a777039c9dcc27102294ede38e93b588da4ece46f8958a763047462b53af90ce25629d6c067274e0aca9d5c6af0d6a18a2193c805064e09529d4c06f0cce12423cdc2870f3e1e6c1be53a781de03ac012446d88aa11b29d2c0170c260a4a00ec61b003a0aca9d1c44b0ea205f41e853a18bb2206c2f7539f86920d2c591539d889a039c95b539b850201049b5860d05254e66140865d264e004415a539784ba107c9cac1d503f54e4e0f480e304a94e4612f893103f621e646a8878a71f4e3c571834f15e94e3e1a6835918754e36048938b84e2070a9c4c2df082517ce2ec85f2a70f1b3c3668628a70b112c0be83cc8ed71dac5c3c92912c725944b14b5b970e4e145ae83dd16b54e161f483e318a52e1e1f583e107ce2e1a9c1c65d0ced4e060318647807e024a026c64700994dfe08b88d698af115401c814d268211b25c8cc5717214df6231845d0a8d32de65b8c13180e10745fb537b8bca1d5c245856aa6c7118434b8628996f4d8c663841f196d105622484149a5308e412181c298af34a41f283db18ad34a663783df1a514de6120824f03852e465c88b6707b22e9a9bbc1330a4d4dd600b801d01254dce9b3936aa6e3006c049536f8bca17842ce536d86fa009416e81e7082d4dae03182b4a6d3178c2f28522a6cf1994330880486cb09fc1b2536584da070a9b1c4230852350a6a4cc1b1a92107c6b953618f3e1052983c81f260d211e4918846a6bf09c40e54a07940e27041f28a70a6bb0a0c32e82b0882f112420b535b88921e7c20b53598d2e02dc174432f889a0cba9abd07720de0bcc84e507786120bbc83b5289860e4a229aac6db0dae18a22bec54b0af94d4e13e809905b517de41385f6a0874d4c0ce819920854d4e846819720954d4644c884ea69f040c0828fdaa69b05fc2b4446b806a11aa9a5c239048607129a4c27d01460b6a46fc92311bd4d1e11c824303954d16963814c90cf248c43349038c6a09e44818901129625ac4458951051e4d0e1f5871ca6832384434c8c910d101360268292a527199c949533f8c72197498a533d901e114299dc45508d718bc235533981324bc294fc62d253d4cde318867d04fa026496c82d9113222128b9c6e322e54cd637a811d029a0d94999c11710c14cc698a881d10094cbe13a9312a24b1dec3c48804914b028c16c411792d62292088c117047a04420e6c2c7058244920e4c1c904760732996c13d0a510eee22283baa65700bc235807b2653210446c50a3805e00a485153278c7e0a4a992c02f08d501a622f806901e61242991c3bf25254c862b98bba86f3009494b837907a14c7e31f8045808a0a4a98ec02503ba0952450c97b11414c6e493887392e621ca98cc17f03954c5e2bb92b4a62b1e743cd8628a627039c08a429385020a4a159c28305654a4e1419292a62318ec3c18676a61f075c2d344f18bce03cc278530d91a224b6497892ca617010c0968024a61311243d393078d9a2012982c5e308921ea44025303823a053a980c65300ba120a97fc28d25fb01f497dc887108325b442052db8da61baa41cc62b0c7e18f48ad921104f200ec41c82910c7e456c31c92daa5e70c3c1484839911a20e446f863d242218fc22a915b00764bca97cc79f10094bde4a18888a5eb24244bd886aa5e718ac23552f18052040405f52ef905a235a96cc27900664b62976c67b0d4d4bae33e82ff0d4d4ba613681c6a5cf0354101820f04a94b96030805f00224b842038254a5c7236c4a1c95d12854b86109810b01a94b7e17691c2a5bb1edc38f52db860a488a41ac83512ae1c7a96cc31105214b5e3ad818907a123be477896b11ad06c6477896b1109069e0d881a704a911be319803908dd4b5637486e710094b4e08f814ea5a318d414852cf8eb606242b452cd84be08dc2f7887b12f62492965c45b0de6047c28752c9829e4b1e445886592962192962c8ef12d6213a961c7770efa2012960c1750e86068c95fc773257b21bc4978966a5771b4437552b9847a08ec19787fb07a54ade369832ea56b11140b98745077a4ace3b988b112f6257a958d2b1060a0c0c7f252b19fb20c2c7ff52af815603523c3c5e10bed1de63bc878710091ab632e83c500d60ad2354c6ad0bf61aa2956c67b0d554a9e1d0838721cd04be3d38412800f001c00292a6825b04bc0968254a5570bcc95044f18dba13c2196c44d06594aa62f386dd09e94a9e37a8364912f179c278483d907a225a475c92311d5238e4b588ee905b20b447152a589a2463244cc96b11314a8e41788f0a543001c001867d05b14a7e3db86aaa53b05fc12a48e5906a240a455c835115520be41788e49127224c4b688a6a53725b44494329889a0ca2448c96b1121226e4ae889a90b324ac4a78858a533060c0c38024a52f06140c0802482f705ec0bc8024a52b18e4375529380de0ad2948c8bd12f625ba947c30506060bb483b528da32e0c2c832528ba3360c2c834528986160bc48e85287966e2ccc2b88b30851b09e41465285850618641bb82b6a5071fc43f481e108294a063f887ef00ce01ac12a446988aa11a293fd27f250200a4016903ea50349fc7f380331fad49fe0158031006e3f6293ec26b08a1) (ReplayFast.packedGroup 6 0x17baa29c2450229514634b8896a89f23240eb8793046e153c2d2544d82fa071aa25c48909e551262c28522a88f21dc4684833a82611b20b8c2ab06ea00920b7c17102de0d944558832a8570754a15544583ba077c012544383c60952a15c427285506962f993c30349510642b8948a87f1d4c402543d8f461054383c707100950ee4689439925a17caa1bc035018550d63d38416a86720ac4428290a863075420f81fc8d93109c364542f901a17c2a16c1d528571e5420154298d1a0b9294ec5e52539509e3de9425927a2332a11c8c90b4950860ad815300494f9606b822d27c9507e2f993c303455076194832f0dae0ba2a0dc0730229506631b941780765056233828f2827223c47054118496070a9e8c45127a2068aa07d29707a51d1e3d485b28d931e540ea8443101a097c2ec8925124e22f4439893d080610040fd81fd0f7a1eec97280990cfa1bd408e86a71282226408b887f05b20d943a386c912655036138810ca81705f41e854078f46501aa04c0e50229501e0f1837b08315016439887ca80721e44bb540181d204529ffc47109454ff611e824b03894fee0be83d2a7f302449dc53f780c60aca9fac6bf0dd54e269c485f0a7e7197415953f182ea068a9f7c245021d169e3c985a6a7db18c49f5c31125b24bdc35553e981a2044a9f3c48509e61fec2b553e588060b3419653e381ce0cb29f0d31b03f94f7e0eb81fca7bb039c9e653dba61a17c29ecc1d503f94f3e40d93cea7af4ecc39053d590ee07f29e9c82b11ad4f4643788d0a79f0f9448f53cd8da60cb29e0c6dd06594ede32e936aa75b239446e53a98f2616929cfc24b03954e4e2f793898f7a4dce49e892690f7237c43d536d9266249299fc85b12494cf602f806104a920de41b887aa67318e433b5337846e24da99ac6d109e54cae00c8092a64b18cc9db53178c724e0a987c4850ad54c1e3c98956a60720342f752e78da60caa972c7bb0c5a1ef2970c28726d90c9e2268326a5a3010c973437988960de2966c5d925994b0600c92e4a5730a0c9e052b585064dca953c27f266949f622a932aa0ef15d49604b9185064eb24c1c30720ed26061f192b492ff0f8c98b497d868e4e7a4bdc5e3272525e622693888f3b1e74983497396b62e424b8c283267d25b6220933c92d70c4499b496588aa4c92452c6831149257617f933892af176c987494f847e4ae24a6c03725a1252e01e92e0925f00e49814923873e4a9a1b0c27f06c10a2e13c828a85af09f416b42db84fa0b6a16cc27d05b112c622c84b08be317642f8447d88ae11f2241c45709050ef622283bc855309ec15442a584f60a92153c27b054d0a8e13d82a2895b116425643b9888a0ee2190c44706410a3e13c828e85ab09f416a429184f20a421b3c27f06cd0d8e13f8362923f110493e44518882114246ac03908d1119e22a84668a1b116c286447f88ae11fa240c4570901142e22d850a8b4f176c2d344e78bbe139a2d1c5db0b45217e46a885e814b235405248d391aa234a462c8d5118922de46a88b6846f24bc11b412b925e04aa43bc92f10ed2326497891e90df24bc437400f9192003a451c8c91145223e464888e90af232442b484991922122457c8c9115d20de4918836922b248c48a48fd924623f242ac92310a924164918904927f253c4a648f5929e23d2441c965110521364b2884c92172594485468592e61a12425c973109524f64b98970923725cc48d48bf92e622fa499c97b1265216e4bd885a923325ec48c490992f62422479c97b11e522f64bd88bc916325ec458493b9296255a489c94b1225231e4a588c69177252c45d48fb92ba23ea488c96d122123e64b688f8917325b445c487f92d621fa415c96b105524064b589008fcf260c3f3493992fa1f9a49bc9810fcd24d64bf87e6926725e43f34685927e1a1232ac93d0ca9220e49c8654910324ec32a460b926a182a43fc9330c1521ee49b860a846f220411b485f910608da42ec87f046d216e43d82368257217c095484d90ba04aa425c85b0255029642680a49077212c052400f9076003a41bc837001d20ce419800e906320c4007482b9056003a979c2790c5a4bca200c4430801100e22184028b4b176c2d2455b8bba156a2acc5dd0ab115762ee855c89d3177c27444ab88b212aa257c459095d12a622c84a88a1f116c28745ef8bb217ba2f6c5d90bd94e8613593a08bef17842fb536b85064daa9a6c5e526994d8e1429362a6c311249b0537788c64dda991c66726454d263419348a65b1c34996446f88aa11ba96cc63125b14c0622b9300a56f113495b412f889204ba195c44d06550cc6226833089eb179c27a42e3850a0b8a173c28505cd0b9614282e4897f118425f44ef8bce13ba276c5e709d913ce2f384f2879f112c1e743d388960f4a1eac44b07a9148e23185228833112420c44138892104a208c44908210ad614182b485630a0c15842b785060ada174c28505d114a623185288a4b118c29242af85060aba2b6c5e50ad915ae2f2856a8ad317942b443cd88960f321e8c44b07a10df6143837c85d70a14175449188be1242293c4630a4d15962f285648acf17942b345b38bc616ca9d1c45f27510fd61fa93a2a797190c022536988c64da29acc28526b14b3e2f292cea5af112c96b46ad85061ab2999c11d06ca4ccc0a753c9822a)) (q (ReplayFast.packedGroup 6 0x3f461c38e35285238a475acdf3089a3ad22ffcf771be611342ff86330c5a3abc7bd8387070250a47a88f371d6a3c122ffcf770892112ca0b862f1fa21c0c1be838f072204642ff8e589fa337cc2268ed11fa20e1c1c094291ece3d3478a8eb585de551a2ffc0390c5e18ac2ff8df304f61c0c1c2838f1c3e3b2c75195431d36552443084cb1d72028c415805300ba37b424c8eb4aa9305340cd954b1d8d505e757838f1f013dde6f994170c6e18d43188e371f023dec1c2838b0722550c79b8f511cf23c1415d80370de20bd4a6b888d10ce05340cd81971eee12846ff5417a82e5522aa8c46d11c2223c01d954fa99a0a3aa0bd417299b0ae46f94fc388da4b8c3534d2180a60af4a6646f182323f0a200c35d0892112c1f183e91a4207540fe8871117a1004a6286f10e3d553646f846eaa971f443c0853b0e7d5526aa48e36a5bb1bcc96e55499be60ae42268e5f1e0a0bb418b8c28aa8f0c5c2278c9885d7112422682eaaa8b0c5c78255438892113434682eaaa830c4414652f7a5ee1a9aa9fc09b095954f619b834d1a0d4a8e95184ac9be737cc225844d26b954ee03f884510ca0532a9cc19b029954de08f814caa6b113c5cf5533807600bc6f64fc3823e11242258efb06fa1c0c7e15531805e11b4994807caa5f0f8c1f48ca49c4b1124225844d05ca3894171485d91662172a96cc29068230baa95c449089604c41be55298c821f4439f55278b52148aa92c05500fd548e01b819705925332a90c055032e01fa175c0ab05d5547e04c80beaa371a5c05b82eaa873243449b4ef78d0612b2777d43911693bae2bb8dbc9dcb23944744b458aea15dc59e4b4196822b542b98b449db7177c07082369daf112c22682b78cce01bc15b4e97832e533a712c61700320ada6f9ceef1dae37cc74b951b1dca133426084cf1dee3bac71286311db600cc96c809b2a3b2214446888911c621544a184ad017e13ec353551b9dae37cc74b95198c6e545e01d9510aa2b067403f4ed79be63b5c74b5513843e10f2a88c8330521542e0f787ad0879542645a886f034153b649d87189daf3b5c6f98e971cbe50a4a7654fd899e088277dc44908963b8e09e870d06f93b7e10e843c9daf0bb476b4edb8cfa53f476b4df3a63e37ca72fc449089a53da6f9d50b1c4a3b8c1cf8e5f00620e8477d83871db6542476f824d047e01349938ee5008218cc6f981c32a06065c5ae550baa163894771839f1cbe00c41d08efb070e3b6ca848edf2a0a18b477b942905e23b5aa85ce251dc60e7c72f8031070e3b6c1d08efb2a123b7ca8595052a0630baa85c3a11df618cca855507832e2b2a771ce251dc6541ca848edf047e091ca878e5f044207e42278beaaa1f0124993550786260beca83550d998e0f6c656550987260e6c1c083991dc63bec76d8e5f263e3894a84950b809a3b92a84c1f90dea047422a892f10c2219408b88dd06ce11ac1fe95079dee3b5ca14c449089a50a2a82c6f5023a4ebc1b288ad022e219c4a8814d07d21c729d7c3dd07b64ebaa81c6f5023a540c1b288ad022e219c4a89343a6860532a81c3df07c24ebe0a693af0e3954060db878ca9ff026406154fd8892113433c867b05d602dc77554fb87fa19f49a954f991be11b2a7bc0ab05c553d602a8482a58f00dc0a692c7051d53ce37d81290a1953c6148871d29df24ec44554ed9dee0c4471254eb8dea1c72a74c70126ed539e1fb8163038d5396225844d00c60abaa5dc5752975538e22187951265538645888caa9bf00eca6ec46728260a32a6dc28505060caa385c51f0ad91c1e3858706a9b31e543de54d7806e0a2aa6ac2750bed534e34d84d4a9a305fc0e254cf805a0b2431a94cd80fe4bee97d828ea997014c017807f29934ca423452bf8e8605d44098265257e0682a3dc80d28f5531e07180e50049022e0ef81dd010b022c0428024a98b07543ca8400a9871d641ea54c184ea1e1a940c7ed25020cbaa5fc74902ee0ef2a5ec42f059e50b2a5dc1750e86156aa5cd16d058e40c2a5bc63708d951ae0ea842728d650b2a5ad297004a0dac1e8530b81560a1498554b384be075c9f0d3e10bdd524612f9490a9630f8c0b98745077952be185830520ad52b6847830322b9518e2ba8daaa51b1e4ca3150b3a51a0c1418190b2a95706242b6541f84ca507aa54c2650345529e3a1876e826f04ec09b8254a94b078421a8220a94711240f08254a89703c4368944aa943078420b549f8fd21e8c3d392950c51364e6c984f9166d52762c8815f0389514617386d528a1526e36e80f309e551ce0bb9472a93302aca4bc68d05cd525617380af0156044aa49c1e126c152460ea8799080651aea3581fca91f03bc155832ea91b00f406a548b8a2215a2a3ac6dd28e9522612583d4a90f1a5417454858f261ef2a41d46b03f5520619482dd252d0dd61ba93a691eb23d4495547f831215aaa3ec17f0ad551ee2f793730f7551e645b87e6a71320349c45477a74e0cbaa3ac0f3065d51ce3a483baa8e313c49ac93c0a8df24942f8546d83ca09526aac7950f263552a01d40303f951ae43b88c2a80b50140fd546980864abaa33c04301a951960bf930ea8c7075c2d2489f90ce227a9e0c0f32781518605f885711c1517e9e9846ca8bb2384236545b898e1baaa1ec4492879516699e8024a8af4cf40495455a6e6) (ReplayFast.packedGroup 6 0x38a63178fc28df31be43ca83669c3f10dc9b04e1b903e4be25a2c23927dd2d065a28b409bbb0fec1744d3180ba0a9a697c65d10e9348e188894c99f3026c33d951c965313645944905920a22b2678c30d052132ce21b82e8948f025c11b435f86be0d9a483c1010189231e04d80be835f06fc0d782549153026c33d84ac91374b740fc895910ce4b4a449c67d05fe4d4a43ac3bf05691fe6483873b90d20532352d34525b110c639d87d685af02d405b841685a71d6ca5542d182520d9c1af8290854b16a49bb42a3884e1c7a050c8c701420a8c2008df31e3a38dc73c82a5076a3cdc168811d1be60e5c7c086f505721a92168cf1d1be639e415283b51e6e047401b8f5105a2553c2fd85fd0c623decaa18f0505ea0ff4a6b8367052e22a444d82d685a33c7473c811d006e2234433814d0316112c1fc8737075d0a966f982b9006e04746f982d30549028605088c705a239e21afc11711090a961af8885051e17f42fc836511260a921afc891022e1fe2168c2d105450b4e72f954485a338dc65984011e3a37cc71b8431076a3cdc72f8f05023a11242268cf9072e0d7c7c08635089a291c2248cf9006e37cc64d86a505a60b4443a4cb39cbe31066598f048d4b00dc31a86a5051d10c672f84311e09231e64a82a290eb09ec14d829d106d1a96224888d1116219c49d814f2a161c7a219c1fd0ee6258c43a44318892112c2268d2319e20b3c65343ed8c6e00ec14842eb85f25462050c2a301423d4471a803b0c6e553c44688df05d64cec7b2431d9db624da175c03b0c6e553c44295431e0622646f9827b05da0c5c45284cb1eb1028615180a11c6e00ec31b951105ea0c3c71494291c9d02861518401192a39e401b8f1d074e0ebc050831d1ef618c4187954f110a22641f68f0505d6183c30f87830e7d0fb66f983fd0cfa0c7e18b82d6863b550c78283fd1be6112422682b9062e3102050ce790f5a02843e88f7a814300dc6ee8631061e553c442888b1112226408b88c71286028478283ed05d507de0cc807e814304746f9843f07fa19f416b82db06ce10c421983610d4a0c7c18e80a10dee1be440c81f7076e4cda696c00d06cd325601d86372aa122e631b803b08d9229e33e86aa8637234c4b442a388023abc70f82a3114e3a7c18d8e59117232525fec93b128922e6751839d1da21bd43198ea907fa22e400281291d861bc4224821b0a6630042168d3c91730ff437a83671152045c44d89510e3e1eb43db8ecb04362ff49a484cb1d710c6e7548e9f02820ebc45c81ef007204740a7886110ca045c46e8e5f1d360ff41b385fd08d90c666f9843f06320c6c99b4cb9858237b2659c3171be522e675484491cbe3a6c1fe88b917fa1cf460084291a792ff62248bfd181210ac5ff4bfd889210a42178d44917311246598be919621cf42168cb8914f100475782a31d463a7c2248395072e3964768811d00721bd445c895910ce053c0f788a7087922e6319803908921c7c3d68e2f0879229e76886f50c6600e43d686f1a76a1c7a04ec27b013a015c00743ed8cf21aaa151ce1f054618bc70d42a39d3e37cc1da8e1f0892112c3788e590546062c1f68d251a460fa469788a707461cc475484211a61229e74f8df3076a010c1eb8ed107521bd438e821912a205ac08b811906c90fb674f86f11cb20fb476888a70a663b0a453c6f51be60ed40948365022e254438e87690a7a3b1a1f6cdf3076a14dc76181291c890a8e72c8df3076a0a8c002800b02523b0c6f985331a5a37b4161846d265201fa151ce591be60ed415183ed1da239145fe43ed9be60ed437a85fe854737cc1da844b000254cc6968e451da21bd400388a7022e4a6c45c89510e3a0afc3b482a307da3b1c19a81b716d5391629b8ec30df60d949bf84669a5b0f5c3f8844b0ffe2e2c5fe81b71da21e3476387691a5d2ff6224844b1a4a2e2c69183a302ba3aa420f8bfc8de31bc470f4cf7907a2382378ce9f007204746f983b5057e1bc40f7814f1cbe218474d8891022e0c5c3fcc2a50c0a0d92378cebf1d3e05046f983b507ae112440187f108961fe476586eb0dc61bc469647f99d3e05046f983b507ae1124225844d2a863a6c18b8cf10de30e9c1d6873d087917fe1b294f9115910067bb85ff0ff23abc70f84011da20e441c2838b1cb23a8c75486f11cbe3a6c7228df30892113418b844f19ee33fc5fc84270e7a342a722ce59007238be0f793be992b397c74d44019eee1fe475785ff1c3e3254a958e5900721124225837d02323bec76186f31e161c74269846f1d96238496e88691d52053c0a6837f04b210047514c95992a386e2698eca992b187c1758e9b0cfa3bec76186f3192a39641c48ea90f6e0bf438f895512864a7a64acefb1d861bccaa689590e3e1eb422487b72a263aa23fcce2f071a17fc77d83870702394c3fc8f371cd63d047888f328ff3394c1c38e2f071e0e342ff8efb0ff238dc7a88e5f1d6a3c123fcc7f91c3639cc72f8eb51cc91fe63f8869b0ff21f5c7228c951e2238d264ace5f192a3c0c3db844f0612332264ac11f0de600e46f9844d05e60c5c64a93af19313256225844d19293c4696e8f0baa9a2562722ce451eba397c75a8f0a9ca70e041c3838f1ca63d9c7a68e5f1d6a3c52717ce2f1c9e0e047a483871eca397c75a8f109c5f4f2c7e883811c5d))) (q (q (ReplayFast.packedGroup 6 0x5684895938f2b7a102c1b795b9068e200c4008c6d12fa0b047ff803d021651629c7d5b70696565cada48a58fea1fb43eb95cd0c26200c400863f114a33a461d95a5198a0d4c19d842d1616327c5fa80e7294209bc0f095a105ba095420a912b026a0e0c16082211ffe0334a2c48a5ab9a1fd445283552b865724ad4938f082a0e0cacb95c4914b18f48bc95cd114a566c89555af925624fc372559b8fda30bc19f83570582326457f8fff0dba32ec250918d298213dc66148a5ab4244fc307862b0fea30bc19f95af193200bc36e846d11ae226445291892b3638d416b84beab37566cae38cb0aa9b0d9caa688acab9b18fc8b655cb99220d3c63755c9985e30fc2108c2cab3f039c1378114ab3b5674acf55c787fa4542ae2d06722da431c0fc8bd52b8309bc11055b18fea30fcae08c2d2b62570e61f95c1185a0784ad455c1884230baa3cc79528f156fe9ac84d4ab7b1fd420a81e12b7756e41a38d89085e3042adccc93085631b2452c315064a229489f55b7ab6e0c241839066ab6f4164185916cab43183c30695a0ab6b0d3cad9cc71085e2f6a59ecb3d128d56c61c08414ab5f183c3068fff00c64fdc43a83252b3e454489f95a507fa0d5465855ad84de0432ad5c11d2ac956a661f8bd5085a30baad3c353198956966748cb508423312ad1c7b719d1568619282b300320b9aacfc7f50826105419280b305cd56761df92b488631fd43f68430ab37184430683bf10ea006c1be559983ba04faacbc0d1271e31b45758351185d0b4637d82d08d4b00cc35241a584ca0692a4fc7f5293d05c6143817086f318941bc557f8ea655faacac03908d9226e316889a920f00a448355938c6e537a95ad4e52569564612f85eeaa8300ccaa04e1b8892386a691c2791a45563e01a846ca9cf18bc95645938b26539a76dc4471db553ee17e94faa93b09b4a4e528181de4a024bfc81312fd561617f95848e171d4c38554c5884e5312ac6c25f285d25e63d3897888d7115423548a584fa22924a6c2791299247e40d891ea9d3010499345378a6e53a2ac5c0e92669562611c82450225473618082ed2399561eac38335067627daac3ca030666287aac2c0990cfa0b62ac1c63308d94b06055805f00c64b04ac0d41d05c555fe313862525320094246856aa8ff1d6ca3f557d8cae1964402557b8e8a0eea47ac0ab014e0cb2274c5f111ea13a2abcc7fb0fea1c3c9c355778d1e12fa856d0ad020a040c7f150ada06e03fc856556787e60ac24e3c263034127164e289c70c5135fe2b895669ac3358427b8d7e92f704240d5897aaaeb1b54314557381560ba24bdc27112f60214a36c5e328d955c613a8112aadf075cab5556d84be07eaab5c25f03f950c612e9430aad3036c06f884f017d559e40994a69e2f3eac7998f16aacb1bd41b255638a963662ab0c9010a19557e2a594f2aabb047c08e8f268fbf16943ef885aaab731ec2b88c7ca59300dc964828eaab30be47154c738bc2179c6398c7d09ee31faaabc90912bd555640994b28f0b17842f2878503821672aa9c2210ba954860159520a77f17942f393bea75f17942f393ae84330864a334d938bc2179c96e8db7177202446c95539823e54e26eec11704fe21fc1b386791bb955462388546aa9f0414a98554ba9de0a3aaa4c0370299551e2f285e71de64e8c7c74bbb97762dc42128b949beb17942f38e03274637d2aa2c5e50bce3cec9d18ee09c6f17942f38e36aa8702ac1734e699d0e393c734553384a6090408a552b905a4c02a8fc1b71ec95476081951e9ccb14c47324f1386220bdc789551382520d9aa88c4d91fa1542e1d28fd4a9f307bca55c7ad0ba9518e26c854b17593c4610e85e10bc61514788545d888a1d14499542d8d1a0ba2a0bc3b51dcd14962998524a7df1a0c43f53bf9d324e8c75b53b583723d92284c50908f220aa9d7cee727463daa9a9c5e50bce3bd49d18f92a68b17942f38efd27463e6a996c0c310ae5172781c68d0d7939662348e5911c123964728f02a5f3181c25752dda5ba17842f28daf0ae636da96ec5e10bca4a6e2bb94629fa3017432984809f0315dc6cd4f7b84ca3dde4098f678bde24865c38772923b1bcc99246f98dea21a43198455125e047438f871d04b2075c37c836706ca16942138173123a248445988c510be52c404e942c9dd717842f285e30aea3baa7b2c53d26dd3d761f590769eb318bc2334f4d91ae119a421c83f108620b44a184810bf21aaa7a4c83511b93d0630f85289e67178c2f38f15816e1a5c25f4f118faa1752785c8651e0723742344557872e071a2aac5570aaa3b4627284e3266d3b2e00c80d49d8717842f38bb5175613dc5db40df81ba037c4154ebf92c61dca75cc5e50bc6393a754c2bd29953a7e08f8e738c66315a59fc11f0e77235439d88e0967b00d4a7c44fb8bca179c27d8b3d1b3239cc27c8b3e82934d040a44e9b89f22cc2739c253048239ca59ec2530bca09042f384f709fa39cc59544fb84a617842f282410bce365c6e284fb167a39ce048810e9cd717942f18119023e04747248e2d0e1a14a2292c5e50bc61492732c70126d1149609985249cb321a40a74e539c9238b4727c463265939161f1814c9c6f38f49d18e268f7f20343df4e358f5207ac20b4b93885a109c5c940078c6625444ac811711be001c2364e2f8cf6) (ReplayFast.packedGroup 6 0x20048ae915f22ae0bcc898957301564b041fd8405004a4c2c8a1811921761bd4aa655ff8fea20043f687fb256a018ca5a55fd902a4f42afdd4af22b957de43d85ff12fa1b7c31e863f0ce656944be8c4d01ce1b7407a860f022a09c4afb89732bea253c1a7834b2b3657e663184f718d557de315915d22ae3fd417991312b42448416095e2abeb57d41a383eb174957d65b283e918d9572e03582b4ab732d9463683db18a93fc616582bf1fe15696ae583470696361a833d5b920cd21ee43d863d0c76081c1c985ff0c561fec4be8c4d01ce57dc048867307f2044c1ca837f076608ecad295f507a957de2ff887b189a25f431e863b040e0e4c309860f0c56042c01e80910ce60fe41ca837f07665694afa8b23114a0dd4ab955f585e65684af790b7225e450423795f3823a4dfcab253d184c64f42af7d5ef22f1570e05495c2abe345e4185905aa0a344ac1859050abcf2d946488575190d2c4e589835106720d2c5724d07a31a0c2c830487b8bfe081c43d8d072bcd57be1799134abdb14540124d078c7a18ec3398d07189b31341a783390696310a683c62b0fea1fec0738115047208ec138826f07f20ecc1ca837f2b4a0f5417995a1226a450489784190dea001c21e87ad0e3d20de08e8836989b341c6368335189957ae03782b2abd34ca404155bd80d656f2af3c97d0bfd52067fe82c1225125f6a40897cabcb465c179913cabc7014ca985067a27e0bc483355d9a3360bcc8a0543b81d650eaae8cfff2b9f0bcc7f955b986160bcc829559ba31a566c18583252a8641828b9c81504c645caacdd18d05e644eaa9ec2630637114418d8772a9030d2c1a8834f15d52c8e122959b06510dd61ba824b29010dd640188010ff609541ba83d4962754f459183351625341e1a383331a0d25f6adc897d15e94cf62bb95548bff081c2ff95d11876573c3f68cc506a62c2c3398ce7267a02445bb84a110725304aef55cf998a30ec20d835306762c2c64f80e70ce6339c99e95ceaba357442ff95d8abc3040c83255df8aee3382aeec8092bb71d140b99336abb330ec03983d7198a0d4c585867319ce205424c84a101222ddc1fc826320ee51fc66c55d78d5a0952030c06300c20f52aeac81304ca15dc2f94ecb80223b2aae8c5ff2ba23312ae9c0cf004957462ff8c3b0676327c1a98b0b01ce0f5c103841b0ce6339cae7d5cf27722ddaae7c81504c61144468892d0dbe3384ae6c5770bdd2dce5ba857116e5571e2bb857519ad571694984a299b72de4671857319b5570e10480d4912b22544759300ab7b0f1415a55b581ce4fe2a70c26b2001463e45994bea2e752c4a708450a1830f745b545ff881618fc2ff867322e65404138940101ce43028b9cebf294245743719158a2970f6c1ef8c2e8dbf09d4307860d265e1b7a2ffc2070c7e0e5c1ca837f0ce618f4315840b2802039c2ff93f92a01430604881148bff062c1fc83b32b4a1b8c8b990c1007245cc8c785ff229556968bc919b218e454401c85ff8dea04742ff55a392be25a445888d3077a0894228559b880e02cca0e5597880e0ba29c7c263271d54065ab835516dd52861f483eb185d51666528355185550ee0558328a78b4f142f95401a8020d0c1aa8c28a80330bc19f8c98a71f15dc800533d87ce3312986c24b021944b69d0930d123d400640d943b123d3afe663835518793aae02a95309d4f1e649b646dfa8021b7a43dc393040d0f061e0834506862bfa1e0cc9906b22bea103c207078221ec184863f22aa3a9c18482f32266183cadb80ab05ce0c9489182bf0dba18ec8b78c79099245948b384d922c619cc24a95cb0ed245aa753c309271d21ee3f6820707821fd431f887b198a3a9c227863b0fae568c8af4ea78c7630ec8aa87ed198a1fec16583e507ce3fdc5bb8ce72a020ec243dc7ed0fea4e3c31d87d710f6566a490c9210be521ee31d86e310f50f0631d83c08d4330e45ab857318690f063fa87ed0fae18fc1e086a099271d143b940c5925203063a28ebe8007031400180c087830c246498ce92b4a1edc6628c3b0c26184440187f5100210b41a9833b17ea2c2c64f94a103c209bc07395a104aa105489683c1026a0e0c16082212002033499e92e099270c24371959b10f71edc8c746a18c7e1fd43f687d707ae45bca2c86a12b6d1bbe08291668d4356d43508c93068e3622350d5b505e644cc30780ab05ce0c94891827b0dba0c2c31e916108aa3aac753862b0d7e1a843d987af09924594ade83472b2e2f8412e845111a2232c43b893304021bbc328887b08dd56f66368d6505823fdc8b384d90932458aadcc34d069231b2adac34f0d460d2c6385459a8b233a4acdcc3f06aa3322a2cc63d07ae1ecc3d7938f187633141a9833b1616327c073916128b2135408984a504ae09bc2288bf511a2232466889570b72337aa2cc62b01721324068916517ea19ec12e86a708a2251c46888df10ee11bc100538f8dc6459a205c40b15fe0d54571440b86ae0d64617421183c21052103d5cd0c76102c31f915d089e1fb43fa87d7040e0bbc89f95a122560afc9c78c6c840f457422787ed0fea1f5c40087fb198a332461783b107520b2c19f82bf1ffe326489592b506d20f24658842717d608441038326914b039c194440b8fea1fb43eb95cd0c26183c45282ef0c7e56dc89f80ab2ae6)) (q (ReplayFast.packedGroup 6 0xa32083c859020d0b563298d3085234acca5f420784761e1a0e8d5c719b506c612e842d12d903760d8820701ba0ae4836820701ba0b140d8840b03a2331419d8c9f01ce55c4670826b103611cc08984d504de12945fa8cd10b9a16e46748cdf085a1e4c22889570447246c46641d186aa500436e80e7197655c4661881709ee11cc08984d504ae09bc2528beb0be2249465e89190b9a16e46649307198103760d8840b040e09e435f82010dba039c0e89571060a30e44fc8c3b185e30c440b826b09ee0444111841b08e6024408984d516ae09bc2528bd50be2249449388f310e6139c11680dd2ad655b401981432ad1088e20581b10402039c10381d1060a088c089826f263656a2111c40b03620804073820703a20c1461d86dd186255c461c84f708e6564c9134201989a500461d41d18362102c103860f0dba080494781d108e6135405b84bf0b7231fa0e8c30301ce1b7408990af04ea0742100c40b01ce1b740d882070c5630ec6188473022609d461c84f7215e497c01994dc83ff13dc61c41b188161b7c0d841d383ae500ca4241b18362313410382ed060a0c04205822303a607fc10082c505720d1c1638d8118220b54064810b007a039c36e80b90c26200c40083b9164650741ba91a904aa06ac14843b98c26200c3fa88010fda568495a80632bfe476494b83f307e200946c38ba528da15dcaaa8d6085ab4044ad0900c8403081c20581b1189a088c0e981ff05da0c045f0820118da323440d80e70c26200c40080c9019e0b54591941d06ea09540b6929902f6321c5b295b90ae6506c9e842d5819e032405c861310061fd440087ed022a4ad40319297004a0954a3681e31916524462f420184e2042c11d8c4d03a6039c1768305060203d431587fb01920804452941d080a0f54adc82d506be3154aa6435f805a014c193d2fb00f90b56adc91a9052319cc1fc42018c565684808802d08e650548eb41ff8dba0bb41828301069e0d2c0e88c6b17b6205c0ff825f01ce02e430988030fea200406480cf04020a54591941d06ea0954629816d02f64a645ae8c670ae61d24a5985f318d224a4485855b0a0e13242d94201a3b256848da41ff8c1e18ac3fd823b04e2042c5ae903923b200b4ad09573080a46d41fd83d523fe314c1da921f072a0e5c88a9279051e050c37a835e83a7313407386dd05da0c1418091d12b4246bc15c81d303fe31e4264923d022a490c26c8499246d07fe0e8924283a703d4085903100a618ac2399531245907461a795f88363102c36f81b1040e0744205832719c2074c2e68cd083a7331419d82c705720b1405c862b0402106c48f88d110ee03445fa843d2ad60fec0ff81d3006e0a442398885111a226446f82d508da4704ad091a2864f0d54661835528021b7465d84f705720b1430980c9019e457caff91a48447034420541b188161b7c10381d1058a02e420581b1064e3314670833b04d6206c64f83b90836088c2288bf511a221dca18843719690ee63fa87ed0fae1ce4668432786aa08ae2e68cbc8363081c0e882c705720b1405c840b0c26200c3fa81b1198a338419d826b1036327c100841b08a2234443b822317ea10f4ab5956f06fe073c66f841908e6032406795a11626252c4bd867306ea0fe2111c60d064d080619d8c9f103609ac67480b90c261fd40688bf5085a114446788d1116621dca18956b196a08ac0e78415082e033c1ae95a107724014655810b06e906c616382b9017218ac35f83552802330c66486dd102e32ec27b80d117d6563412f8925124e24ac4798873127e1b9434e820108364b04ab5956f006e08b40e9829109ce06c425742018d7e500436e8cbb09ee205cac6892b127e1b94073860f0fea080421387b71962088c08a84310c7646da218c7f510021fb4ace42238472042c20a838520750806ac6892710e602e4ab5956f03aa33046588e352b4246aa0e8c40b040e30ec36f81d083bb10141d641d1a8021b746188c2f103202e461c826b03a207745ea959b124e21cca188c2d086e10c20eed40101ce184c3068803100209bc06380cd03ba10c4104843904aa572ca0e41d1a8021b746188c3909ee30bc135881913f202e413c86130c561fd435f8c3f01a22f54ad4958d25822494493803711e621cc146956f2ad6221461b822d039e07440e984e909ce20ac252805108f216cc61a851d0192574a0ffc1ff04460802acdc4f70be10c9e073826f018e082421a8327283924d63c989348dbf09d43f686df09421e1a0eec80310024a5ca518255283a07741558024a0db0c1494783032b4241b298dc5cd18650c9e3fa88010fda1fecade8326a583563498d8200a2bf0b14163902496270ae4163900d200e0c14a8c43c196260f0461d8b0b067a327a205c97d081630ecad38b0aa0a34e8c03483289b9737445e8894f8ae6372a43dc34f06a22c722ffc2f32261081eafb887b0bfe081c3f68c4d0dba18fc83395a12bf6414415f897d189a039c6838113258209c44a795b898ab31b462a8b65191a20540b9857727a1081eafb887b0bfe081c309860f1006200401e897d189a0424085863b0c7a18fc8af959b114a2c8cab980ab04aa0dd40bd867312e5566e31f8c4d0dba25f430787ed2b364b0404895f52a9b19ccad252c192fa0d3c1a58c6309ee31ac25094c0a2bf00f4309860f1006) (q (ReplayFast.packedGroup 6 0x106ca0a893493bf0fa42bb912c926b1b3c3668a2691670314100455b818a46a4acd8eef2b52156c1f4952f2b6233122add5a90b9e56e4ad485772b3603147778c9f18a215dc40985d90d7e22cc2208c8b17ce277c4ee81730e8a4e1c2ad835d06e255eca3c8be88ab727744ef93870e561afc289957917de145c2ad893517e122ce2bb881304ca22ccad255b9ab52173cadc55c787a20f3c0c282b2ab7356a42bb959b018a327c6288577018a3bbcad88c8b17ca0cec5ea55b18aee204c13287f50ff6287c511938706da1cac2f785130e1e24a465f8507121652ea64fcc9f198956a60628c33193632f2ad0d5a10826079c17355a7a92a1062ad2c9290bdd324e1258112970f031419e4ae584ca2b945c38c92a82b1ca4ad248b39166287c5118ca5270e05cca0a957b197e0d742894c938aee204c64955a58d721f5aad0c6cd0fea105420b828706e20b9c01093868d3b1a74667559d84960452acdc0c50dc20802abac59529814f0e9e185eeaa9b1a1c35e552d83c210d41b48414aa1b0a0c14383ceaa031a44aa14771970e1dc221dc7f50fda10ec3eb54dda9c61e54213896f0f7552ce32b8676a907531421381d52905529e242928ea9431b64aba47758b061dd2a48c371082951ce5fa842d19d1500e0c4940305a551569e88628a63b05ec98e541ba57a271aa0ac9630ab61c44a5354038e1a0f52a00c07320ed144e3fa87fb0a261cac38753e9808605aa9ecd57302214f46231845f0ac94f16a97950ca5f7134c08852b3850e118c38686288d3b1a745b8518f936a26dc3145001946e28e43144a33946228cc3144a27944e28a43144cd986da0f42484c3dd19250316369840b2b6a03122adc74902ee1fd43fd890b1166156a3ecc36d28150316369840b018a1b6c77787ed2982165433b40c58da6102c9c880e71dde1feca0080c5146a2ddc61d8ce1198a4d543ec8cab2002339c2c793d119b215cc36987fb0816039c7779391146a4d5461d8cc50dba4004673858f0e4a4f4466c874902e60f943fa84711212463ca54490980e624248a5c0450221400640d83e50aee030449fc92927411f663698eef08164e4451a935524f23364a0a87d886ef0ddc20a490980e60b1c25193a329011f663698b770ae6331440d8c3b07ca3bbc2059391146a4d543fa87fb19ce1d0c395836d0e1e141ca5d890912be1dca062d4010da6102c9c880e70dba3bbc3fd9501127e51648a5817320020d545118cc319764d5440b84f7018a331c2c787d90ae64f4465f47d9818a331c392858f04ca05cc3ec93c5197e050494785130926151a062c2650aee0314572500181ce1b743f687fb185e30e461892fb103213dc959858f0e4a1e3480086a127a34a3c289849927b215a2800c4f7185e098c40c87f50fda1afc80093c518aa106c0a0869b0fae56c49f452b3985e098c61e857715ca24a4459896327a124fea8094010da6102c9c886dd1dde500c1aa8a23198632ec9aa8265102e13dc93c8cbf0ae624fc49489632566505466352b3a9424acaa01d50128021b747778c2f187230c497d881909ee49e461a9403187a50562c793daa80730bc13194a115ca24a44b1857725655006369940119a11f660b982650fb15006619835519794f6e3f687fb27b501b6248806d07a94fa61d783712b914f6e39383f30f194f6611d8114a7a32d5c6178b7f0836528413183f9185605cc3a293c52af61dbc0a0835d0e220eaa9e4c58d29814e461428283114949e62c09278a71f4a642b5518f90d622c4484855b8ab651cc283835d0e1d1f668c785f28eeb144c9a647718eea1f643b8518fa83e24a4160918ea6371b4c36d8eef0ced4bee4fb89fb26a94ace3a18772a5430ddc387528f8b02144c2b252798a264b3a2cbc2730b2d497e8ec8333066a319264dc33b193546a68d48c389a17024408845978b2e17da651c0af05cd31466518c51066a0ccc6384c519a160d1c6284ca3994630fc19d8cc8a44f16cc121856ca36b46d4af251ff860a462a8edd2f52951476667f8347188d34260ba93d0917f22fc43e4c4b98960ccc6844c4b9a0a0d1c62551c188560fa44b651b7a8aa53625bfc3e9271d2d665ac834706662dfa5accb59066a2d72684c33518d5313e627834706663422627cc4f066a31ba8dac2ed060a476a8d5cc3d198e0cec65051a9993a0cec66151a3901a507a5f9c42d17e5457e12c9076a0db0cec64e506796ae0cec5b4503ba7ee4f22588c2ed20212bee947906695cb15dc40985f2867b0cf45728afb068e0ccc5884afb95fe0cec57d4ae5867a2b8c572833515d50cf681d834906a60cf464c503baa5a0d3419b8c42a01b0da496b500583120f52777c67101b91efea2a87be9c6b50eca0e4dada72217c2644c573191135861a38ba49a6309bc9f44cdf86d20eba658c301060e4192657d2f50345327e6748bf5191710b48964c5589ee1b7e13286de98a70da470f4c3782e655ea589c25f08464f624bdc81b27b6247a479c81311e5255e3a1855c91e70994479493f902e17ca495cbe7085a32ba479d4b10aee3bba100c201189a5004662833b193d037631c80dc90b315cc6d64739819e4a5a372c74507c61dca36fc8172b5e17ca06ec61501b91a762bb8cd289d304e412a44e783464af43b7443183120f4a1dcc03b051d0dd633e86a71282252444c888f2542) (ReplayFast.packedGroup 6 0x5056379871e988b0cd462253bb857a4eea62fc39d03892f8662f841f17c13176813915b057a469a5efcc6b17be107c62e5009a82a514c8048ffaa8a70b0c1649126a82b46948ac82bd20494f561fc837f2009402615d9008a777014c9dd4691864a1a429e2c7ed0ff64a6a9ddc631064d4e3e862819722b50c9e0168326a637259401795e8a44f0a1c91351c18cf64faa857c03926491c3638691c09a0f18c41474d059a0e0c1485783031a0d327e64f8d04a1834f145b74d1fa78a43045bc455b9ae6156c5cf4d0597a2341265ac26307d21d0c18d4c05996a2fd420e8c04939b09ac13189cc984f347c6134daf83ae55b268fcd1f07d250525dccdaf0ae62ee294dc7310f1932d6214841f1969356e5c1870e98d34a6c6348bb48e73032439c4b6d8852107c5b64d5988be11742514c9f97a2098c12e8b529807327c210842d1805327e6ac841f18492f2e3fa81e317961062613cc9f13ad301e6138421085a301a613cc27083e356a3bac7750b065152986cadb164d4bfe84580ff20490aa602e82a8962f2024ae64adb95b62b742138b16a5234a44a154d03902a340a56dc421085a2b6a97ec26b0be5489e5e58024820f041c2f8492190261d0c2b88920a3b3084c13b51cd8b1651928e0c13d0a4d44ee0ae936494e70da45398414a2271d141ee831a9ba310b418d4dcb8b7214a42a34dc58ff6529ca504b4183162d025d3d037174e487269fc36d0e1d34963fa87fb244d2d2e5a783dd1695347ea0a83dd1375340e4048d84993f2a0c1ed8a608e531ca41b683a89797200c400813509d1206640c8450978320542284b85981e34fc2138d84970704cc0b54b819b96253c5c28bca929f15dc2ba8dc481532e044a780a917062e162b88bc0929f2e0464f894f17092e0668180a9170615c45d08343170102a62bb85750151340e64f8b850ae6340a68ec65f0921346e07484ee8637205418d407181ca01c268cc02d25fd345e40a953c9a2b00b497e828a97a309ac12f8265169d2e9e0cb9112974708ec986418581ca06140384b8597a22e9c1a18b8497072f2c5d18343170534469e8938e9a1f08ecace4d0d807638ba682cba304b2303a681cd1b068635f2054c0a91a3134063179530993f37446c183431a3902a66e283431af1029e05480a704a90c8619095a096232c447ff43218642024464f93bb04011a4634882e6993f0c8464f80c50da6497a67dc3331a01324e2c5947c97cf05ec5f380248643031498d832116b131a62b88bb2950b10bc0e94321a6360c841004a7384860f42190c321018a4c6c62746cf88c657b2190c3210b9a1b3a526c18925660f5200fc01f02d5144e8e6916705de44ea190c6cf018a144c19983350642173c5ed48a18472514a367c0c52636497a2adc5771add0c86ad087ed06424f240628513066a35d40628513066a3bbc98d855b04b2568419088090d9e09d43669495114229d40628513066a3bbc53993869143293469e46cfa97a0754ad288c306164f52190ceef018a4c6c28983350ab60c846258eef018a4c6c28983350ab631442bb881304b2031419a83330bde249c49e95550b7231a22adc6cd0d9e106c211842f150e2a146a2855b0c510c86ad080c50a264c6c62582590d9a1b4406283351dde1fd435f87fb102615dc6ae8a7314ea35d407093872b5234f42f78929124a249c649886d114224f4aaa83711ada07ac20c82cd2a86566c190811104760a5403983d5295205cc6924c938fea1fec1eb83e31a4a0db466c82430476569a289c51326360802289d31b018a313c289931b018a324c67d83470ba62f5a67dc5d317f1324e28985c72636031462580c50aee324c1f484292259324e2e68cfe8a274c6c0628513189d2fee11d8c928a27144cad0931b0fda33ec2e493c917f533ee98d8d0319f63142681d31b1896031267dc513263603142bb8cfb1a060fa4215912c9a07173c5fc4cfba63647640624513ab424c6c06287ed1a06144c9e485b51a2a0964404842f19fe343c8e081d711a2233443b893d297607f2526d4d504ea1fd41b88419048a128408a451384b203146828d1f102a470446788d11196242c4648d111dde22f45268a4f270e1b4468685df0d7e345c67d94e3298a1d0c1ae85131a31345e5268a4f270e1cac1b88d169a074c6c628857710260964062842f0bde249c498893d11a655548e08d030b72096440985770bde24c446991c119fd56a6a5e95a511860c2c43b8b12ab4b10bca5e9291a5225362ad0d31b06793a9e2ec8ea72b21566e401880105ce02ac0718255021a05b403981a2aaab204caaa94bb86165212946d0b705e6431a68bd3872af2144c283851729764a3468b54af860a0c0c826535785e644ca944d28926ad52b6a5794acaaf71fd43f684d30fad51e618282ed21a9084621a837104212b961f18ae4a82b26fc1f18a56a35746a45408347142546a61a5834f1409419e4c78351142522ce8c582b9236503164598675018908ae80482c7224d0316ad4822b018a0cf464fc2710b2202449dc824b17e3058c0e24be782aa070a5c3c58b26991f661f887d8944f146c3874935858e402a115c22b2b521fb49e48b868ab71b343fa83712b4108ae062822b20ce2dba115c0c52356156c11585cd199d08ae2ad8eef045622cc2e6893493bf01141498041022124d63fa87ed13be))))) (q (q (q (ReplayFast.packedGroup 6 0x25947098def00764cea0dbcecd020a57ea058c82f0162184431585df0bba06dc028806508ce235c41688e3120211fc254850b1f1a3e1c1528e5a9da714cc9bb41b78c563d34480850b0162238c2548ed30c2218ac72d803f0126062c0db846711ba244c2ee85d90af63ee47d182a58a660a9272dc0b10c7e177c2ec8f951cb611bc46c88f91f331b8c27f4f9581621b8caf54de385f20fb2058ced30c563b3401d8f832bf622e4af588d711c2238c447882d0c723ef47ca80b11f323a3a058cde30c2a184c2ef85db0bae00fc0998025012a12ac7d380b50162069c0494f958bbe1774028806508fe3e527ccc35112993b4e07a862b1da53e0e23693ad0a17176c2ee86f30a153b3631c863f1d993b4e2ef85d90a021bfc2334e93815a009272ac5db0bba1bcc99d93ad0a1512a62ef85db0cf612a270bc07d109223fa417ce551c2e177c2ec882f11ce23ec0828500905f395470b882f1f06177c2ee96009cab20bc24f8f82905f20bc74985df0bba176472a8fcd11aa235c46e88d9105a244c47c857b0a02062c0cc8e172bfe03d4049803d2c0939564178e930072177c2ee85d91f5222e499d846d1da63f4c2fc849509423e6470b93cb08fa395447381012bf13ea62ef85dd11ae20b424a84a12c0520be4178fd329be3e0cb048fa92c1623dc2ef85d90a021344b02c1031ca920bea6f8f832c123ea42ef85db0bba19ec25488f1105e127cb02560189265802b05c5df0bb6238c25484ab0cf6026c7e984d11ca95826a6f84c11f05581e0998024ac0b124cb01ce172c033e6402a847eabf7177c2ec95faabff177c2ee805100ca11fc7cc55fb91721bfc28054dfaa1e3b4c31b85df0bb222e4af588d911f214041a8835729bd57ae2ef85d92bd557e647d8500abef1bec1b24f5d805201f24bdc26b12f519be13080791eb919a633786690c5157d63ab856aa90f1024a4355ed8da64adcaf6832aa9e318d4a7855d7abae4ada384c01901d60ad495b47058e121c1440255ef8ea62014384856cabdb03ac17455eb917213fc37fc8fb11b51bf637f86fd100957a612d842f017a07f2482c6f502525594482850c82cb055c0b293a69e8f208c96d4f45885a36ba3a6cf471e8a09523a5c74d0e9618a2af2c7430aea1dcaaecc74f2ba7121498795d1849613ca962c8c7258a22a24abc1750aea255a2f9c8170be55736242949a8d1702e411045f384d213f42f94521852e0ef2041c74f0ad5020629085b28003020c00080808cc71a2c25f41df8cc620120adc15b02a611349d3825503be5082648d4db004a4e9c031832e966b31bc57b8359192121ee59a887b06b20d346684b35963a2cd41a78b0290f732f443d8d708c1b183430b86bcab8b096c21780bd03a556e634486bcab6319ac3389314ab4f0fdc9fd55a18fea1fa4375459984e61664abac8250f0d054631b811f258d052e0a88005029535a631c86170d12449433b4d3b823e04748fa4bd988422f62605cc0b1a76109c6b44c0397b631c42138c58970b300c5c2556984e205740458220aa8300ac236489b8062226a681c8131a0533663aa8cd8986f0f8c61b54038eb6500a947c753251d53be0179582a92718c4aa0544f904a55d23ecc7550fb108463d1821088631d6c21853c58cce57aa385c1830e1510e621c94928aab177c2aa52bf8bb6513a04bc0972ad1142622b850899b715c495f416f82e605ba5b9cbfb07a5074666d81d116e5457e408915e991f204c2f74329a5c6119a06ec0dd06520c8425093c498ff0104ad24bb9977236da194cc7f065131565b88ccf0ae6333232bc629231e28cc2b98a2a8653037424f87f50fda315432b93110fae10dcad3820101ce323cadf8328991f039c71a4a4d949a4b3a642c1ab04a92d8e6478c850aea2d8a6dac5751b49315606e95a10fda5304048869b0d7e1fec24c85cd09a6131c68d80c517f615ac62a8859069e0d2c632485990b236d2390d4ef0e4154aea9588d683ff07fc61d55af8b521c3a74bc63300723a5aad3c0dd0fea20043f692b507e60c82ad2c6430525344e19d83551a25568625080dcab3b30e45ab85771879322647c8850976f039c0864b678ae635ea42cc859176d2d866448b670ae22d82644c5771911321e5b28573190d555640b95af0be12f865f08c6ca8cb30bc61e83dd1855504e6178b5707d230f29ebc63f296507fe0ff8c30a6a325749a89584a3bf30bca708c389def028c77b4be987fa2fa286ad41307d940466028cc481bb03740884e97a7ae11b206ec0dd18ff19d419040ddab3a037221dc17b27150376aaa8c7f01ba1eb43fa87ed0ff610ec3eb84370642080406280450ebe4f1436b86db01ce4e4471a91ab0936166c2c795730c52343c3768cd9056a0044028801b02d63a5caf795d128ca576274bc2ed060a43548e291df1d2e4042aaad5552b3b1cc4190555598fe03743fa87ed0fae10dc10080e71c6a133caaa54a7a94e0fe268ac2c71a29566e19f83551481555633095550ced31fe34d87ed0d7e0c8410080c50e6255d436e80e72af64ee426884371c6a55549e2856f0b1e3156acd8c7f069e2d746b78c5518c5566e1a583471ae155561f9878b2b8954f61f383e11949538e08f8c56a9770ec4a53c3bf075d525600d82b4a8cb18cc38c93b312c951560179324970714b45c1435f857a0d7aa29c00b00f5) (ReplayFast.packedGroup 6 0x50a46208df30e4a37fc1608c288e4b50a46208f051be61134a748eaf05720bb4614469f8e6220ea32ad4c900f9157e13e80991055155e38e8bfd0d4d146ea3089648a2f4ecca0a45118c6a552ca0a450b901a1efa27fc03b007242e2275c7330e4a18a2273c3a30aad08ce12f93e080ef08cc03b85df0bb621342da823283d307a447844bd807a3a4a119c0770bbe176c2ec88b71b3d08a60bf812b84da0712056c3a1071e105203bc077015a04ac11982290bba176428d43bd9046207c39f4077846608a405687ed0fd201dc2ee85d9096614ec27684eb0abe36aa119c5b5045313fc056850b0452176c2ec85dd1b7a0f5c3f687eb090a04ac2c091cd097a2f1c38683bc8453142c05687ed0fd601dc38887e30bb608a411987db0bba176427f8dbd090a04ac8e684f30ade2f1c07484e7020a2d0a27fc0770c7602b4410850b0ebe13fc03b85c30e7d142e056850b0bb617742ec8dbd104a3702285c50b015a1fb403b85db0bb2373c3bf95d88a1702b42c2812a89ff02b42888821104a13fc03b87030fd61c443ee85db04521f6c2ee850b1b8635dc6e085170caa15841eb83dd281634ca32ac5db0bba106c2168421183e4a0c6a645618f7650945e045178bba176c6e08d771b8601dc38887e304521f6c3d0876d12d2234c4b6842d0842307c1088d4c8a1702b403b87010fda1fac285451189fe01dc38080ad0fda1fac2ed85dd0bb236f4285c485097913fe03b8701015a1fb43f484b309d713b42758896897b195427940ad80ee1ea40568701097a12143a344bd80ee02b43c385db0bb212cc3958db2815b1ea43c380770bb2144425e80ad0a762a6c2b094a10966142a056c0770c761ea428884bd0f0e175c2ec869f015912f6231846108be13fa056d4a1015a1e942548629097a225c1288517100914463d4878700ee176c2ec85111b651ea63c385dd0bb236ac2ed85b91b791e1e2e187870bb617742da8da88f0f16143c3823b047a4f9a288c5310a7614423d0c5db0bba35dc1f48bbc8ac318ec03b41eb83d61ea420a45178fe615842754511890a20ba247c4610f4104ae3f687eb2ba502b630c861d091e1e9203bc0770b6a04aa03bc8c1025617742ec88ff00ee230405685dd0bb220bc6d585b9025501de460812b015a01dc2ee85d908c6244c2888aa71b56145ca5085a909d9244e460812b0bba176447fc4850a3716e46d545118a36144454d87a491e3079401248c18bb2177c09588b78b723642440cda50cea368c63b83551ac520ee40e87e587ee1e323d2d4a109da13cc25e824b2bea18a2275c24509d616ca095c0ad0bbe176c2ee85d90f4a1f946de8d9f025620be2b3856504961fec27947e58bba176c41d882f0fc91146a1384508fcb02b43d285650b8612143f2482f815a177c2ed87eb0ff61e1c11e882f112e21362e18d8e905f02b43d287eb0f0e08ec2b3845f0eae1d4c03b85c30bb61f9454b87a08f4b177441785db0f4a20ee2e18da8905f02b43d285df0bb620bc2428d8f0b861e92417c5c30bbe176c417823b047a15ac3fd84f31b1d20be3c387eb0fda15acae887e58bbe176c6c747a58bb2176c55885df1b3e17746de8463015a01dc0958db31b8a13cc12595f5261e1fec3a984ed0f4312d4314474789da13bc3fd8655849615b2315ccf925b10a960f58746815b02b415280770caa18aa34fc5b9153519562ef85db0bb216046c88a9b1b662a74242850b1a4a146ca50462b815a0a9403b85df0bb617742ec8aa91b7a365c5538dab0c561fd4a508517092a16cc12284ee8c5717742ec80ad0bbe365c152849509d902b62c285b50159142e27688970abe123c12284a90b6513fe69284ec89531e843d2862888e70fa46e844338da2225a152c2a50966177421985df0bb2365c2c68d8c88670a9425985df0bb216142c08d90854b0a94056440381d213ca1dec3e325ae34e2152c5db0bb216042c28db2803f004c00f42358cb21d4c314422f903e1baa056c5db0bba17640568da88257177c2ed85dd0bb236f42428d9e816323e4478407788e618e403b85df0bb23df4058812b11ee3e620dbc30f253d04ae47184a909923db2058c0771efa38e431f8eb10206177c2ec850111fe223c96c40ad8b1a36f203bc82f0c2202c431c863f0a16235c47088e3111e01dc7098def095200ec72a8e051c1616a42648ed31bca348c6f4407791b223e446b88e30bbe17640db84a90a0213fc08080771c42132475d4077815a01dca0c40ad805e238444792f311ba244c434862b0fc608bc11487db0bba1764056894d2a46506435180791d2e052c2bd8432815b177446b882d0bbe11fc07a88e3095218ac0178f8311c22124308884d1106533c03f82bd02561bd47668e61054a3e1c05680ab1e1104ae46085dd105a177c23f888f25e609e408b84550c561f943f187dd045e08cc09583ed05f21a7c201887f1cb6195445b83bc8257177441685df08fe223c47184a90c563e0c22a83ed04f21f943f1822f046608d417c869f107621fc415812b1101213607a884d110701e4a0c484d8bba20b42ef847f04f2238c254862b005e3e0c447884908aa18443f287e3045e08cca67807f057a220c1f6869f10fe1bd4426800f012a39847c382a59c8e0a9471f4e619cfa39b473393231cc13e1e10d94669d9b23844478de29cb71bd41b1450b8c56)) (q (ReplayFast.packedGroup 6 0x30da0c7c1d5084e07f204ec2f90c620ae418b86e306e9015e04e8f291df63edc6f08df3049a094411f8247089611341448fcb0de6015c7b0838707120dfc7638e890e9a18d401b811f05760a3c28892c72592222c0c78195120624ec287871d0f26075c3b3876307c60fa418c8cee80af015c34584cf00ae1a2c725829905123f2c04e8f291df63edc02b868b0f6e18b444d8e89071a3b1c26091c11f410a2604e8f2900ae1a2c267838f1c963b1c26684c11f8e0a247d04299899a3f1a04ec09d1d8e015c026868a813b1124226809d1e1e50a4a8d8e5f1f8e3e8472582898c563eba04ec09d1ec20a246f98449089a0ff418b8c9685130c3c17a8fc728523c3a04ecdf3049a094411f8247013a3b1c14483950e9a0ed415d829f1f8e0a6418882f91c96397c787429f813a3b1c6f9823f048e09341288289072a1d3415d83b5053250a41768f0e8533112c615428980ae1a2c1508fc70512116414f42898532392c04e8ec705423f1ca148f0f05ee026402b868b1d1200dc6f98289072e3f2c4a68635110a0bac341829e85430a64725809d1d8e3a2401b8df30892113496c83110c6222141508f0f2a360b941718fa10cf2025422c828905d60e5c7e542a1813a3b1c14c8e4b1be60c5c4b5429f89863e8214cc057099e1a2a144cec71be60934128823f048e112c3a683b5057630aa04ec0570d16093412887f1047e091c22587ff07420e7c1c9874d038e1e343ed809d1c96397c78782f309a23f1a04ec2f11e1e50a41858fc680af093412887f1047e091c22587ff00ae3f1c04e94291e1e0a2414c829f07420e4c3a681c70f1a0bc43ed429f853e3ca414c8e89051202e402b8fc728523c3c224823f048e3d8411082fb03f22fa214fc2991d120a2405c80571f8e0274a148f0f08ca093422482510fe208fc123844b0ffe0e3c77d8381070e151c3a681c70f1a3d841108d4905f607e4a978b4a8533015c7e3809d28523c3c1cf8f61049a094411f824707323ad43a6428980ae3f1c04e93cb1c95027664a8ec680b70c34a8c405788ca02747e580571e520e3c14c840080af02747e580571e1e016c44e88ab05123b1c1d08f6107fa37cc1268251047e091c1d2839b1d121d3408e83b506c10a2602d8899110a015c6f18f0e80b7015c787809d1f96016c763828907423d82144c67d1be60bf41fe831e80b7015c787862f0076016c05c84650512028404e8fcb05f20e8c7b083fd05a24d247db8fa10b5214da02dce4b00b60a6676380350c5e20cc96c41d9a9f6226444292d880b7392c01a80571e1e02747e5805b07423d840fc83a51d11016e17f8df329fe213c44c83172b09015e02b80351cbe392a02bc0571ec21134224951b1f4202747e5862f00b6397c72581d9074a3b1a0ecc09b062619ec96c93eb110a22344718855095e030c2cf84270a6e0b447db405b80ae3d8422684492a363e847448e5f0c5e392c189809b03f24cb202bc09d1f96015c3ea83fe80af02747e5844d0892546c7d08df31cbe392c0ec8e89053e106c6f0824d04a210fc11f824703de1f541cb874d076a142402b831107423b1a02bc3b5023a026c01a867b0c5e115413d80c3109e214c42b811711c621fc4158865117625241b084af11521e5c37b805b00ae0a640a394e703b61b2c0ca83ef266d0a7e0ec8e89023a397c725841b013a3f2c6f987d507fe1934150829f0a11193622684492a363e8404d80350c5e11546f9827b28bd1426224844b089a33b467a8cef0b921e54679826b28f50ffe224843c83b302741d18fca813b18bc22a8449089a0274787951b1f4219ec72f8e4b006a11ac04d88d711c223744718869127612bc45481d91d12240433d8df304f6378421f82eb1e523bec7db86f3023e1434a0a85a10a1221fc38e814d0e86255c3d9864d28710bae08b827b0dea047443f882b054255920ecc88f1be609ec6f0843f25b23b1c1c68f290dea21fc32986510c9a3e4424c8e0f00a6003c09481d90e3a1c7c40487af284624da04ecab10cfa18bc6f08df3087e3a241ff846b05d602747638aa71e510ffe744867d0c5e11946f08df3087e1004794846f013b047437a803908aa09ec46b88e111ba045c43f8869013a24ecab283670c9a24bc0a6871d0e3e07541ff82592bb92ac61758ec70c5e37cc5a1846d062e4aac44c894115612d0e46d8943156319f4179929f073e3d82553c67d0c5e119422a8df304f60e3477d84011d123edc01a809908d6047c37988d71056226443f829f2b092a6e2f2943e952f039c698491381ce55c447fc82709a61baa478c63519e1230631b958e916f00fcb03484d888a05cc42f483b997237ca417c23f049a0712412c75506da0f52410c7a32921200e30693388fc7039c452832d04aa1b6cae5462b8c6218aa3eec1292bed1f6e68f90c08c5700cc188862a8f7f185c30786768f53186c30986768f4b187430a86768f434b3c9494787a8fe4f14218477f889a209c369880489d3112c0c084e90e671d441e84725902a05d4a0d95e487df203c40483ee8d171a2c40187f1089a1bac100468b889208fc123844d0e4a106ca148f0518820bbc75a8c99192e3cdc1fe841f1e3a2f941c1868b08011c963928dff1ea250a46208f051be6093411f844b089a1ccc17882ed08023abc78e839f072639e40e18f37032e0ed45be4733889a) (q (ReplayFast.packedGroup 6 0x25449b591290ca621fc6ee86832279003e23183ef1bca09fc6ac80210c42114c22e861b08be1184007925324b6498c93481290c6a1c744a881170fba0d9c1d983fb26d60ba48d891d50ca64fba007c6370076118c6f2827f1ab20084310845308ba186c22f84611b3e494c92d926324d204a438e895112b6045c3ee836707660fec9b582e92362003c8ea4d9f88c6379423688d711c2045c6cf4de58df61bd493d4d9f84fe3564010862108a6186c22f846108c64c9493a927b24e204a43ee836707660fec9b582e923724774007c05d0146003a1f7cd9f1ba233dc8ad845d24220fbc39b941913260d1c1998cee87df367c22f921708c2486430d83ef243a089c26c8a909bc733dc22e8039006e45da6e8c3971ba2378667b916b132632c418484d3232d37464c98dc38602264c1828303248e134c84d4d9f99ee370c6cf8dc5858a0afc8944d9f9b86367c4c943b98c6e0ee26e1c993142a19d48d54da588ba33dc16291769b3f007469cc347039d22be31986f50fba22bc4ad871c99ef53a46ac4cef839e292258bc0312a092a1e1f9938291df1364ac788ef11512a0e7a484669503058c2a34993a74a264a50dc2790066026ca1949939502117c2309519230e45fc8c584d9144a352450282271436264c1a28a349503031422e846124b6117c929925d09da13645124a7d839e0b9a53cc02d0c624bdc1464a758606564a49ad481057224d2538c62f05fe1a9c9718964903b207494d42a98ca60aa245cc2d519ee22e2521c2d31559288e53182d3155d281622f84611a35278e2a685a4937f073c5218a050666288a113c45f08c234e20e7ca751b4a2a1c1138b17039e2a046a48a710c26188422f8461144610f435e86a306a348dc91e84d92485089e58b8a751b4a2a1c0e78a811016352453886c10bbe278c309862108ba118423182a514f2075c3c98a230d7a1a8ca42897512de21dc26a80b92ad6074c53e822704b224cc4df83510b322a0a58bcda514ea2a1c58b89e2839f29d46d28a8713c6073c58bc42f1445299634d8d9e839f36940e78a7513c6244c53e825f27ba0b3454380e708c2118c33a8a8327f226fc58b8925117a33bca158a79054a2992677c25f162e249c49e880d08ba118499e80b919dd244e36989129b671b0427b955494eb173453a4da5952e073a50bc3c70569161e22f84630bb217742ef8a8d13822a2c2c38a76940315cca0f418f817a096c27c834908c2118c50b842f2b1a249c439818f2ade28041528a0c9b47117c231817302ea363e52e8d8785a62aa2408c811157a205c56048119022204c55d4a8f89f213f454749e193c20b4c4f44d778ae626c2677d4d3290929de0bf856694af16244cdc74f27a10d4622f84630e8a1d0c52b82d314ed073e6a48a7113360d446bb8a7d09f2361c34d86b914462a1c0e78d8f13c5073e134880d0be2249c439846108c610bcaf495c519de073c53c878f0b65367e05c84d49b0f361c6c7c5cf14e9361e010845d002e118406a84d49aef170c53a43519502266c1a88a229ae3117c231817f0b16159a6a6c42729b1352636e845f08c203cc27a4d398da213b2699c45f08c21afc36084f51511347622f846101b2036c68e4d258aee15cc6928aa10e9e2a52696c45f08c605cc0ba8d1e9a4b15bc2b993d115291cce1b487329a3f296c1698a949a3b2a249548a489a27504c5b04cb1996245aa0eec1dd0761325e64b8af299ff338c6758c8b17ed33e613694a299eb2fac1a98ad899e735bc1a98b328f97314ca3847c38f961f0c4024cf18c82310237fc6ff0a0533be12f938899db28444fe8343140532e63438689100929365268200995f15dc0b983e32951325e1a68c6a949b102c19085088917122c3ad8a4c966b2cd41ab8355159d3256191944328593236a3893a2988f57848c54c41a6aa18a4346832c98530d241a68c6e964b2c9457b834716192d961b4843c877b1c041de4ad395a62d9260fd44504de095408980c7252d2ff65c0834b11552fa62d485d496fb1a1c34693e296cf0d1c1a78c8c96c745ac181909a96c32d5c61c8c2f17aa30f461f857719152d2e5d28b671b012d1e17086d727c504f609e92ce96870c14adb4ad395a60d4c5d24b3595922d741ac8b648e5b1c8c396862895634564182921e954f23d4a46496babbe2dda4a6c94d1669056e136815b038d25364a6835706aa2c924a6cb4706a6361a4a4c3f12525240e0ba857303464bd42ac48bb8a2a151a455cb6116c522766328343188d226e2488617097d222e6898cff067e35c2425c2f11095217619792b71dde5532425c0352a391d9e3468766906718cc9d847ff88be122c93c86288fe32c842b88b1e8f5f29fc1ab89988f2f117c24581830f2d1e8637a83668f2f15a428f862885b70ff469682da8ecf50b417280af065d1d8ea0c88b90696435237bc8f519211a2e16294188ca3238446a464d8aea05d465789568a6f15c41f5817523b6255a288c6d11a391426073832e886703a4219443f8d721baa200d3a309450ffe12f85f087df20e433b43758d1a55ca1b0c17d2b950c7e9de814a8633106c18095b6862f1d6c80242fd833a549217bc05305ed0bee3d093a285ef0b0ca8a42eb8c8a0a4a168c3152b090a8615a935d00ce0cb214fc84b10f90a6637994f0851316a4293424d8ea2569a0cac17310ba) (ReplayFast.packedGroup 6 0x181c304847909ca1c5c4158fc1053d081e0fc845d08c6440c02d90c283f7117c231820701360d0c01a846911ae23744718901127612bc25585fb0c0e19fc34081fb246a136491f41fb84be17742a5854d0a1e3d5408f812703f643bc4388545126648e440687168687117422f846306850eee2dc8ab2868748a42a5922481d30eec0748a8d1a92293c4df822706862aea2a7c56f118103a61dd8195137e03a4545834188be11841a08d1b13450d061ac8227155503a601183bb137e15cc4dd80e906822704522854f133e09c40488bb68a9f0d3451243419a9228144ca8359044e2942074c5730ade117423183410a9e22d4397854714a62d0c074816313152d0e22f846109dd294e0b189c08a9f15cc2b7845d08be11842a780d709de2704345899e93c7117c23190930a9642622a7c54f040e206c220825f03ae176c19a834310fa216c43989252ade36bc1ff809b006202fc64485028a9f117c231854f0aa648d24ddca91140a35244d6834114a5230650287df88ba117c27ad37509450eee0ca80230b9a13d41dd89be8d17024425143bb8ade0eec5568aaf09fe168627b8675155513fe216881b04be075c6d685f10282249c9be893d0e2213fa1ddc81b0882097c0eb85db08be118c2b988b5040e1a2c3ef92350a9e168442d83bb28dd1f7e3ef84d928dd1a2e103845f08c61a2c27285a1246922d62168ac513b21cdc0b183f707611a2e118881b0882097c0eb85db08ba117c10383bb09ca25ec8b1868b244913d60eb845308ba117c5548987157e1e4c4df844104ba10b410384f510ee232495f81fb03fa16942728031023e458c91280df11ae230227ac42d101e189430986210c3625d43de869b168628ca26ec42d040e203c12e84410f26075c2ed81750776137411b887d11a221cc4b6819b03f5137622f84e52465136e2ed823710fa24dc48d89e28777081c22f846309b2136c26e9235046e153449b420788be118423192310a9648ea0cac56f08be118423182d327a2159c4cd8d710e821fcc3fd816d0486092c2d984f5184e26ec1dd88b51162232c10389d7156e2a445e089f104b2075c76d8a53039e06c456285cd03292f062b7899b1ae2275c5e085c915792f062e78d24840f117c23182d30ade266c6b88c27040e15dc4e18bc11363173c4d84bc18ade35c42bb89c308be118c2b3824b08c24f443fd84f51382090c3f985b313921d040b689bb077622c446588b504be075c76d85cd178226e2103c2070ade4f443a0845f08c60b4c4cd8d710ace309c0b689bb077622c446588b5049611843fd84f504861fcc2d989d115662a3454e85cf13da173412c81d717823b6c52742078ade4f443f5845f08c6081c2b34bc1839e06c45e08429147926ee2b7845f08c635c44cd82d3137629842bb8a5b0b8629722e5c429146506562b7845f08c6159c121846127a21fcc2d9824b0fd635c44cd82d314b62a844e18a99088a34942ed8a9d0b9653044f389a104b2075c68e81949bc3173455747d588c2118c9cb87d51a7729a41528aa48fab09740eb81fa89ff1e4c40787ba887327242b98ab287df234c0d840238c4a184c310845d0c3613fc1f7821d00461f541c4839502c634ec4e28ddd1bc210e48a9868b23f110e627f83ef043a1f541ca8d3b0046188430d81630c2618944e28ddd071211742318439228e41f48fa80330de60c0ca7844398c6610e4379871d264a254400295609bc3117423191eb23c241e48f38035123937762bb8dd18b862aa269dc3ef043a008c0b18395071215bc4cd845f08c60b4c69d8c2720f2450c6cfc3032a3134ee2b7899b08be118c169845d184e47823eac3890fa91f7e48c85dd0a96154c3ef47d5872a374422f84390a9645248f191fb00761da448e443988c610e2011c56f0046005c22f846302d6279c1c483951a7635c454a8dd11b3e02444d08ddd0a9645343ea90809bbb45243ea907e9b3f367c6e8c45d08be118c8fa854b23e5367e22f84631ba2152c8a48d9f202937468a690191b3f0b24a0c4d7188be118c53b4d3b88be118c8f191e70a9635c454a43ef89fe15bc9be83ef1451279654a93d10ace1fac10344ff874613fa457c19b18ad1f5605e951889ff0e5c1c5845d08c61f54457854b09fe451c83e90db23c200cc69d953903362184480850d0bfa0b1496344ff8faa13fc4f290d70d1642e24f2c11f13ca450c785953893cb18dca8c8c5703360c0c83c48af88ba117c8f9914921ba478c27f86372b2a4d04a9c47d588ba118c8fa8439a29a1a2c8f34151801e1d7c1ae86250c26054421c85cf0e7d10e667b8993004218843e8843905d246d20a8c00f0ebe18943098151115e1cfc3ea8de0915f117467b815122ee22bc8cb862f08c646440948dd122b6003c2a290c51bc611b446b88e1022e21a472287dc915f33dc22f815122fe11848c3800f0ebe3744388835d0c4a184c310869b0fa254a435e85450b860e9c8c58227083613645498a8d13ca097c2854151801e1d7c6e889930c4a184c010862108ba118c457873f0a8a367c2698dc305ce073c1818347211a429c82590b107d205426e1c2ed060641d26cfc993060a1174911868b24cd22be4c987d51b850fbe4df83471411003e13f8cf71ab20084229845d0c36117c230846307de37940079177230e46448bf9199025218cc457871d0766)))) (q (q (ReplayFast.packedGroup 6 0x2a54554881b04d615bc230846302c603a49be8aad0e221cf45578a0b07ce173c4f4842d0ac21e543c98d3a804715bc31286130c42186c0c785e903f61c8401185710aee27140af89e91bc21eb414f415f831e008c2b8875f0e4207ec0ca85e90ba216f40af8aaf0f262a92011c9bf031e0cfc3908aad0ae6275c0fd81630ade008c9be839b039202444d6835314290cfe0fd818f0ade03a41a185730cea26cc4e98355039e0cfc4dc4343831e17a4390856f03f616ec07483430e6e118c22e85470282189430986210c36271433a8a0b1556378412f89bf07ca10b425788188687154c4f441fb831e15bc0fd8343152a35c469289c2868715c455042998bd217ec54a41fb937e063c2f4867503f615bc4cd8a0b06aa2aaa0cac18f004615bc1d08393073e4df469289c329d207220c7c0230ade063c2e1872115520a641a18abd0aea06544e843438532063c011856f08ba118c39b83fe8533063c2e185cf13da16e455984ff157e1c84554856f0962278c14c8abd01d227442a78a8d09ba26fa14cc343006a075c55f857510120a644e844b1831e170c27f8abf0b9e12c44f644ff8b9a063a26dc6250c26188430d89c51bba2ab21ffc39f0a8d065622e846307422a020c7ca9d0d1615bc22f846313c9008e0ca845d08c2008c1ff85710ae6135411386750d722a444eb8aa11472342c2e789ad031e27c21ffc0230faa06542b786250c26188422e861b08be118426a84a30cea1a6c35c8abd157e28cc2ba8809153a27442e785b9012227b455995c5134d008e1ff802287eb110422381cf149d008e3ea819500460d742b7845d08be118455d85710ae62a7c56089d30b9a173c2dc83f5158627bc55a8a5f101a097c0eb8793088a05dc2518091135613fc26d8a8e89ff15bc27f89be87ff1f541ff88c1149e0cfc50748c18faa0ffc0e78355141d22d636086c30fbf2a346a48a4e87ff0654011835d0fbe0ffc442c359137d0ffe40b85730ae2177422f8461131626b44d083f50b9a173c2dc8997135e26344d2844502ee1d2412f879303ae0ffc4cf84db89de13b406b86bf09b50ffe40b84f70d820ffa3efc1950ae61f542b7845d08be118450284a309aa024434d85fb1382182412f8db28fab0654345c68b0faa1cbc2b787168fab15d42e189c289eb117422f84f48e5f170c55044f5a9aa13d20cac1950e43117c2b784630ace35c439043ff926e24b41ff472188ba117c2518bfb26e91c5ea2787de8d17165c22e861b08c213542cc933883e70d641a281f2843b117422f868a832b2a542b786250c26188430d8195083617345578717155a20242e18aa90aee271414f89e9043a16f49be8aa50e221e4c4df8a0b04d60f9c2b047179ba215bc0ca841b0c4a184c310845d0c36118c4df87370b76151c4f4814102c61f544e28873119a4f3c5054195832a2ab42e789e90ade189430986210c3617346ee89c50b860a7e2dc829f155106562e789e9004615bc4df8de106ba0652257d4470fa90656216845d08c61cdc2a383a902820f5c3ea94470361057e5578aa9101a15bc31286130c42186c0af4023832a008c257871713d1057e5568577138a09b40af822126fa090c9a581e10e22071c0488a6907ae268c4df82690842158238bc5cf15291a062e48aa88cff173c2e689f2895f008c25781fb0c1215bc33f89ed01d215c44f8467f804612bc2e781fa8c13173c2a9cd7713d907ee2a981fa8bf72a742b989c28b77059c39b937c8aa715c454e44af8b8617244f340e988ba118c39b8a808047008c07484af0aea1d7c2a989c30b4b165c3d445538b86008a2a6c45d08be270c34589a0804703a425780230ae22a741dd81d70aea27442e68abf101215344f18343006a0a6623488e110d2058c3c9856f26fa0a6438887bb12ea0534464811f0b4915362b884b18c4a184c310861b085e28ca257c0e9032a15bc31286130c42186c1038aa90aee271454a85cd0b720a7e5528813155e117422f846109461354048869b1346571451641f3839e292a074c19501d207cc103c5c3152907ce103829f03e50c366a48a48853f170c074420781d2008c4f185c3040d0a6622f84630531081e1038aa0853343bc2a590f4840f0d0c23182070a9645a4a8c944f017a2682103c45f1b3e458a074c0e903f715bc22e845f15422a7469289c3137e128c33a8091153e0d644d041f3937e10a451440e9832a15bc230846301d207cc5548aa504be0a942dd8a69155e1e54a62880d084e520c45e814112de4df438887ba83e703a401183bb03e6278c010862108ba118c0fd854b20c64294a8c842905ea073c173907283f70084310845d08be428482e951905ea10a453e907083e7117422f846108c607ec0f9820700b649642a5924c840f117c230846322f6152c8c241f383f2117422f81f30a96081c2a290bf00b643f2103c54b08ba117c103917124aa0c340198298840f026c22f803508d2235c47184af0bf6181c9929183061a545a0f9c45d08be118c103854503e645f402d925083e7026c0fc81f304be177423185510aa60a7c406842f096200d4a8c8469232a235c99288e325f112c604d845d08c645d47b9926500661ec447894f1110a181c4718ed109610a7e22e8463053e45d493280330c6a1c84478429f813617742298463006a11a446b88dd11c624ec25784ab0bf6) (ReplayFast.packedGroup 6 0x234c462871503fa081c0d88b172989067e213879503aa110c22e84610d961f9c49c8879127a07f45328d4c832b005c6a48a05044e29244d08345153d063e011845f08c2118c9668a9d0b6a1d1c27680e90d7e4cda0b6c15f028a20243ca83fb0886005c010862105d228a40b68a491a92073c54481fb069a177c46589a11266039c69993dd153d05b6696825903aa52f446188771db657a45448a05134103662df80d882bf051400b845f08c6063a06cc5c7028a03640af8ab3145e204c011845d08c21ae426a85d3017227ac0ea84230465057e06c814502be050c35c87990bb6207c1fd844308ba118426a85d3017226fc40a819510e24fd4499415f8d72051400b802308ba11842e989e7012e249c43984d501722c4c51440d9802e2a7c06c89bf069e28ba06cc017153a204400b80d902be28140b686c1151105b64088145002e117c231816d031f1d0c3a28d1e82db110c0118ea70ba6279a0afc017134103660ed87990bb6110c0a28017004617cc49280d90e86057a06cc0d90289057e49986c10d860c3454440d98bb607cc01185f312622494134845f08c6057c0cf89330e8215b40b6885f01b2036c0c7419f8d821b0c0c7c31d1a920bd20afc0230be624943a289330d821b0c0af8359039d057e22f846108c61d1c5224151937e203421593a126e652120a2c0171541038648094f2812f204cac840178b9a170c00b809701c2058c011845d08c605145628aaf10261d0c2c88d590a8e024438889af04d21dac2f741458b9e005c406809701c2058c0c5802308ba118c0a289e913e2276c2c88d590a8e0244388818f131a378c0a5826910ca17bc46e892908d2258c6d28d7e828b025c0118145085e16444c94145802e025c0b1859104be008c010862108ba118423185470e2251ec28587930d36087417482e7054a073c55b8a0d017b0f9c6454017812e058c011845d08c62afc2e789ed028a35644c98547085e02440118151132627b40108017134e035405e909b0716420a0a2c591012d03862c18d70812f025c2e180e10b9e27b20a1c45f08c61d0c3a28d8e81d317742ed8aa481c3025c07085c3157d038604b80e913a22af40af89a70286293c5028a8d01c21b2c0cf414382be269c40482591b46261c01184531a92073c546842d07d207ecafe88cf11a2232c466807310da21dc46488bd127a271c0a18145067e2aec45a819f045a037c42783bb260e52140fe86a3118d0cfe0e7842d08c2118c9ee82cd022250ac05c8a6b054a4f7c559415f8046057c0cf87e1116a2aec1138a8d0d96293c0e7842d053f0fa468b41fb87d206c20cfc3bb101209646d183f508be118c2ed879303ae08dcaed893714ba1d0c6c3415f81b603643ef40e98b1a03a207cc8270dd5025e0fd815f033e025c07c89be840f109c9ca40f98046322c1f485b9156d025e011880d04be17bc493893d124a2464229879303ae4c1c1038143028a26fc220842d19164f843de83e90616262414f809701f24b1218ec45f08c629641698a8a853f008c12f85ef1262176422f8463259a21340ba8a4314c1081e406802304be17bc4938873040d07ee011815f033e203412f85ef124e21cc2dc89c90f26075c0fd82079e8a26fa0fdc1fb085e26da0fdc023101a097c9f080b90046203412f85ef124e24f422e846103f2534c3de419f9362067c2e789f0833f057c0fd85cf04ca2034011829f1ecd057e33f846108c6057c0eb81d515720a94537415f804627641328ac5102617bc4948963124a081c0cf814126fa16044ec831d158a204c13285d9155e057c52a81cf07d257920afc44710b60364070815e833f008c13288130bde249c439892910da0c740d0819f2ada0f5c1f180730836298c6ac853d07560da451e842314dd0c7622f846302ea05cc5114207840e2b1440989d904ca1c4401185ef1252258c0fd88130046117c231876f1afe1d1451142f588be118c51f82d314950a7e22f84630e861d144f042738d960c72103c711004614ec4c98cf702a226fc135842b040e142c1c58305229d0876011899319ee46d2103c26b085645ac182850a83f70fa44df418f80460084310853b0a8a264c67b8151218a438c1c590f708560bd40e782e721a5057e4d78a05152503a610387a8804707ec2b78273004603a455d821d110a269a074c02304e6063c0af856f0ae20a7c54f80e915810a7e011856f08ba117c2518091137e0d641aa898e804709cc01189bf031e057c2b9829993a6189430986210c360d3c8c7402383f609cc55d81fb13a2063c0af85fb004602e431286130c42186c30482590b9a16e455f84391466202c3518a8484e707ec0c7815f04e619d414c89d10aea2af214cc5710ae6275a139c6750ade087414c89bf06a609ca14cc1fb031e057c4d38571135909ce0fd818f02be283c2b88a1483f715bc0fd82078b2e13d20fdc1fb0ade166438b41fb8e5e063c0af856f0aea170c4df8a9f06b215320cac9ed286229aa0c7c56f13364f443fd87eb0046134c37587a882bf26fc2b7815f031e06542dd82990d0106560ca8aaf03f6171c55441fb832a2abc0af85cd053106564f4818f0c42186c309862502be27141318023017215bc22e8463085a081c554829906821cdc545854702821684960418f82be136c54a415f82be09cc2b785f7043a2aac0f989a282bf)) (q (ReplayFast.packedGroup 6 0x16660079578810b003c042408b801e022a2cac00f298d161e00794b48abb003ca104553801e4c2a2a7c00f26a91536007949e82e3003c0b84521801e2e42285c00f275513fe007938689eb003c97044ef801e25c226ec00f2661136e00793148963003c94b417b801e05ea257c00f25310096007802488e7003c314443988724a2a231c00f089a23d498e948c88c33f247d88f791f4a0c143718d0c88bf003c04686f7022511760ba881b1401114e49d88652685111e1818305215110e6181830521690ffe22a958f006a4f4a1ddc3bb11590fd6317927c877723f4281427384e6135218ec25f06390de631788ee861b189c186435987e61cca1a2c81b25f90d0ea66883a83cb17843bf408183ca02021a0c0ab290d01de03b8e82867f003c18a819f274d0cde2ed86f886631114aed40c187be0302083c269020d0c7640691b682df09fc0b7431b901a56a2186c75506f10bd61ed917285b320544844299a7824142139c5c1097d08b6007828705060c5c5158a310c4e1854311861d0cae15c4116425b902641da126c81f087d08ce03b8f5a845b09348004227939a29ec13289bc844b03444ee421d844a087453f819f062a566a112c19f062a33b210ec33b033d081eac3819e83fb05d440683eb278652a20e7c2c32251067e0cf81cf05060a149c892e7135226641a78990839f07f40e78a0283fb073c0cf835914220a0c14292e6839f067c141828525ce073a0f9c47109a9073e0cf9391039e26a41a98a7e839f067c9c883550f5d067e5208a19068e27f20c7d35722d905de82c82f1226505b6176830320dd057e36b833082a32bdc578857115e5052631b835e800f1bd4003871c828b00e431995028287105420886952a85046eaf2955712ad035e01c814908d9008e00787a30f4e19a2010c25f04ba096c590401d98fa2f746328c8b1905005e59a8ad2801f26fc007801706aa27ea00bd1a9001f003c00e80170046008406b81450286297c4d5811b02be513c55589d3157605dc13281a310d622c4a5f829714a2073c1a38a34828b035c07a814526ea008c00b859b0692264a0a2c143028a005c0118d590b36165408d80d7004200745558abb13a61d240bb83532952073c4358a51116214820a2c017001e19d452f402180e6050c0108d5881af051400b400f802e0fcc0a1800f0043005c2c78a9e801f007401180210c42264c67b915b001e073c17392de801f035c0a189d308be118c1698aab02ea008c6ac8073003a005c4c9875104c6068c436800f119e29b420e881d12da2b0a007c023003a005c3af800f06d247a206bc0170cea005c011859b2356264a00ec151002e19d400b802301ae166c4c99067002e035c2cd816d004633dc00e8dc482db008c00b859b1a72264a06bc0d7131622144e94151937e005c0af867502a1057e00b80910b3635620a8c29901af035c6ac80170b1e26fc1f28a08828719d400b40d781ae062c00b89bf07ca513c5028a07141e050c0a2c6751425050e01186c109ee128436f899319ee47fa08dca57002d035e06b898f13f6046c1a681ce82370cdc4ff40d7802e0f940e786750781025e3a883d2802f046c00b80d7137e174c4f6825d028a050c01186250c26188430d8a0f07ce172c18d4017828a204c06b85d3002e008c4df815f012e24a44b1819f0ee5025e08d8145002e008c4f380971539046e2e380d681b344ec2ea40d781b2051400b846108c6057c5338aa3054a202454c85db0f26063c08d8a8902da035c54e411b802e2a8c231846101b2299c1528a990bb6035c230815108ba07cc92b81f302a2008c0a280171546118c23080d914ce0a9454c8a9d023624943c985db1012057c0c789330d8e1b144c2845303fa005c0a886250c261cfc230927283e7005c54e8023028a0544551846308c2036453382a51532046c2ed8809124a1e4c0af818f12661b1c36286250c261cfc22f84e303e649bc0a28017130a114c0fec7150e2621fc7a641f388ba117c927418f8882111c677415181b2051400b846108c601dc0af8a6715460a944048a990f26063c54e81f3151205442ea41f39a9205b42238a4882a3118c23082a51532008c22e84f91342034426a869b02a228a20c7c017154601dc06bc5c913ce005c231846101b2299c1528a9903ae1e4c0a2880902be008c2d289c31a5a096406b8a89031e292423981ce831f111c13940d784b234b422f84611a9213bc52480d7088e063a0cac4a10221046e40985ec81d3037437540d981b2172407440d981b203a608d801713cd03660a280d9002e008c2e080e9153a296c4df842107ba44b2074c14501b220243ca8443002e008c22f846305a603a40af8a9d15322a540ed816d1512065446889370d9629240e78421123e067e1f38a08832b24b448688c90bde17b42d3822509b215720b6c0231a9228141138a4913422a7c2f986c326d9036606c816c8237036408d816d802e2a8a08dc11b04ba26fa08dc16d032a161c00b8a8902be109c0a288090f2a0754221819f1492073c0f986bf0d821b1436381fd118a046c9f2885e83fb005c54f81cf130a109c0a288090f2a008c229893112ee17bc3dd92e51a9a2a74389860b1226250c4d0834d0d4d046e21381d510f223140fe820728560264018811b05e20b6444f814c83e7109c404879503aa110c3f394dd10f2) (q (ReplayFast.packedGroup 6 0x386470887690bca178430088ab049e25cc15f83d11bea0d741c387851bfa152c2278d7c8ca3163c28b46018a2e21ac127824112ae4de228bc86b049e17842f282410a2e1804a8781c30b3a195c3a4824f0ffa19441c383d112e519462f285e10b3a195ca9a8f628c8b178412082490bc62432300c6750c7e094c1208045021e102a291c015264d145e056886b0bc217942f18dfb1e9e180428b859d0ebe126c79c802f0c8a39bc85786ed0de6148c7a14645871a1cb499245178c0202b44358f4f1bf617842f1937902ba149424d85d51e863ce43d68633005e145c2364601815a21ac129824f0fde17842f2824104921ff43c681cb0cae1d32056c86b0fee094c12785e10bca090412486510c020e9405683a103861cbc7378f350e9a1d1c32b8b9f17662ed45ca873108424c82300c6450ca23994435824f04821ff41d2838f03861cbc1e88f2b1c223a2c7dd8749005624247bc8601076a2e2a484c86b074a1cbc3a48e8b1c220e847b18241049e070c1298249099e53f4726810f1f6207e448446458ca21914435824f0bc2179412082490bc615bc0e58657074a0e84398890d8baa011411046519cca21ac29d85450a8219446fd8deb1c0238344c68e108ca314ec2a0854511a239944358253049e090412486511e863ce43a68e6f0e8e2cfa328c53b0a8215144688e65121a3a1c7ba8fbb0ca20bdcaa382cb2a4119464248650921b14ec2a0854511a221ac486899300a60b0c4668e8b0e92047ca9d499390d6151429d854111a224342f285e70c02264c4c6883f1092398c41688e1274611b473f85f90a9653d2300c45b1d161d249a9811f18ae01540a686010bfa17e431788611f9220b4480882b098e120430984a71f49264e120824f0a8a14ec0e3890d0bca179c0ce898d1cc64e8c73f82fd0a96263c39b8bc2931f17941f38ba0931b047c460490d8a82151473d81272a722184431890110820bdc9d7955f121921ae1cc824f04820e044c6886b09360714266863f1002093c3f787fd0dd60fe49c183d490d718fc0228241073226341c0839b0c7e0a04129810d131e21ac1f8898a90d720043fb824f0fde1ff49b783f90a560f54387865d10d5264635886ea931f093c2f282410ffa179c0e283f908020f524c5c80104a6262a4c6c24104a64c7c08683f31002262e9cc832f0679262670093251c31261e75c8efe930b173c2ce47d388aa115c7b547858bca178c6fb8e4f1c1917c6aa886568afb3c7c6978ee68af73e1470c8ea92689143632087d288ff14ec3c241278a7615047bc412380c634ba03fc02d00a60af403f40db9bae1bcc2eb93bf123601542be850d08fe15ec03d87650246049c06d84f904d24cfc2f8497580a601ec0808ec092e33ae4798496f899e38c24b6cdf11c46094c12085e70a8613042498ec1021e3af475b81011651255e29e81ca8e5f14ec397491f85be105a48dcec50a964efa486c38f1e3d23c67a788f11d2924260808ac691fb3ce412787fd07a23c7c9db94170fb923c60cb8e1891df065c73948d191a200e40178dea91a339ec0158e00914f0be445348cf9d8a54dc72e48cd833a0b0ca6548c58bca179c44f48c183361cee01c873a916f2404aaf48b58582553a44fc65b092122562a588191dca53ca442c44f1ec521e6a0c8f7890ef0c141638a788e93094c127824104921d22439ce4f1f1d21c647a802490d74e0c37b86ea90bf20ec73d485b9e8212fa427cf8510770b1ca0c431f80720c7a40dc0391cb120662a5930090233a647678eb71d66388c7628ec908d6152ca9547d38d1a1f4c35e480b8202146a3f3c32f07811f8608283268fbf056401247d59ede3ccc78347af8de61bd43bfc77f1d891ea62f285e31e46393c7cf47998bca178c7968e4f1f7d1dfe75c8ea08edf11c47c2476b8b1e16441fc474b823a3cc23a4c74d1c22065c74547478332066c6fd47398bc21794aad8c808e6b3c8c79284d91e411cce27c8d5c8e5f093c120878126de12840e1472d8dda1bcc37a93691e4d1c863c686568e2f093c12087810f06071a38ac6f30dea1b667ba8eb91e3d1b563fd87ed0db21b54365878c8e272e4c5a68421169d1be6210912c8def1ac435b84728de3004c00c80b3012606ec64246df807a515a365c7350e4e11ca363d3c528fd1afe35f86750d8b1b0c5d8857117591b0e2b98f808d83173432b46bf9b2e2ebc33a8db48427084c95742db8dea18b43db867d0e3e254444c811705b51a8e08f850c8d1718dc01d86f08d030a1c1418a1d270a26d233fc5751a1119a60bd81c48cbf18e435e465798d22ee2325c6730cda11ca314c0b70d2e0b9a312c0f10049188e1f8944c8c43106412a8323278d187613682430442031c066817a8c370344ae0422383ae4ea411181b08c2b0c14ac945a78f26120c23f864b09b224e448d85a68c27047c28743dd902a0b641ee87452b45182e26482a4855324cc492930283ef225415441df805607da0adc65f03bd003e007815a8c13003c62045fb801e307a2f9c00f19e117b6007872c8bbf003ca3b45dd801e22da275c00f09d512f600784bc8953003c2544235801e08d20f4c00f03d1176e0078c908bb3003ca2245d3801e1d2a0b2c00f02c91746007940e8b97003cad845bf801e55a221dc00f087516ee00792268b4b003c39c45a1801e2f9a2cdc00f2941) (ReplayFast.packedGroup 6 0xe142a08dcd1cee105473d86511aa101fe07d8601015a1fdc2f082490bc6179c03f88d109c23b5472e8eb31cca1cf41cb83850332557422a891b119e2f4c75684151d422ec45e48bcd13aa315c029886110c620346aa8b9b07fa18bc41580df1082076c3dc84a712ea02944bb44e18fee178412484e1033215cc74a8e7b0e7a0e5c1c295191ba639dc20a84251aad13863fb85e10bca09243908e650e7a0e5c1c28bd30e5a10542708b9a80ff14bc2a08fc51daa3a5408f854b005a066403f40e180b60df405680e10aea15ec309852f0a823f1476a8e95023e152c016807f829a4d14431884100fd184e02d837d01f603842ba857b0bc218042b889cb0bc62f1c2f38baf139e1d0c05687f7049223443098ed51cba399439e8397070a557448d88cf179e3ab420a8ea100a62184431880917320ff441580df1082076c3b684a712ea02944b446138fee17842f282490e42399439e8397070a2f3c3968415173213864558425057a5464270457b815a14941ce85431f8a3b542a5857a81c3180405687f70bc2179412480e1177e06643a3839507060e742a181671ed2105476a8f851842184c6a747478fee17842f282491cba3a5439e8397070a15046e48e77082a39ec6a78651884a5462070c57708e21804056865111a21d1c76a8e65070a3b144678ea101c221823a3c7f70bca09243908e650e7a0e5c1c28bc5082a2e5c396842117411cb67a98f5f1cee18dca7147219f0a3a542a3863718ae3ae43a546518fee1794124839507060e740b38f69082a3b547c28b51172e184e21195188c03093c1208bf089c33dd42a593ae86fb1c4402d80fb0fee1fbc2f085e309c20e541be815d02c617543eb84cd0d721aec2f8c4a30cb619da1bec05b09c20e0c1ca814106fa03ec05685e10bca195c2a181670be214047508eb31d5a04a401794ef264a18cc46b88dd0eca045c480893b06ce557ca7982a3023615c45a945f18bca178407d82c711551386270871101f6093c2f085e5048207142f845178c023a82270c5e50bc203ec12782410a4a071432b852f015a138428b86019cba3acc0cc88328a2f03ec27085250bca17841278241038a195c29785170332217a28bc85f0c6a047416392c689c317942f0824f048214940e286570a5e3ae428380ad1d4220ec36c44018c2219da1bec0fb015a093c2f085e50482178c2fe86ed0f5e1bd437984e1038a145c32b8199031a0df4294852f0232315c38a437d9e4e3bcc1df83f881f702b43fb824907e6100407d85fd0dda1ebc37a86f30cda138428b8199031a18047938ef3050e0dfc43a95670c96006c48f837c8c0317942f18eb90a52525476e45178bca178c73444e18a4a0e0c7934401815a1384200839d1daa145c42744e187ee02b40cc87830cea3b5442784e11f69145e26084cf099a3ed47d58e570c563f52200c7831d2903ee3af867501f61002280cec50a4a397207dc3f7015a03ec76084cf12da39740cc84e188e23b0a07dc75f01f5100605694551d6603ee01686350e3a256c44782c7051d01ee7af8eb91e35016e120824f00b605040e18dfb015a3a9403d87470492094c12782410e9a126c41d8f3880f700b4129824f0482092407d8f3900f62114432849b0e9a0ee4a9b8f4287731fbc2f085e50ffa3994297872080f700b403f954500aa01ec79f810112dd03ee31b94e31e86399475c8f4f10663c6202dc0ad1d4a37ec0168253049e17842f28241049239bc02d874d0a7a03ec2ce818b09363ce424a8f3b07720b1ca9243b99082221c16383b8831b00b469040fb9cde14947a1802d0ebe1e0424d8f4f123a3ce202dc0ad1d4a093c3f785e10bca09043fe856f039603ec32b878d1e223cd40c68f392a32016c1878e3109a63d2a0c6c4c1099a133c79e8f4b1c6218ac79f40fb8ade02b47528dfb0bca179c2a18f3928320af42008ee0815b03ec43580ad0a2e19447a78253049e090412485251d7214ac2978e6f1e321d3479c8747106503ee3fe886b0fde02b43288f4301f61e342f285e10c020924129824f04821d3445585171bf6063479d84710492094c12782410e9a3d0c7a78f390a8e00bcac1838d11ae22dc78c418d88ea0b04aa240fb815a21ac3288f4f0de6145c29c853d1e7239bc4688633264a560c08f88d711ba315c480893b0d461c7c40480fb08ea046a07dc0ad10d619447a785170de614e479c86331bf614f4468958311ba24ec38f8e6f023e2384434814f11ae240430993251012075c351874318ae06340c988d911f23cec2b78dd90bae1dcc79f8967125a08dc2f780fb09c21402328c7490ca218044358801049e1fbc3fe863f0e5a4f2c375897327060f4a396c0ad0a2e1d2429c852b0a7a221430088f10e5a094c120810f11de04045648ad507ce2b3a477ce1d1c76395c73588ee91e33a147da8fad1d3e3dc2442c5170e9214f429c88d10a561cb4056886b032e23c473d8e87092a18cc3798e7f00aa4c941f59531020a3a123a4c86b121a2214a878748910b24343fe886b0fde02b43c6872d0c02093c3fe897305960f445ae83871109243643580ad0c021cb43fe87ef0f1a17842f282cb11551cb60568e190a2e094c2f082410bce1cb429c852b0a7a23447008e0d1bd618cc08f86f318ae262408a8e0907d60fa45758c6b121313e4631472d8ffa21ac3f780ad0f1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e341278241039601d416485e10bca067432b94190ede002e02d80750592506431a94cf031a002c02a92c7275e124c2a18e7e80ff016c03a82c900fe036443c80ad0a8a03ec02d83d7049e17842f285e30fa21e042ea913b0b3903ee03a805b059201fc05680d91e2215142f085e301f6132410d85d50f5a00b42f085e5092a1e042ce818b28323d4c7bf8f6f1ed63dc433d830f09b20154421952481f701d402d82c900fe02b406c8f110722135479994191e0e3d4c7bf8e3b03b23c7a06cc4cd0982133c24d80da815b01fc03a80ad099e133426080d901b73f247d28e4d0c563ec206cc05b07ae1cba056c05b00ea0b24a0c807f00b60f5c3978f7880ff399402d8075059200b403f80d90a82506405640d980fe15bc03a805b07ae093c12081cb1cca0b2401685e10bca506405684cf0926133462a80d905ee0bf471b83111f2d036602d8075059200b4422884110ca221c6838e912a723efa056cf75015a39ec42288652a7101fe02d819d0a8a01fa056c2f705fa4eba03fc05b07ae093c120856f0396178c2f087fd0bca195c40e85d50436094c33a810f002d01d602d83d7015a1fdc12785e10bca090412487fd1be201d40e58ec9033a01fc72e80d90a8a3c4432b8ead103a0e4420a8bba81b302b403f8e5d00ea37c4764805b07ae093c12081cb0fde17842f287fd0f1a3b5432b87af0ed2150ca2a8eb280ff01d40568df11d92050403f80d91cca3ae428b8ed481b302b46f8805b00ea3b240ce807f1d6600ac0a08ec5119e047ca7188cd10c217f448d956080ff02b46f8802b00ea3b2402d819d07ae093c12081cb0bca0ee4762953910c2218c41689011082244417b80db12363b542a08bb280eb01d43af80ad1be21e0424d8ed51d661ebca2a4075815a37c402d83d7049e17842f184951d6e115c02a80751cba140429e8f650936062c7598ec100fe3b541c88ea104fe04a407d862f1d9e1f4406c40fb805e030c71184d31d9e0fd423680f511ae20ac04a8f8680ff00bc2f085e30c66560c06188dd1c4624ec10d94ab282901d60568df100b60f5c12785e10bca09040a0819703861cbc2ce8ed50a7214ac7598e9f1d89016e056807500fe016c24d8eb280b701fc02d878b01f602b403a8e231be201fc02d85e1048209242f193b5092a3adc02a819306fa18bc3198ecf1daa0e5c22cc7d12aa5064e05680751be201fc02d80fb1c46125475b8055276a397422a80291bae094c12085e70a7614ac76a8ec50c661ebcac1811f29c642bc46b88e111ba157c0c9890110d224ec74e86a30a1e4b4ca0a8f3303ae1e4c4048ebd1d82043c04d855502022674415437da6de062c06184a71d09030e080927c80eb0df441d807f00b601d43c5849b276a39ea03ac37d01f601fc02d8075099a38ec061853b0a563e147ba8635023e131c7b78459092a3dac02a83031435030e07d807f00b60df403a84cd1c76179c2638f6f04a609047b8810f020212545948f6a80eb01d424d8e3a80eb01d424d8f7e80eb00b42f085e525b20c44446886710aa01d40f785cf018600340a3818b0f16167203ac49b25b2223442a88670c620c4401685e10bc614bc3d685d50a563dd422d811f0af63dbc50d88c700ea05322bdcf331e0e25747b8452fa5b222244a18631114e4fb4783867b1e663dba1bec0fb1bce0df470084e18982381c2668e150c5638221bec0fb1b3e379a07dc0fb1c1201fc07d805b015a0df21cec8331d410df676084cf1ee218dc3c593b5073a0df47428883094f538c7d68e651d723ed44198f24873b125402a8f8a86fb18dc163832681f703ec2648e07015a3af426784c910763dba07dc07f099e02b424a80fb1c023acc7b58055020a345418284d31efd03ee03f8495015a03ec6f88e030c6e076e01d84d908da506447088d9111e23e41f687630692140a07dc0ad00b601fca9981050f1612542b785e10bca179c41d8eb700aa13645958b2d165e134c3a188130ee63b3c4b383f5125a09942f740df84ca1d0c7bb407f80fe037c7bc8fb1015a3b2407d8e4d03b613047d241db8c5613347e440fb81be133c7bc40df9c2202b47648465094611d49a982bd283101fe02d807f01f6386406f8783049e17842f2824118be195a07dc0df015a37c412785e10bca090407d8deb038a00dc32b8c690cea21640ed86f50de61e120edc0ad1be218d4a78871d12b6223c1a5828e81f702b46f886350e22037c2928e0d0de603ec38e895b111e053c0568df1099e13346f392d91c29053e0568df11c0200ec4c440fb8a4a38343798711015a37c43fb87ef0bc217942f18c69072a05742ea87ad0fae1a2c2668e0081bf02b46f880df0c6a11c4700803b296e546446b88dd022e24ec07085251c1a1bcca0a8395070637f46fb84252a2503860568df10e2211c4700803b296e237449d88d7022e23846ea8deb0a8e141c3c286f51066262419b8eea81bf38642a285411bd6380446880ad1be238647328e0d023e52dca8c88d711c2045c434814f1cca38341cb83851bfa37dc052c4230df60d9a03fc05b01f60df403f80ad0fee093c3f785e10bca09042f18657038a05741ca839d0e72175476a82bd0fae1ae435d93831df901fe02d837d015a038403f8395073a150c7b48ed51f0a0c04a8c407f81f6180405687f70bca092403f8bc30332397474a873d072e) (ReplayFast.packedGroup 6 0x2c048856f0bc2179403f8739250e17941a48ccc80ff0144005818b049e09040b18e85038e188c25393b70c6e02b41cd8ec080cb15bc032807f0ade002c3f785e10bca1ff40708bb31b56099406c85e50bc236ac38887311b6250bc40687931ad6249c49e87bb08563332070c00b0fde1ff439b80d98f1a0fcc9db80ad80a23ed4778863326024bbc233406580a215bc00587ef0bca1ff42f1807f177a01947ac8da911ae1cdc416878d26020fcc9db8ef080ff093c2f082410ffa178c2c9869f07ee17540ae81c680cb17942f185e11b7a099433a8db31b7d016e2f085e50bce03646cb405180b6002c02884a11ef101460058065011201444628f6a80a303ec032818b01c201442b78f850e2a1fbc3fe80ad0afe245c488886912a61c6c3f2818b00fe15bc12785e10bca09042f18dc71b9e058c2a58e7b038e0f5c0a582231b0502b60c5807f00a215bc7c2800b0ed23ce40da85471cf63dc428384d90db23dbc08e8f33098e13247838f7f1c760bfc35282db015a3aca07dc00b00ca024407085e10bce2cb463b83531ac5019607085e10bca179c0328d97175e15d444040659ee2002c07d8f6b00ca231207dc0e109b23dbc79984c709923c1c7bf8e3b0bca17840288f850e2a09f4316867d01f60bfc3af81d081f7115c38e895112b221fc48a84770af103860288f850e2a002c070875f09323dac7b880fb09ee13647b78f33098e13247838f7f1c760bfc316867d0aad03ee005856f0fde01443fe84991ed61e343af8f850e2a094c12083f3276e3b9c7e888e912761c7431a862d1d663dfc9e581131315038603f856f0016093c12085e30bce12643e98f6b1ee217ac070809101f6043c2b8854b1b42058c0e385cf0b9a0f5c60c8da70446359a087c07f0ade01447c285e50bc6179c6cd8d950ed2173c2e68163182e36742a385070446357a07dc0511f0a1c546ed85e50bae178c27b84f909b23dbc79984c709923c1c7bf8e3b04fa0bfc316867d0d4e25044a38945113220b443f88551276224c327847b08ee000c38f81d50b4e2cea070cf7110021fbc2f085e501b213dc26c8b8128b63dba06cc5e50bce1b12056c3931ea501fe7b8800b09323dac3e980511f0a1c542f085e500fe13647b78f33098e3c1c7bf827d0cfa18b406c80ad0cae31a41f9871d276e254477380db8ca621fa06cc0510ade3e1400587ef0ffa3ce43c687691b2502b60288f851ed601fc26c8f6f098e3dfc31684c91c763ccc78380990cfa09f400585e10bca06d473d8091006202b474d8daa815b3dac3e980511f0a1c542a5847708f220dc36c407f8ade002c3f785e10bca1ff42f38d8d1b2215cc2b88bab0fca364a028c00b049e179412085e71cca016c7ba80511c7613247b7807f015a12647b580d90ade152c0e385451ee213646c640d980b60362056c05b001611fc7bc807f036a39ec1cd8eb3031639947ba811f2a92218448084991ed6557c1c28f1e80ff016c0288e3b09923dbc7328f75001617842f285e700fe11fc7bc80db093202b47b58f710a9613643618d9681b71e0c03fc05b00fe036603a8f7880ff016c79c85e10bca01fc32b85451cf6066c056c05b00a238ec2648f6f1cca3dd400585e50bce12647b594631ee101fe02d80511c76002c2f085e50bc61cdc39884d30baa3dfc10f8f5329d231541878eb280a302b439b8051015a049c2a28e6500b63dd400584991ed6152c03f83971cf602e42f085e5048209241108f5303f22d446118577184101fe05681271cca016c7ba800b09323dac2a585e50bc201442a28e7b1e72066c5e1898f11550146732805b1eea02b42a28e7b023e00c429d807f08b6093c120818b038e05341cd88611d66240413c882b00a2049c732805b1eea002c24c8f6b2abe01742be40ad8172399402d8f750016093c2f085e50ffa01d47bc80ad1cf612647b580d90cae0e440da88fd07a222b49db88eb10323b9a06cc05b1ef239947ba800b09323dac2a587831e72036433a84fb1ee103663c1824f0bca1ff46b58bb307220f6c1e88d2a815b016c03a8f791cca3dd400585e5028212647b5854b015a1e0c38b8f3903362eca056c05b00ea3de42f281410172093c2f082410492178c32b80ad09ce11647bf40ad80b601d47bc8e651eea047c0a0824f0bc21794120865725ba071c352839b1d6501fe04d80990fa901d6250800a80b7127c005c00b00b6380406d84cf1bcd016e00580d91c22016c1eb824f0482072c3f785e10bca1ff423280751c321e343b4865700fe1494070407580ea00ec005805b015a0aec6fa80d91c22399470694b711ae238448088692abe54e46fb83911bd502b60058075015a379c06d94191c01036e00584e100e902b600580ad099e380206cc07500b60b14005849b1c0202b6a0c807480ff002c70c8e0d0de6053a005c0ad00fe016c03a82c92832036429e85391cf63e140cb800a81b3016c03a82c9283203647b8807500b60b24a0c80d900fe3e1431a80fb0202036c2698e3a81f70c9c1af8055275d036e02d80750592506406c802d00fe3e1431a828f1112250c4468855108e02b47bf80db09923dbc33d8495036e3dac7a980552a4a548410f8327031639ec00f80f51f0d036e7bf8e3b0af6135206cc49b015b016c03a82c9015a50647bc84cf099a130406d40ad8ffa016c1eb87ef00fe)) (q (ReplayFast.packedGroup 6 0x194005814d1cae4b64a748ed480ff0194005849900fe3eac7cd80e1021d01fe03a805100f6002c24c803908d2235c470882d120221a403f8fa51f1254e440c955f1e7a3bb40918f2280ff014401c807b023e11a44708869111e235c08b881b0016126403f953901c23cec1cd8eb707da0e5c1c28f57014a3c82070c05100f600e423488d71202238c416805b0a9613640a286a280ff014403d803908d2235c08b882d00ea18ec005849900b611941298f932a223bd414193b70cba03641d987dd1e561c0c1c7860908c23b2203dc06500161264028803900b601ec317933b11ae20b447180fb00fe39947c78f9f09b2544433d8145095a3bcc093800d276e128479383bf01c222bc7a1407f81f6014401c807b2676235c0328fab1f8a01fc4b840fb80a200e402d807b2676238442b8065094a132407d8f171096395a07dc4c91e66014401c805b00f64cec47088571cca3c344258e4880f7019407d814d00f639942638fbe81f7019402880fb1f8a3ae4798807f11ae2352087c4a11f9d01fe08e805b00ca002c24c8f9b09b220b408b88e32a22051477e807f06c903ee005849900b639947c784d9021e235c41688e3028a03ec0938f26828b181c3028190824f047400584991f1e016c41681172a220d94779807f87664eda03dc14d1cca3e7a032c07b00a218cc01c846d11ba24ec47088690e22002c250806480f701ec0288633007211b446c88f911c2223c46b88e3105a002c24c807f00b603ec09387991e42131c31c87a903261cd4a88818d1dba0a14346865d08e61bb4857875f2706052c3708ea10a060d241f6412780a218cc01c846d11ba24ec470886911ae045c03f800b00e617842f285e30dea20cc08e81452aca24bc1b390af0e3e1114151825910120cdc83b8eeb063a36f207dc8e3105a002c24c805b0bca178c143835d1c9e1e647c784c70c721ea40c99511031a3bcc34693b70cba0db4239407b80a218cc01c846d11ae238c00584990bca178c093814f00f609f433e80fb03261324729419380b617942f187a91dee1cd426c887281f70144319803908da237449d88d7022e238403f84550dea20cc08e9565215e1c7c43f844510120a7419b8eeb130101ee09380510c6600e423688dd1276238443488d7022e01ec37a8833023a24bc1b3871f04b251aa03dc14f00a218cc01c846d11ba24ec46b88e3105a002c24c805b031a3ccc3d4867b00f61c7c30284a101f613640c8c4ad0012120203dc14f00a218cc01c846d0f6e01ec34d88e1111e01440c8830507d90646028846503623ccc26a931f0efd053e0288633007211b446e893b11c221a446b890100fe002c039811f0de64b4ca0a94e308a61a8c85782590f6641da093c0510c6600e423688e1111e348c0a78127032607643d9819103ad07660288633007211b446e893b00161c7ca7487ae83af02e434d805108ca1edc03d81b1036f3ccc26a41b19d3a0e1c77f419384f60144319803908da237449d88e110d2235c08b807f0bae1bd4419811d2aca24bc1db83670e3e0964222829b03e250ac1ff8a471185049e0a7800b0942049a0c8c0510c6600e423688e110d2235c48088dd00fe002c039811f0de64b4ca7186a3215e114c0fa9076824f0144319803908da237449d88e110d2235c08b87110016126402d806501f60de409393b7076656ac3d48f33031b261c786414f80a218cc01c846d11b6250c470885700fe026497582ff06ae02fa0a6cfd5098e3eaa03fc07f021f235402840e19f9e39947dd407f821e002c03f94e911c221a40708051007205040058ed51cca233c0c5814d09423b220a6c5e10bca22aa03fc10f11c221a446b882d01c2014401c807f1daa39943c087831d8a3b24a9c8ea480ff002c24c81410c7e01d433a807f07421cc439b864480ff016c2f087f70fde09243fe8f9b0f1a0e4c1c083f318e63da420a807f0b9e2f845ef8efd09ee3f42087c00b29d2043a0a5d4e90015049e7768f331db1043e00584a100a203843d790af0ebe18cc38888dd1276238443485e10bca01947648ec511563ae40c5839c81f7377c02886330e22237449d88e110d2235c08b80391f2601947c78eb91e421bd441983371dd642ba02dc05b00ea3ec2070d41900a101960288039028211942f085e30a0e4b4ca0a854729f1016e032805b0a963eb4032805b00a239942928eb91f6a3c9474286f5106615d48574065801612647c5405b80b60194005880104a63e740708f33065a0362070c05100b601947ce8ef1098e13249808fb31c8620b446b846a81b3018c9f9407fa76e002a02dc5e50bce016c33a8d9918ea0d546af405b8bca179c005805b01222cac63a83531abd01962f085e50bae178c27284e300ca01fc32b86c10b9e0364087880d024e0384ac68925126222f40a58bc3177a1e4c07d824f0bca1ff41e8835d06d253145cb414b84be093c2f285d70ffa178c2bb8dc103ae213469b83d106ba0da4a628d50824f308c2bb8b50821f37342bb8bc481c30f5c2f2958d1262234c0d880e1174103eea2e8b8c81c317942bb8d7c81b3093c2f085e50bae1ff42f18dc7177e36f46e48c210f2620240eb8259066234d406c83d107ae35e422081fb085a158446587611265036612c85e50bc617846de81d70bae0d741b48d4f0886520ca628191117d02b6216897a80ff) (ReplayFast.packedGroup 6 0xb3c62c854d082d11e66268675189e042c04884a10bee2d6418c916a88df0fa45ac93f9271a0554021859487c7313433a8c4f0216024425085f716b2473c18cc577189507de1768193060a47440b6845b09a250648e34193989a19d419e82ef0602064c22c8c4f03ee0c041778193067a11642278ff311420b2c04584632b66108c9ad8c5883ef313433593f70122447c5ac82bf07c6126406c84a1226e447c89e857503ed064e22c844f040e0c64a4b94290d1a02bc172833d189a064c237879f0d6a174c07d4193867a313418c868d05ca525c05980af08b20c84227820708de207c0c9814f0cb2142a237cc51085e34c45fc833308c50c66184845906020c6423c9501067a11bc33a8c4c88f30afc165912b01b23ffa237c459089e022c626822f2b65116622c830105de0c24183913122ba526482b408b811611bc103844b04de11e406680c709620f3423d8115010e092223dc36b0b2911e6137820717f60444ac48113079a021c046822101c611de098802488df09bc32e903a811709bc103897302ba18749b281c7011612742df80b90212028403d4195832a2d8a231cbdb066a2f5a18dcc4f16b225cc1f495c718860da418d8c5888c318fc4ef445b88b20b1415f82cb224603647fb4459a2aa0bb41828303237e4834a4c90888887081c22180d488a711241b780a7004911168ff9276888705ec974444181ba048a1ffc23f04a2044a1f6c7eb0ff61baa1dcc6310c6a44721dbc4af0acd0ed60648024874b12ec012406589d60192148c74505210e861a3833319f90e7636689908723456c15c91a6871f456415c91a4871b0afc162912686fb1a4c25f40238892008c0524365a39e49048b591ad013a491a1afc1e703c6009219bc2c70c290cc60cb82cb263506060c0813e85230a5c1f08290864f08f4a084311889605f403d425982aa058419f423784e2039c03d41f187e244ea0ead3630d1a13520e9c06b00ce01ea04fc11d0dea18cc2378e7311ae238446e811711c621a449d95ab06ce3bdc49794eb0e3e05cc0ea942b04b2202446181d3046e027c25540598c6600d437a8457023a11bc41982fd11ae237412c932503e2045c49d95ab06ce1c7c0b9879510121ef4948893d0abe016443e430f805e202a17fc03908da235c08b93b707660efc3ee91ee85d7010417542fd925e4d04ac142f98cba4edc374854d08e61d5405240f381e64cd217bc57710261b9495e8cae85a302cc03d42a38c7213bcadc429d853a0a8c0ce819921750a8e7fa819b1fcd0a769c78ffc800f001c310429b800e515a147c0070dbd056e003815a84fb001c378427b800e118a13cc007192909560038cb884a7001c67c424f800e1f0a007c007001d092600385fa8483001c3bc41af800e06ba10dc0070fc507ee00384e883eb001caf741db800e575a053c007014d0766003870483af001c37e41b7800e35a20d3c007034d06c6003957c8327001c70d4191800e1c1a0c6c0070aa504de0038136829f001ca1e414d800e4b420a5c0070f3905160039366825b001c95a4127800e4492091c00709b9043e00392c281f7001c96a40e1800e4c2205fc00702590296003880480f7001c12a407596be31f42b98c7a80cb174c3c6405b89e25142028c4d900aa385c281403b8dc621da002c00d000a02fa005c00705061f043e486b326ce11ca003c00b00a2119402d8065000e02e401a849900f600ec34d814b1cba3adc292807506f24cec75e881111ae3ccc06c889905a23a7201dc07b00760294a878ece814b01d403d800b00ca001c24c805100b600d4263814b1d6e3b242808ebd08d2152c04d84d911ae20b4471847d00ff180c256403b807601ee0038d9f00a100ee032800b29d23972003c00700161264264807b00fe1494028803b007a2004a0c94b711ae045c0528f8f05723ba41418063276e03641d987dd01c23c82052c07b00a200eca5b88d7022e20b4264807f0a4a002c0528f9f01f63bb440c84a11f4903ee29284c91f3e002c01e88010506018c9db80d907661f7479180e1826221c2052c07b00a200eca5b88d7105a546402d9511014a134c1828ef8814b016c028807b007652dc26c88d911f2132403f800b1002094c06c832d0016086c01e805b00a24abc07a87630a0501fe028863700ca016c0058e810932076c73f407b80ca014403d862f0c6601fc72e93cb1d2101fe03f93cb2a1501fe2698ece80f7002c24c84c9007a019402d8051100201ec9db80d907664c7c75b8ebd1cba140423384d911ae045c47187dd1dee3a8474e81310156176a03dc00b093201fc03d814b1d6d01fe0a58e9880f7132400594e900b6014475e846725de5442003c06500a2002c12787fd1c3a1494724807b1c460e6424c8e31074a0e3471e8e5707a238b431993b71c4e0ed448280070a961d7ca8f8e4c80f7016c028800b0c6e01ec72884c71c8212640ed8e3c80f70144232869b2a320be40db8e2a80cb014403f8f33098e132403295191e265564728406580ca01d4028807b007201fc23488d7113213242638f330a0e002c24c84651d3a20447678e232b0a0c5406c406580ca01d4028807b007201fc23488d71202047c40d84c9001612641c780a503f238b4726955f1c79029603283a1073601d403d811f00a23d8c4608f3480cb014401c807f08d2238444784c9094a))) (q (q (ReplayFast.packedGroup 6 0x53b21fac44d064a19741f1c12327050eeead9842908562f8a0c6c075031a0c1cadb83bb099a416a1ddc075031a0c1cadb863902ee1a34028844d040e0eec7ec802f12fa1b4c374866b08e61bb40eb81d9032241a483190550c6604a4ac188d711ba045c49d87a1084a1c7a1ddc0752b6e18e40bb868d00a21134103897d0da61ba433582ff05f211cc9b5832300c60ba40c88755002609f4a05809282db11340b641ad95f210ac575416d8c8217cc0b686bc831b01d482c9167020606b489195b700a20c540c68ff700a60b041538f5d22c220fc24984c3105a458c1678fd085ff18e410386d3256e1ba41dd95ec835b01d40c68ff705fe01d48b39059005203fcadb916300aa06b403e883f109220b447188e10602180c2fc958f22c2130c8b282cf2a7d0c068b18481098e0b3a0d6c07522c6015422b9059005203fcadb81770d1a18e4103865d08e60144192844d06960b2c8aa81ad032207648a29169098e09fc0949165059e026c28188fb10610bfe03a95b702ee0144192832305fe131c44b42ff80ea56dc0bb868d0c72081c32e847300a20c94226897d03c3125437481d905f506b631c87890dd24e0a0c6c49900ea41648b3810300a2526cadb84c7059e2bb41a38b1a80eb0144103830105da0c141818075213a47440f080e7031a46bc19782b91dde06b42a7427b8b7610520d6c0e7015656040d6922d093e228441041ada35e03d418a863704f6578c818418d80a20784182830105da01d48e88303213a06b40c694b9206218dc19280e705fe132444b42ff81ea0bfc755923685ff02ac24a924700de03d410380cf263600940cc90f902660bea0c6c637064a039c055844d007a018c08585db031a04dc87c924528320b1417f920c83c30c1418082ed00ea4744181909d00a2078492181ad235e0ae418a863704f640c4029954e84f7126445c923683c3081c0558323064a022ca5c9419035b133c916408b807a018ca46809304da09ea035c0ab029a083c035818c80eb0144103808b0d1a01d436981ad06ea18e437481e1256e0eee122814f0cd611ca0f0c6e90c7202ac1ba86d30d1a1134103865d05f2153423980fb029e1d5445081e101aa004415a43a184da4a72171c32301560dd42268207007a018c01281e3082a04d413c810b01aa094c04941ad80a201d4369808b0d1a0c0c1808207035a4e74af692b728ea41ac16e8245057218e4374814f08e6196432d93050cc6105c576834d18c506b6028807501160c0418186d3089a06b4a0c84cd212106b618183010dd218e434682070cba11cc0ec9099032241ec09481d7213e425c3708349058e3f749db82f909320ecc9ac8417077655920cac207035901d6028897d01ce0c0c180820705c621741978eef0642153ca2787232af64fe4088819517f641ac2e684a10932020c15c807485c7022c3468051089a081c19286390cba1af4091867683ef02ac1ba832501ce1134103803d0216117c0f18279096204d4ae593610c1906f619087832af506b642e832f0d760c842a787232af5048e2e9812282db1f240eb408b8602134c0b64071aa9a19842f6957a80a3014404581f7067a313408888a107420f8c17783091ffe44fc8c6862901560b8c8c48433028606b426c9181037a44ac160807087c70cf4626867506420e843758827189607dc4508111189e03d4028808b1fee45b48b382f3226618a405582e30866050c0d682cf092612540de916122d6448c2bb805307e90e8619e81f725f501c67ff912b00a603d4103918d1a1e22840a183a122f2011c249849b230201c48cb9511004a23b4098884903be431a1d0c3852a6218cc8cd431b805e1952153c053005e01f441f88491122238415385f912c907de02883a1067a02441848499094207dc6268b59021219d4a6a8c4f189615dc8cb831b23150e86028833d08f207da1a8c2ef061244fa18dd49900a2313499a84cb035a0b3c177913709b244e2167d16509b2458a0bbc17705de0c1c82941f789320144626958b035a07dc177830720a6418482e8629056f136482f41f780a2459c82c916305e21364899862922c906b61d082ce829306ec0d580a680a306b40fb830506020cf462680f50cea0c8462780510c52526491e84332062490ca5c86eb059e209c26c8c4b246e124c24a922d248e18dc2bb931a80a31b8407a830505da0c048e88513201e00b41638051233a014c03e883f105a05248e384932392132ca8891ca80a303d49e291c9099601448e541f7860a0bb418080d9067a0f8ca4c8351057246ba0d6c1ad02220cf20d6c301060605b4182909d035a41ac15c8351067906f61df82b6835b197410394970d1a18e400c80b305ca11cc94287a30829064e0d681bd00f5022e18d81f70c52064c0459165067a116c22c8c4d0866459c0888d0f059e5264a8084d90dd6458c33a87eb092a4f14627935f07a62d6a18dc1f70c52064c0459165067a116c62684990866458c8b384d9059d022e0c9845b03ee0cf41a883050c52116462684330222343c16794992a02550c91e86eb2486185c26c86750fd6207c413923701163144625849508c64d7c18d435186060c143148c4d093210cc167841729320d4220bd0952126136484b42cf988a318a0fbc1f7032644cc19e8c4d05e2416422d8459040e19d43358c4f08f2343c450846f1886) (ReplayFast.packedGroup 6 0x35606a8309060e423a091c1230d79063e0ce81972235063614a8df303220f2c0bbc25508e5055e230800081ab4224185920c80eb00bc17e4071856a1764258807a80a3006c2ed40478c5e1bfc4b2400182ee014410380710da623d4000939d02ae011c26880d50dd63d1c2e4849309361fac688815100e9055e00082a304f50006028817700e20004268818f0646011c36988f5040e1bac7a3849309361fac41384711a2201d40a893f90cad01d603a9197061245aa0a8c151069a0d246358c6f0ae2319a0a8cb2502a20d1c3f8400180e2055c028818f0646197433881770da623d4370818d00ea1134ad08001035a3fdc8b6916122ce0414017933b11b223e428184d7041e0b3c9d1929303120854105807a835b00040288157031e0c8c03a8309231a06347ff810500e2014436986eb103e05dc22680d1035a0b2c8ae82150416076a000c07100a21b4c0ab86eb103e1facad0818f0cba19c40bb88f50dc2063403a820328ce03541718011004e0ad41d981f71fee45b48b09167020a18bc99d833111b2455447c95bd10ea140c8a284d7041e0b3c24a93a30ad245ac0008199068e4a9c58e853122dd083e34b84bf056e16c410741f787760d1c1a481f6840701c402886d302ae1bac413881f0fd656840c7865d0ce205dc47a86e1031a01d410380f5019e343c45082031fee45b48b09167005e4cec46c88f90a06135c10782cf00de12549d180250ad20a9e28a851d0ba9083e34b9359056e4acc20a420380a2055c0c7832327f206344508d0f02ee033c03886d30dd6209c40f87eb2b4219d447a8075040e0c241dd8fff231a0d1c165915d05aa0fe4a4783bf004a10549ac8c0b231213648c084952746465c2b485150ab5063e03a8351031d06f685b914105fa44ba0cac2ff085610a460e415782ee01c402886d311ea063422682070cba1ba437b819103ae06541d7804328ce083c10181d302ae00920cac6d327ba22840a7837480e301440bb8071032a131403a8315054e448c8b29167037a124c8b142a789a20c54184912b23124a940de849323010656038819504f7063403a8051062a09ec1848ff722c2448c02982c10dde340213dd1791ffe44ac16082a7020a46320cac17700a201c44be80e7032901c60bb84cf00a225f407393f9031a03d403a80710cba0bbc171827b1fee459c8b69161005e4cec17986e30c5e2364899833111f245542819311060245ac00081991ac10c0624a878b059e0fe466f935884f7014407393f9031a03d403a83091ffe45e413d9197000206641a3834b174909ee028807502ee0c2407a818d1ffe0b548c6849523020c6c1a5830109b209ea18dc05506350bbe038805112fa039c9fc818d265e22840bb80c901a2033c07a8075040e0bbc7fb916722da4584017933b05e61b8c46b88d92266240447c850309ae0f8c251806f274600942a48133026245a4a79914487c7135c24a82cf17060ada177c3091ffe45e401782d505de128c03793a3004a152409981312326454447294f285df0c2424a918105de0d1c1a582cb2b7630448ae84230706387c6a042ef80aa00bca98807d0bf218cc41f919b105a1e0429f84830a921672038c97d00a2039c0bb8b7d00e20bbc19642ff9aea10bc60642ef889a081c31c865d07c63c0a171c075218e0c2485e406b815601aca3342d5899213c2000c19911aa4ca400041f795ba10bc5934071840e3bbc190868700e106360bb807500a20c5416a82ef061206340fb8279231a44ac24c9181037a09ee264918884f31ac417f41f78da623d401e85db089a081c0fb80e727ba042c0488913026e1264a4d82b704f246343759181231212843f584d9232e344435f42798da623d401e85db089a081c13c84b1276d07de36988f5040e134c89f8323011506360bb803d00a2081c0c6943b04f506f626c81bc831b0b541848177007a01d4028844d040e018c17180e702161264a4d818d015607dc012918d230204dc15b918909b20c041a7834b18c50c0663c83471ac90b8e0bb8051040e06340558323064a022a0c6c2d506120bbc03a818d227d0b560bb803d00ea01441039167054645b4179913301560b5436986eb0bb6127c24c84a10fd6209c08c801b22c2526c688862f06024e74a46809303de062c2ae82e2860312848b58499015600f436985db089a081c19193b7011612c4085809128da1afc78a82ce85ab05dc03a82a322da0bcc89980ab007a014410382d504f725f4073810b010e38d4197802503c61fd413d42e381ae42f216ac17700ea0a8c8b682f3226602ac8b386e3007a0144226820700c60c8c1928025093212849db808b2936458c8b5947f0962042ca3681371e2a45a41679562856f02ac34b93590c1612fa151c4d302ed06f6a8888ed11ce20f447d82d506920d2c281418d8c7205dc01e8051040e19741518063276e0b8c20580e716fa4f8c30486bd019206f4186417780ea56dc31c818d00a2039c0898271022255c40bb868d089a081c24f84990942526c6588301060e418482e83f50da64e749db82f928fe4d6415b86be87eb18e4073868d040e1af41fa80dd065d0c06a4d863901ce1a34226820722ce458418086d3273a4edc17c947f26b20b3c35f4301a2c618e434682070d7a1eb41fa9123065e293402e86530db6153c3af85ed06021bb48b788e90c66)) (q (ReplayFast.packedGroup 6 0x1b6c36b854f080a0c2426e858f00c90c2600080a101ce38d419786db0662293498f830886630284000939d0cd60cc4008803d066a0ad2198c00101424b6c40f843d27ba0d04335939d263e0cc4085800726d50cc6338866b040e4f7400092db103e10f416f8473080a1fac33a8913273a0cd4687929312e60cc41d6870f09ba14d429684a286631c04395856d0b3a195c19840718cba074c0384335a5b6343c3f5881f0bc1064e0c9834719f5064e624833518cd028610380cf019202840c98155010b02142ca41938142313410380010712064ca4c824d81a21ae421e86390cd6169c27280870aa9064e626867516b202840008389189a11841908c4f0dd603e43f58c4b0aee19acae38973066214f492f40a1989a032406880cf08c2081c05c800109d209c40bd843b038e042404285d7093e02840c981e3049a10f2274cc4d0cea3134230820701720c8427486e909a2028433586f703ae06441d644e986422d6462680cf08c2081c00086eb2b42207c2f3857b010e13a22f3cc4d08c20c8407c800101a21bac40f843d0ce219ac6278b59189615dc3f59543080a187cae383ad12e61cfc2e58330831f1274185818e8877033c064843a894f10643d184a68b2b16549dc45a182c216822f2c1d703b2151a2f1c34101561a441204157853a0c140c781568bc32d941e845d78a4a54045e5457b8aa615ec0cb83ca8b9714ec1d645bf86fe0e5409f44e38ff61fb43c6413d827a4b5a070c449014a038427145bb8d3208d22d3c0cf09ca13a22c9d49705de50a4071807a8aff095435e41a39b02327c0d1886d12524c0a172c69505c915f626a84b90ba915ee2bd91c505da45722bdc3050bfd15e601e95c3051d0ce6a3f8bfc86671aec35983f4833f067c19c8333142113a606480d1004a10f40f184e885cb10241724561883210f225bc4b7112d157e2e087aa8ab70044ae181d28aaf0c8441480a48aab228420c455396220c14ae7446f8f8e11ba2a5c81f0a861f14096454580022bec10c83ca8a871b4c18a819f089a1506357881f0d6a1f1429fc3f5014914e664b834706922c820a2c44d06560cb403381448a5f019c15a452581ba10f2203c3710831001e1568315033e113420282dd080e12c400340518032014214dc6d3089a00041fc8973295a4e6c0208b23065e4e7411e829a8a3f10f4202850089df0f4c1bf83d4878b13bc1a38349164d0836203820d087909d61f983c5105209d403d4517862a067c22680a5065e0fd433282b48a271b4c18a819f089a208c2e980a48a1f2424575450b96ce31aa280c3f1281505160a282b489f713bc64b8ad719162baa277cc71069a2be2179c6f719b20ad213bc27707f20f1403d41bd860a0bcc0de9134895f12bc37b44eb827e0092274c36f0831139e1bf841889cb1a24271c7a308e50146008805089c32a6c3ab847289bb0e8c6ad44cb95be2c745998c8b167112be28c851f0b3912b660d8db7191636ea255d4070832129e3d3847282b711340ad8068831f063c7f6819b207912768218fd703363f8a23fc2e108e511f62548a2688f7187c0ea44798b523c52237c7cf0149118e22d830b02ad116e8218fda842f085c2fa827688b3526c78a4447880e082421e441797d213521a8c21f154d02061a08315033e087c26485d5087a02041a843f58eb21d5423943e3a2a20c2c82a43cba8f24a321a8c2df08e50cc6911830522b50c6e22395f086130c540cf840505be1b2c1d64307a95e40fc18590c68603422c181915885ff1d9c19542f19b864194178913c85fb113419681af05df101c059942c85c7076423942cf8f8a1f3405242a38dae153c10882e884f30374aa6424f847e094408a420f84aa1af4101c0dd024506ce31484d4835330442118d4081ab09b41104059835206cc03d40018002016431f89df067901660009327009253a402c8203041e25f433a92b7049609e412780d5064e25cc1e9827b8fd64b6a127c0590002080c107897d04f24adc12292e7009a0e04ad084152b7d083e10380e7065e3bbc2a7829300260104a0e8b451041080e98f800083ef4684810920d2416482402981051a01055e87490290332488a03ac24f212d016600082951be6055c31f93990cba0a4c02680450022004c159897d00b201d40fb8203251107de31f8207041e07dc3aa860880eb07bc000865d0c7e0a4c00882b30092009c00993990766011402694e9052a37cc1cd8381035a07dc03a8233061643e4916924b05fa47ba0fbc207041e03ec9e6854d28590166000863f008a0164944865d05260044159804d2732055c4be81f70407568496d87eb14e656fa0fbc00102ae25f402c863f05260124013939907660114026839b0702027c0fb8233061643e4916924b040647ba119d0452122427c83d8203ab564dfcac1409f840e207c2e587d680b3000432e863f052601249cc8157052a37cc103897d0dce1ba40c680590756075c37b4059840e000431f939902ae25f4373865d0dd2063434d829300220acc0248013008a013414a8df3073606b410180fb04aa08cc2a684a908e650b4a3884bf03c2027c17890d1237647248e98f0100b2471a04fc2331c664114848909f212a41ec20b809e80eb0c241838fe5215242d482680752109093e08180ff2059083e1038245047a05941104203849e07da0d6c665142d) (q (ReplayFast.packedGroup 6 0xc6c413881f020a560c09688d7058e045cad583e282af0284042800702661284958856f021a102c3698113295a0b2c3758d05104e207c082812c82670214086800708161b4c08980a1000242cc09994ad07f20e54183819925621264375947f104e0542099c085021a001c20586d3022602844b9819d0336523c9588647060d0216086800708161b4c08980a100020e4ca74839f010a15bc24a86eb01e6209c40f853902660d1c1a48b2507d62c742c080df163d04ce0038539025a0d34099850f1fc20c2c81c413381fe04148458197209104b60038b2515d60fa427d85cf15dd03ee19086ea8143028400380cd8cea102a050c00701f61284190931f00020cf420588f5043202841cb83f906fe126c33595a10dd61fac40f80cd031e4f342a983cb048a00ac03881ef037a04b40f780d310360464290412da3ae0bb48bc40cda9124ada050c001000e0c8419e88f504321134089840b01f6128498f857b0dd6209c40f91d9088e4a040508323257201ec1e481890b961672050c00708160c8407d86eb0fd60cf400084a1263e23d410c81130af64adc12583d312e603345588105043e1bac40f88270ade028426540fb82660c8498f800700020cf4205811307f2113447a948f025a055c0d680fb031f11341a08323014a079440f91d9088e076a0abc0070816000419e813306fe0fe495b824b04f60f52099c321263e001c000810d089a23d410c812d02ae044a096c94b0af1044e089834d06922d72089c007159e0d1c564410d800e0cf207dc553236a06642a240e38b6a3c52042c001072653a41cf8084819b3fd4182902881431bac40f843d080a172a042c18f08c5020634c847280e3139c21e4007800201c40cf80070c720204626844d16fa174c35e87cd0f8a06c410740818c724e0c526400780e2001c040808529d21264a2784a101222fec85980830345020603880070f7e02841388091021a039c04040a180e20c84003808529d2126425090b30142039c19795710cba0ce49b540a180e23132042c007022101c6003800100e211340739391273a1b4c042863916fa044408982f90a9609bc21e408580e23d1c0038d0b00e24e7432e86d312264f749c880e7000e0004338811117f6568437589df02260a6c24c84a1011a1fac40f826f216651fc21e865706d20b7c16e83d108e6176c1cb85190e1d01c633a80071a16001c03881110c72277c25094d5010a028417840c78a2a159a050cb590632313a042c007022201cc5fd83ff0c72000414282e50b261a3407d825707ea08d45ac8c4f189625cc12d819280e319d40038d0b00e102061388007000204346518afb07260e7c19340718642001c0888bfb0dd653a406c87eb01420f4c4b994ac800f01c400395b51899001e03895b5026601c413880070002020422680e727ba076c223881f25b5020633a8321045e0344000843d0892001c1ca820700e209c406780c9010a05ec0f1807b021219a42c8925e80e301c431c808101c62df400086bd0f9a11343e281b126724e4410140718002001c0718071025a020406380dd0199068e0d1834706962d2a0d1c3090a15033622693e30682049a063c3210f7e4f8c47a8cb280e34e44073844d04de031c10480cd00e20cbc4528eef054504b604080e3000e000421e837f04ea1e241f981a327c622943fa812d0aa9068e000800701c6020413a83f30f161dec21e80c9019e4e4422683d7263e0d0416f81271dde1b742a78325289e0cc416a83470696349c6c48d811af62e940b98573034601cc49a42d58a160c2416a4331aafe1e5c385430986120d3c643430996ba15cc63342d58002106c222912d18c613dc636427581ce11341908a4d07f24f8c1e38341088e09d4052408181c64e44226800700024f743698341024e020431c8b7d01f60fd41fc408181c6113400386d300024f741a08127273a1ab432e80ab12264e4406780d125b60fe440f948f087a111c01282df0b7e19c4239851901010ade3d387a30c950936043940881c731340718133a932001c000820706fe0932071d5a101c6001c000867506420284375837f0cba4fdc81d881f114209bc2b040a196b2000419080f90dd60dfc62588070fd6099405040e3800e0f5c00083411cbe550ca7b9501024e185c20280f90dd6312c6278b59100e1fac21a8bd10aee497c05093f7278a11c42518581191e064c49489632bc902865ac8c4f07f20f5c00093d507aa064ca008d0e80cb4ee407280e30b420c9a003c0a12b6a034426983310142081c0008133007a042c24c80870942526c00393e3114a3bbc19086db0a9e4f6c15a400781ce113410383410156009409b82b700ca197415a81fb000e1efcab9406581ce081c1978b23149a1fec3f68eef0db61b5c2a785b3289e1e3403287230ba904ce45080a1040e000409993e30fea3bbc2a784070a4904ce06480cf014211341038001061204cc2f182d5099e128a16ad29300de1d442c3413381920c24348865d00020d0406780a1265e0cc422682070cee1efc308863d05d210141c4843b09ba523c96b802502660b5429e859c85ab197433b863d09460b5417d44dd856a4a4c3ae801b094616040b5443b886e155a1c4c00101920cc43df82e9080a0c2432e86770c764c7c1d6430980020d0406783310142039c103832f1c6a29343fd87ed1dde) (ReplayFast.packedGroup 6 0x51fc0e8422999a608a466742a5800215bc2bb94d518710a6e6f9829b05860aec6f642a3aa7a331c1ec8cac853f18bc19486a6853b484ca8c915c853737cc6fc82bd1d4509ee063928f004a12ec2394275a5ae4034169843d0b821c3212dc25b198e0f945bc425b87ce0fac5b741938bb2064a12bcc2f16ae0f6c6154237a2b65464908422f85920aec80542298ae2333210fc6c7062d0866000856f29aa074210bc1d1198632fc66380df16dd084e20a82dd02e1083e2e4898482870da40a1420d889612c4012807b02720f52104c80d2725081621a93050ba9080e62d8c7d18ca1be464141e1887a076e1b48500822710f420c82870225070e2af843c830712b46b940c78306031a0dec5d903c610f2011c5d30045044e038811283630f4c1c083d4834f02fc09b8546834710f41b4841883270d7c21e418f8b5e12fa0b2c27102b708dc81d40a3a25245fc051918682af15dc7bd40a38d06028c26c92a32a2104360bd8025017e071a074c0e9021a2ffc2128c148163136445480b10a0505461b483d4822709c42d0938a821b10742158c0881df1c4c5aa40e9885210bc2118d448143075c0c883ae810b1abc35a84db0a7d001e40f80e88003001c000897c80b3007c10c4001810a1b9c3748639040e000408680a10cd60e5402c93cd25ce091412580ef2572150c0c683d10fe610640b2843c80b30214086844d00020bbc050811300b2054412c81a680b30434050844d04b20162096c3f52815044e050810d010a1b9c003811300a2191a089c0850d1a0004177866b0142043437386e90c72081c0a8856f02b6044c2a183f501c23b7a089c295022619d40c7800101420e7c0a0810d089a04b44b992b906024d3c0e9815704ae05cca8494b082b702842b78113010a1ba4086844d0dce001c10386390cd611cc33a818f00020e7c0a0812d08360bfc27280e115361d041fa829f12e60c049a78b1f19b614e42c68b1c82a300041038085021a054426684a282af001c57383471629054631c866b0d1a11cc22686e70dd20544037832303c2145c204947082a3113417f92b709ca2a6c0ad40a1821a064c05093cd25ce03bc95c83f10267092c11e83270942071a050c66b03260434226812d010a1b9c3748639040e0004177868d08e606440ec81a30726022c09f81af0142126c17e804f067d028608681930002021417781a30dd211343738007040e18e4335868d08e607640c8808b027e06bc1c983d70cea165c09681c5026609b42498a7702a20fc4050843708e2055a0d7c44d011e06ec19f81da826719ac22686e70dd218e4251804f067e177c099806f035a06ba0d1c0850dd2043422686e7040e18e4335868d08e6075c0c88193075a31fc99383270fb2004495c92b683270214266810d089a04b404286e70dd218e410380010cea19ac0898193279a4b9c122824b01de4ae40c68543034606c4250804f067e12ac09f843d03b212bc2db85c5289106c608693cd047a19d40c7812d000e0bc42fb85770a71068e103810d279a03bc97380850cd6092c000839305e5064e335810d089a04b404286e70dd218e4003820700020bbc34684730322075c0ec81930346128402783ad011616fc19f821703b5068e0c980850dd2043422686e7000e081c31c866b0d1a11cc0eb81910cea068c0288093002650b407083f507f20eb20d1c193040e021431c866b0d1a11cc0898675021a113409686e70dd2128c0d1808b07f220941e381e1035f0384a3841a3853a0c0c0cfc49d08b5064e04286e9021a11343738007040e18e4335868d08e607640008675031e044c34d841b18fe4c9c0088013285a521c21b80e10a2e2a6c1e2874107ea01a440489730946131c2b782a5053e1dcc7bd89610a7224f42c694851ad904ce33586e70c7218240f092b6825b134c042c007010a25f2045c24b0d5a0cba042c675000e0cf4369844d02660214000808b025a07040dc819315f60c1c24d86eb0636013c40f819f064608340d7419f800e0cf410385df023204cc042818b00020e5c73984388327001c19e86d3025a1bac40f80850b22165c045856f07ae000410f8157800e00741a38349163904b60458007067a11340998085040e00040ab8afb2166165c0a8812d0646066c0cf8193045208141d0419f800e4b6c19e41938fd6207c649851f252504b60bf86d3256e08f4075812d072a0712096c499011e04b468841578116001c19e844d010a00040ab81930ab60fc495c41938da608f413693cd255e004437592b9035a064a0abc6d311ea086495b823d04960d440e2408b800e0cf409980850002022ca568157094216449588d0505960414577419d8166565a0abc1330002001c042833d011652b40c790b302ae1da421c859702a2066c1d181c883371264a3f93b6831f001c6148b2482af0004003808502660cf404590b3040e4adc11e824b01d603bc0e581c70932177453b859702a1022e369820711ea08640ab818f279a4adc32e808b06c2070c9b2821300224ae437587eb0327207c28f418f89420c9a0abc443007a0722099c085000e00044be94e907260e7c1c38327067a1b4c95b9399281604b63f586ea81430ba4af6865d0e110216003840b0cea0434003840b0da6044c0508001010a04cc2b784a12562055c1cb83f908720e541bf83b3060e49fc24d86eb1a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x127c24c84a10ce219ac33a83ed2b42001c0f286d300a2024c01f95bf29d2081c16f840508e60eb439587010aca195c8598297276e1f6c0b8413f827e1cfa16bc4170e1e15f423942c9a4564754934926705b647da15fc1d508e50aae1f88586814744f4051918a813b02749334065840e019213ec0af04f90a9e1f893b6854b4adc12c8132813b45dc8d8925d013a475214dc5470b7a14a20b8c39102e10a5e1b683ad0e56195c113c237044e0b146238ad107d62cda0c7c18f09a90a4626a85b9097d098e163903684bb40941639158849b125417d4227990231941f48b5e844b54342e8421983b215a209cc13900f5084e6f982c11bf108361b884128343231ca2092ec82e70afc6f941418282300c216841f18c105065f18bd917b5043612e80e5901e114206fcdb91a8e10846b74081881a0eba038c10d2699019627f8080800f01c400080e513ee001c138809100c9001e03880010cea504c0388001028230ac4fb800701bd0506000807116ae19d461e820d01ca30bc13180df02e60b64889896712be106c43788b1034230dc0a0835d07561cf46194171a422564c8ad40df80e200040b8800100e22d5c33a8c3d185e0fa406f8b6081cb0a5c33a8071000230fc0388001185e03941eb80910b2e343c61c82c9191630cca4e8bd4810b112c40f80850dd5039614b80e4800f112c06e881f0cd6021400340e580e200040728171904e4f2461940e5800201c40b883f3187230fc5ab8c2f01ca30f2106c071054905460a88b7482e319d41fc4165884e0c720a8cb6f16f6322c5a440e5800201c41eb857719162f5406fc5cf186501c606f815100e219741b080e4814f0d840b2407182a201c406f8171053619d40c5800102b60a8c1d9868104e2342c9fc81331a1e0934053804308ee0f320adc1851fea0b04890407182a2037c038865d0d5a039614a8df304e222840ad407181be0fc406f8071263e342a038c0e5273a01c20e2c471045101c60a883431a1e037c1388d0b014e5684450824d0ce2165c33a8001000e033c06880710dd6201c103802502aa07142b785910b16333c181820c80e354040388207004a13fc0aa8373075e04fe380813e841b329464c8cc7052232fa089c2f11985039633580df02a24ee4072939d022252641a18d0f04e2029c45086e90dce18e435c80cf0d6203441068113087a081c2a6420d840e11cc0128155014105c698f9327174605c20c2c2b9058e0b14801417180924e2a0a8c09101bd04363f984e0816702cc0864143871a0e3a06fc297018a054408888ff02a2044426782192b42037c33a815108c2044406480cf041a0004109818504b619ac33880d11142050c1558025044a05c411384a3045a14ec29e94ba845b16742ea851d05a5089e24a93a3054e0bea112d3dd1a1e2284000841b066a10f416f85bf08e6146417a41438432037c33a815108c2044406480cf041a000410981850cd619c406888a127e6006c9e284a32b421bac1f68225044e050c2ce94f709921a64239853b05ad089e2c082d302d60ef4a5d422584b6106c17a858105e6085a10cc15125f506163358111019e03246878825126a12540c286f7004a0fb41b583d48427287c51d8a37146202f4112420d800215bc11682190d3a51fc24686cf259d06f69ac837726c505460a8867501be0004106825b0dd6201c06c8913152e327cad080e727ba018c32e828329d2127c039844b000219c404684a10932562ca3f81d10426042c2d2845f00f6078c0de8217044e32dc172907705d9084e1418bfb2b1213549ac80b71e2a4d8c109830d004a16a42df420d82a2036454b80e71226018c32e828329d219d424f80df0896000431c86e90dee2df41fa80e10932128428b947f095207442ea825b087a179410b8141041a089e8b595192455083665b82e50e4a0bb20a8d4e9093e01cc06f8087011a128424c947f044e0fb40a8810b02120324103820c82a319d400094d503a237141c883ed273a037c5fd958909aa13bc1ea815126b20e0c1b2861b05ed089e37480df011a021c3388227021604241ce80c9040e0fd410642278dd21284a7480010cea535406f849928fe07446e2866b0ce201cc5fd8825073a1bdc800918f044e28ac681907685ef074464f8b85196e0c0c5b78cc903fa32fa16ac2d519c50bd665e912d199d0bce896906c85af0db4a5d870f0a6605aa0b8c43328e20b5c0b8841485ab330c5ba867f19ad03e66e2839081bf19d419080df29aa03e425092fa81bf19d406f800116de32946638cc312fe0b0417b40c58002031206fc67501be207c190843e852f1ae400340df81be209c48980012792326a06fc2fd052e0bd4000867507f20be4182939d052a4e649db83070612160489682d505e6037c176430999a60c2416a897f12550c2666983dd194d0c1e81382c722b50c1617e82970cea0bd400083038676314465080bd17c90bf614b8675000215bc0e8869d06060cec17e8ca086074e44073939d25264a3c338866b0c120c06ae583ed0ad50a5e33a82f500020bc414b42fd8aee2da217cc3e507b22daa17ac5cf00022a5c64d429780022dd46718ca905ea0a5414b939d19390bce5fb842d19d50bc65f98ce485db2fbc2168cdc85cb2db45a442d596f610b45a442c9987a09c42b78571186a30cc0b194d085871fcc2dd42bb87f2) (ReplayFast.packedGroup 6 0xa3a04ec44d0401024e00582d50212021c049800f0f4a04c43df931f0932128424f803d0192170c01281a70c76132426980172a860004063809d2a32028a049c00b001e1e94250849f007a5394031938301b2024c31d80e70493069c1da422d800e0804062850883cb00f41da4139aa5e0f7c6564135826a04e20d4cc05035240420eac3ab05d60e9a0e1c1e5081506de3478693024e1efa0a1d20f22b2050cac941ad818a066e9f1820083034564a8c920e81c7112c29f408d835a095a030c6170c1e11ea005c4a1093e002a00ac0b3002a03142ed83c08017031424c82d508062fec043808d001e08740008061001608049f1850909aa038c34b80b7276e0ab40cd8291030219dc62a825b107106063a88cd90302080a0d8c751012e080c5a393c4835b0be465283df16dd05ae1d88b650759020634a948701020ba2030c00f00c205aa0c0c4bb0c9505ae24f849902d6002c007818107060314100840b293613540d693e28303002c0628499001e0fe41008a4d0816526c9f183bf09aa0234ac4816d016e06042ed41ada6b207ac78a41718c3e185c0ea416b82d6003c10040c783a2031c34e416b893e126416a80870016003ca4d816a82db11e426a416b81ce55c42268a4d018a06b49f184d526b23c542378829260904c630c840081f3316c6328421190503766328c83085a2f72054cc01183a1084606400b8016003c31c866d018a0b541ff8201040e2df40914061818a0fcc9db840b0a12080201fd25d2a32462a00fc59b09e5005e2a7832e801731fc00b801f001e01840548a4d04025394031936b0c32002c1d483b102621e6c01f84f48153003c306936b1499018600b8207003e0b5400780610e521aec359833308e62dcc156820080c3003c4014017801e005c020c5c71005005e00f82d5002e003c5268201018a081ca7293e300824dac33280dd0c190106007850d16fa018c1568bfb19b211cc35d808d008210f480681dd05ba1f7c2ce40418b9e083c24b8274803f12641fc844b05aa005c0078a4d040203141038063078e2df407382ad27c605b4ab88061297600fcac482490082314c00f4061818a0b3c78185570c22070a020c53d045a05aa00fd42d0a7a007a00bc00f00c2127c16b8973002e31fc31c94b3267219742848bfb26f600040b880a90b86222c44e95e6802f003c99c865d0c7252cc00a8017008206da00bc2d712e6003c99c865d093e018400b921122b603e4a0c4017801e005c2e1887a802f003c99c865d0c7252cc1e08017129a0cbc0d8824b26f50b5e00793390cba196431c94b300c20f4c1258bfb0fcd06de14d83c08363253c16d8b4080c3003c1fc93390cb219740308bfb298613bc0d8838507060b5a030c00f07f218e499c865d089606dc10586590c32127ca59801500c20f0404594c3070a372c43d4015802a4dc214cd3c50cce0a6216dc35711550b5ea5d8a4c81bb037416741c38812070a16ac00f08150afe4b58ce680c34e04059803f012608941c1806085770004a8c423b84760882035ce2500d5002e35d800a8557014c45a42a7840e1822152c0011a2909e600382788537536c2ef421380020d6a0b9c173042508363d1820c84bf097c98141f182fa07c214bc2070ded07f62b881fc844f00bc28d421b8cfa29c210bc44d0435085613289028417122ca3f41b78d0e06da101d50d0b0d06be27893c4801f06bc24f866b0cea128400786e70c721ba410386f7073a001c10383f908960fd41b68061012600fc2f281e3800232f46198353160506be003866b001e1b9c3748c7f040e1bdc19e844d00a2075c0c88093007e0eb209fc21504160a3a07dd2d7055a4aca007c675001e207c07d40b380264caa02fc1630451003e14b80b3093212841f6805f28fa0224047859729d219c433a8007040e1b4c47a8aa702f60094136855d0bb2003c0d785cf000208a40f1813f075d078e1eb820708a6080c0f0cb0306a632f20d7c6d3000e0d42059c0b3052d04ce1768cbe816706bc1f6805f0112023c10380b3279a4b9c07582ab276d02ce2268089011e127c338866b2b42001c10380b304fa009426a935926c6078c1bd841481671b4c2508089011e127c338866b2b42081c05992b70bbe055409940b3889a081c9db8323016608e40dec1bd09a902ce059831083670aac3ec847e835f0a5c1f6805f0112023c2cb849f0ce219acad08207032606cc0da81bb035606bc0f082a725cd07861bf83970b7e081c0f094a52b7d078621e82df08e6146416b41b3811212843358207054a4edc1b0800f03c1017e00381b3007a024c02f806303cb4adc19e41b3852e06cc11380010932128433a83ed2b4201cc00381e525b64b9c9e6880727024edc122823d28fe08840e88c9f04b62d840a8821719fe0d4c83b8b0484b7096ca0941b3893e06cc113849f093219c433595a1000e1b4c07980510126004c14d861f05d20dc40c784148537081c15f4227a9d21264250867500e60b6c57d8227052e0f5c20d83ed2b42079436992db01160aec403856b042e44b416a4227844e0a5e003833c844f53a416d8afb093e1264250867507da568400381e50da64b9c9e6805127024edc122824b012651fc14b81a307a200540e8838b0536089a16dc49f09320b6c1cb837f036619c433583ed2b4203cc26a93632b5e3c5216dc49f0366)) (q (ReplayFast.packedGroup 6 0x131c14b889703b209340e1407185465192037c03b0cea513c205406b8076012c2058057a65e0802025c82701e1010e9b1814f26b100ee01d80572772102c33a804300764d1c025806b26be09c40be8217040101ae205804b808600ec02b8007279a0cf2021c03b0096102c1428057039250349af8043015605ea02fcc531859012e02f803b0392015c003806f00960004035406f850a010c0558e5f02f60532035cc39187a30d457185712159017e003803b0392015c98c823f04da51a402f86710cd60a1434686e90dce11cc0ec807080bf05fc9f383ed0ad64d34249816c80af08f49cf404b80760724a87810f007605cc9a380570cba029c06680570096197401d934702e6029c205404b8096015c32e817300de017c04184a30002071202fc04b0076015c037801900220a0c0e4800107da344402f404b80ae00ec32e934702e6029c205805727e64ae401d865d06c2072c11e8283039219c4369832d010a01ac02583ed03650216369865d05061ba4153818d0eaa502a035c03b268e05cc02b865d014e0d840e5823d03924fcc369832d00d619c495c826d050656840de83ed010a147a02bc03b0392543c0c2403f93ea30e44fc8bd5187e30b4364825e807700ec01f8057019e03d410e80a309c6066c067840a81eb033c20580cf00764ce432d863929664c5c01f80010806096c251921d009a04240ff40cf8cea00ec003803f00ae000433580cf009a4f2c25190ad08ea2b8c5658b09161a0fac409902702360b045828083234d033e01f8001021e096c0e79026807f033c000803b000e00fc31c8279049e028c0cd40cf881600ec00086750cd61b9c37481d10d3a56740b98083030a0134a8780978bca0a5a041c6390216051409a403f827e1a7201dc03b0002033c01f804d0926043c4fb840b01ea020c0f281ff206e462c93680550549020e61d863d009a52cc1308187010500fe067803b0002128c23a865b007e0a0498f950f0c7e0444856867715962c2458584d5174e099440b84f70bde2c044948485096a242c58286cb02ea15642838547160500fe25180cf0076000411b810f13ee30e45ab80fb007e0444687808d012e33641ac806f278a192ca3881b103fe010c5d3403f821e30ec57184fd007d03ee000803b01f5033e01d8001000e19d4067804d092604dc0878c3915c613e48568c310da2069a087c307021e048a09bc25b2439043e1658306819f19c43358675000e128c07d931f264e543c01390ad15c62b2c5868ba7033e0fac26a9027019e0b0418a93c5234d03ee12d823681e3031437540cfa04e488c90893510c5e11b411391c311ae00349ac9363022e0fec1b886ed06ce47a2041d037231649dc9dd91b2807700ec04186730cea024e4ef840a810700ec041800118aa1a840c2809327fd02fe27980f127e5024e39b866d00de12449e29293278251c43a882dd04920772041c03b0ce619b433a8001019e020c05f824b030a27dc619928f0125033e01d874f103a19cc33686750926123424280cf05063b5c0858137026a4b5c09e80fb0dae04e438684a9021e12e42e084d527d205aa09cc74f0e6e04d4246881d0b9e14cc0b540cf800206140ff8275030100ee01d820500761e94000959d0d3a07440c28261026a145425181d1091a04e408880cf076904e615f8357027100ee000959d03a219ac01d804d09260614a3f8300807700ec251418582b606147f8403b8002001c09c86712b3a1a740e8803b263e096c0c4d34f25fd04e60c48b08807712142468007040e1b84000813925721ffc12d8679053a0a7c12e91570076408a09cc4310272056a13ac431011909260b482028273402409c824916f1028e10e84e3050a028a084c10918b9028e34680a284c318f49c142578cba0a82124c3eb07c22e3c56684f91711051636982070dd2051417142438a8e16e472741458da61ba4344868d04aa1d6c0a2423b803207b40e9422f87ea0f3a10ec63b0eee1df4398857e82d705ac95c40bf817e04da102c04d0c7e17c20fdcc8d278906be0d793a283cb1b5420141d582d21f7a0e7c00715c6041490e41a7898a13b20c4cb0d0aee2b2a0c3cc3903fe13f42018ae2827f4ce4238865b094504261178108826f4a4cae58082826b4b3c94985650ace1994ae54123858a3ff2085c787055e4f1415881872be904260e78ffc810f021c6a184271b1503460c482d300f616ac29340c989aa16b41be40a9819202a46ba84271a790326054842d083e352a063cb1d0e6635ba05fc58928fd028e31c866d0245027665e842d17d9021e6038c1280e709843264017890e123a00ac4f91975003e121823a8017003c04e821d0016003c01e801505aa021c03980c90efa1e0c3bb800b014619cc398872703ca04d40fd93b7002e02fc039800b094255d406381d501a210f42eb820481930b54043800b014601cc3368673263e00f406480d1004a02fc09a8137075e0eb43bd8789088210f40c982b709560294387854f2a01031e00580c7047e042c059813f2919031e0398737001e027410e800b018e042404384a1093e00f412440c7801602cc2e7948c80e7002c007803d00e6005608580148127005c10040738016003c04e80a301261e9424c84a1007a01cc16a8087019203440128137076e00045b88cd319a22fb46198ccd07d6457a051c2450212) (q (ReplayFast.packedGroup 6 0x1b200bc0170032027433a83f90896002c338866b0dc2151ca5d83af07860da495986790296170c000806b1a2501be02783a503e5005e00c809d0cea0fe400584a30ce219ac3708207263e0e042e185cd03e6005c93c821f0ffe4d8c4bc867900de00045868acb161215dc0424017813a006400584a3040e19d41fc8671264e004498f81f3094a16e41cc85cd0b86151c283847508960f5c00b85110bca201c0008c9f03a2344c0398175015d02762e7809c80e72dd461c8b0919ae01cc67140a196de30bc57f8cc7026e32fa04ec58d0b1e16442c080190142201c3f587e9103e128433586710ed6028c98f80b90ade1b841eb82070a7a14ac2dc8d3f08e619e404e80cb0002054405e8d12819744b4000815119822fac99e8cc6813b106c1d794bb06d203a40a0806b80d60272051c0a10ed619c4335881f0fd21fac403858d0b1e16442c0856f003214ac2dc81f3094a028c9ac92a126c5028e64f83d7014600040a88d13015e02f65848cd70cde338a057c5ef225a249448c8cc119924c1c5f540a3993e02bc4c181330bde0544689892910da258c9f895e500f22c9200bc293002e0044009889a81430064078406baa320a7c8b6806b1ffd025e9b180b7012d02760e68ff90572401a04bc51900490216164829f207a491c035814080d300d47eb4019819a0062033c6b90815010e19583c08033102c06280190cd61ba414b81d7089a0cf200cc6b90032010c07a93b706fe081c005808f0112064c0d580490cd61ba43738297019650a413e81d909d5010e00c8043009306d40054043803203d41fc808f276e31fc04286b1075e0dbcaf6833c8037070400540198032081c33586e90dce006c2c5804302720cf200dc6e70cd600641f8804909464a4c00d4049803218e433586e90dce0fc410381bf0372025c033804900d210d40674069840e01a412881c280d302843ae8176809306e41c9804880cf006433586e90dce15bc034859707ae060c00e800100cd025e31c8295030a4e6415a82571be611cc0e982ef014101a61f8876b02c620bc04b4015802a330a033ccbd17da333c05e8cd480934f2c08981c280331b9c374866b040e00641bf804900860c5c1fc40498dce1ba43358639040e01241fc86b107ea03840fd801a8093006437386e90cd618e410384a307f21ac41fa80e1041e10f200cc6e70dd219ac31c82070032010c02484950d62082c1fc4049840e19ac37486e70032010c14b940307f1010e31c82952b7a06146f98473014612540fa401b80d20cf200cc0190cd60a5c1fc817f1049006637386e90cd618e410382951be6061423981d90032093494993c5035e0a640719471081e010a00cc4a3041e128c31c866b040e1ba4373818508e60a546f983d7003203cc1fc83c701c6038400d878f09461a6c29e80010139006e3c784a30ade1a6c05093cb0002006c2c6809c8037034c64f81510036332c5878ce519ba332427c813c8037006c03a80e4803702bc0ad8049021a04ca00cc2951be619ac103935d05660f1c07180190036019c07084a903da08ec2fa8276830b0a546f9868d04aa0f1c12b4175815e05440998175042a156403c890f15fe2b641f78b0e82ff092c0e1407380f201ca053c17f014d021e043825c81cb08240728b2080db4b3c036406fa15a01bc03a410d80f204320bfc155025901ae035807902b505f611e824b04b2071a0b9c2350ee905ae2c0827a82cb1fec1614155850e0632086c26503f903b60768154813b33545f68cbd021a065404e40ed891203b2069c14100ea034a0b0c68d0cbd056e9868adb1632107c57040ed81da13ca0aac02501da12da0a7c0910015053687681992055051616082b91ff504fe1639592827b01e422e4139865e09649fe413780f214da034c069065d048e00482268227091411e8220821f202433740ed81da1892085c0791671042658e8b39085a2b7a081d59323f103d61f8800a818f0064a1640af822602bc6c2842f181d02be2158429184901d603a8103020a3f72053c3f527f5008e0118007014e05540b08085810a0cf2053c023064e001c0e14059815e0b42025cd6f018e24846b54023814e012c02c86390dce209c00382070d62008c067c2ff0679016602c80a7009618e437389730896209c10386b90d6203d4071819106d216d43d540598cd6029c02586e7104e001c2e486b9052e170c067843d08920dc40eb8059031200045814059a79601641d640fb996a31ea025c04b014f19d4053800104b5034e5798ad715f2059457440a7800e032c05386e70dd219ac35b8007040e1d9c070874109a606240008b251596055c58440cf800e032c3b3814f048a079c95b949681974b9c19e40a7814e001c0c48001161a2b2c58481570e861d14582843115f9029e0538007263e056c1f680cf01e2207c20d800118722b8c61e8c2f16c209a488980d30196089461540cfa63e056c003800103ee30bc078881f019e30fc2108c2d25060dbc069833d067e070a07ac20712e61ac411740ef89f230c2067c3bb16c101962648064814f15bc01d40a3a6f611cc11a8218810f0b141658ffa810b1b4c14d40838c5e0c3a037cb8500d615dc024406b8e2603bc5d4841f17390126603808680830124ad2403b80de01ac266806b007601042fb823f007617dc11e806b0946209c33586e7000e) (ReplayFast.packedGroup 6 0x1f486482c701d101f69e5802d00fa035c046c111003101f606b8fef2796413c07f90eb0596000400180d315c6033c0278b4518a60232016c1030162035c7f784932216015488b8105009a432401687e100fa17e441f882d01d9040e05884932216445c06b8fef0c7a000c88e81050dc6040c864914b15e9040e02a83b90fc103b624084d9020502c606b8fef009a0b1c864400381ae3fbc086911d0162441c076810d223a000408a904f01ae3fbc07f80b1220e18bc0018009824654c2001c0b101ae3fbc88382c10596433c875865d072643ec08a904f021a447431780d71fde03fc01480010dc201a47e1822711ae238446d8607001a045c42b88a31286000c3548427085a0d9c1098009062a0efc15840b18926445c06b8fef2216045482780ff021a447437080b10982444208ac11502334c7c864411581ae3fbc1638001021a0ee4016828d1112250c88e86e1022a4bb48884115822a1314883411581ae3fbc08683372239043608680d71fde0b2c03d90ea821b035c7f7800700022b8c08291168207130c88840ed866e4322074c0d71fdd036612081270075035e06b94e92191035e24f82bb220d031e3a9847c81674b5c0aa843080ff238c416805509b201fc240408984960f4429740638c661c7a020c00700c6022433586e90dce18e410380408113001c03d803b00164edc0e1817d067901ee0038063899a0062029c59707f1010601d800b073a029a01ed2b9018e095a019c44d1be60a5407340258c7e2a1c9cc4009801200f48fd4009804a467c020901f00a600248a982bd005a480401991f900c601f441f8841105a221ca8891fd098613149039493210d018e02080ed203d00f6012919f0082407c029800922a60af4900849323f218dcaa74033804a467c004915305725062012c0010012454c0129087006600f480f82c700c622341454063804a421c01e901f01fe00248a982c7108e018c02491fa80c7018c24991f880c70094843803d203e00248a982c714e9012602a8f5c807b00f424f91f90002040a01ec499001619741b080d9062a127c8fc8063004a421c141800922a63cbc16291eb01d206ec903846b11ae2264ac291bd064601ec8fd808f2402526c0f483791e2a47f2012c001050600248a98f2f0112407c24f8063029e002c01e91f9031618dc08182c523d6012405990e7004a046406b81ef2919040e004959322a50226000800922a60b1c04491fb00aa043490384d1020504360049153058e000431880ed1a3102260049153058e000424981028107439c000800922a6010480f82c729ae223442388df010647e424d8493240a47ec02a81de810700248a986372a810106000800922a6127ca8c91f88013002402691f88013002498f908729d2407c0209207011247ac07f82cb1a010026a74901f263e421c02092070012480402691f90002020a076c1052401010602093cb210d010600080ed011247ac63f8041203e439c0cb840b009e0b2c5ab40ed98fe0314086800701da190c04491eb05023cbc80f80ff15fe113c8f8839f1246150408a812d03e234a434481a2822b03fca83410d800e03b419e80c506560cb432e852e81db02248f580010d1a190c14095a50082004c1d59497285a521c0ce8e1f0d7a144c038812d04b5022604493cb01d20444044804d00310226044901f240e0e641c990e723e24c7c84380ed23f2126c086920481e700ac079410d83f20c4c0158199240203ce080890710a62144432884128a6051a076c39921ce0e4c8f8931f210e07e490383130112407c317896511c2215c4839200816705240594089a40e0a0400580490002062c8738089093e0e4c90091f923e21b8c31780391c5e0c7c62b91fd03f2046425e908681d3053c24f801881cf08b419e40e5903e102a070c00103c1034e205816100d9033e027800b00da1a349ec406988da259403440cbabaa15dc3b840bd82a6566205ad01d20261edc80f4017800e005a057c0e7014502ae2bb807907d6468a04bc09717d6001c5fa835517a9028e027800b02290286027800b02210276142817b05d20b9c19f8252812f000467a8bd4812332ec27b8cc4810b51cc6624073809e001c5bb8ce119ce2dfc662406f828a08aa027c091009d01b600381ac809f09c4027406b8ff24b2a02dc12f00b5019609d80b50b62216a02dc20d08e5013e00393130401005e2e7809d002e058c2a38019040e1734335867100ca0e4c1bf843d009e02240478193094e4abc04b81f2809f173421e86710cd6151c10393fd2696128c253804f1d961324055805b113e01bc0b9404f83e605b4027806c80cb027400b81630ce219ac00c820700ca22ec03584990112023ca3e816b004a1354055816480d7027400b83f102c6151c338866b040e01940b9934b00d64c7c1d78ee3286a01be16f833c80d7027400b816300ca128c1f8929327fa19c4335820702e605c40af833c80cb027400b83f102c6090c1d794e927324ff40e140178b9e027400c800b094619d41fc86710cd6081c00b839306fe0e542e6843d00d649e410f848d0ffe22ec03787a705be0192035c017013a170c20d800b094611d433a83d7000201aa036d44b012d01ae0e88073225a028200bc019013a19d41fc800b0946005c1c1815902d201ac29992ce80d719c433582070a66166407693a307da)))) (q (q (ReplayFast.packedGroup 6 0x47c0354021800653a400e8493003e001426a839907360e041c98495001e012401680290cea001c370865b0c7e0a041fc83b304660084030936307ea00ac26b8485017a195c81792412456491c08080468043007c1198021006205340cc84692be6404a018d1cf205e48ac10d9246804301d4568400f803a124c1cd802d0726001432d84950c7e53a4001838107320a040228029013e135400781eb00b64d8c4108211047217dc2ea400f803e00a404f8675000e02a40f785c9001e04ac1fc83b301be03e45dd8021005e00c4901901b0f6e042a018c577033202d46dd402f8dea4cca00fc031003d0086041811d10364984934926b215640d41898020805b18fc049402b89aa02dc0b680c90e1d007631f8045003900a6238801680430664079401d809a007200fc02b00723f7a00ec39b0052005c00f804305020e6c1c08393000a18fc0148675003a171c2b780070b0a165c0f7802d00422d7c6328c8101ba03ea010c353004100b659b810916622c7465a8ad0804335cc6b58b9f021e35d200ec1ef0ade001c1eb84d5013e19ac2ea84b3005a00840c1801d09960d4c025401f8052001c00f85c90b86303456f835317b9007e140839907360e041c980050c7e007c014802f01aa005c04f866b09aa105c2ea84b9095211cc1f6870e805f010c140839907360e041c980050c7e00a433a8017013e19ac2ce84d5005a1754089933507f20b4c01a861f005e12fa01ac523051100b625c802d08e500a60148034808753a42514035806a18fc9c193d729d2001426a93590222010a01ac01f000a0e4c1c084d5006a1042024c083206648bc924811d03321cea014d4e90051007e00f802f80264c9a00fc2450c7e53a4002801f0c32187c0c784f30da219dc014c78b0945007e00284d50b5e091431f8281003e3c54abb802907e20cb412b80e6805353a431f8247000a13542d782450502007cabb80c9024e063c25181b70736005c1c98f15070204bc1fc8523048a08e40f6807d041d00363c580408007000c002c04d0091000e1cd8399000600141c090e50dea0e4c87c80292212124c24c91051fda445431994ef11ae237408b893b00c600bc1d983632aca1094006931f061e4132017d11509323fb4249910525260aac866402988ea0e6c0178675000e00141cc838121ca00a488d800300ba441400b863300ca03d49db8053219a119c31988d711ba20b449d930129d615242b88cf32ab5019601484a280bb127c7f691150dc2133c260904d221e040404d84d900fe23dc281402f87360e6400180050702439437a802f0ebe0fdc0058fed28aa0134882402f873200141c08029223618fc1cd8003072604c49c18677219a192432d9109005e3fb424f9105222a18cc23390e5112a446402e845700061bd413f8e8f1d1a43e446b88dd105a21fc49d95110902120c38f94eb221e135c26f85490aa215c43da879100ca24dc49c88c90d0a549c2d485a3059a0ff420885c31aa500be00283990c7e4e0c86686770cb6442402e86490736000c1c090e50dea00a488d804d220a53bc017945511ae23844168849090615d41609524805300a4002839909364414024c461003100a61cc80050736125431f8393070200a4232846100324c7c826402988ca128405c808d0942000c31980b900d2236447c88dd1276238442488d7105a01dc232878b1fda439487c8e8d2212445408086f500aa0124061802927060b04866402983161e2c2b783d70dc2005c281850509be17a4132859d0a92120c32781570e321ed43d882a8800b00a404c839b0732000c00287b70c5a2a0a01ad3590c5207ac22c402981320e6c1cc8003000a1edc000862d0052440438f803512a900a62608028813300a498f839b0732000c00287b7000218b41c086070dea4104355894711be11ac26090da80534c7c1cd8399000600143db80010c5a0e0401480990c0e1bd43559041167a436a04cc399263e00a41cd8003000a1edc000862d0e3e25644aa88df12861aac33d904708d643fa01ac9430dc61aa2014c39b0732000c00287b7000200a437a8035000618b49568835128900d61cd83990006000400280290dea1edc316871f12aa250c35486e3221900a698f839b0732000c00287b7000218b41c0904121be19ec355894710aa026c24f8fe925e24382002d31f07360e64001862d072602648769045006a11b446b882d000a03d41c090d90dea09fc34d93b70942126486590f721de22540148fd121ea19f426b816d21a1026624f80048053115c06d400587320e4c002804d21d900161c98399208a001486880991fd60e6c00180010c5a03fc113400587360e6400183931fd600140009045005203fc067935921e1033e31680ce800b0e641c983fb000a43b47f5904500520e6c001800101fe18b426090f1019f068437190f2800b0e4c1cc90451fd60e6c001838121b21bd47388e75000218b403488d711c2045c42b8367001a04840028125286e03dc07e9404815f02bc81d402d8c4e00b2063c22d038502f641392ba816305e405e407d88960342016c619018d009624d8040801351d4333949a8007000c06b8fef00120b2c87580b121920b0401290ce8013035c7f78001005a441c03e911d0c5e033c82780ff0011033e06b8fef023202c6000802d027e441a03ec02d220e01f486480012b26) (ReplayFast.packedGroup 5 0x3c1fc83b30026006c2b7800307ae000403783bf005e0d4c00f803915962c3405694e10196025c070841b0e22059ca53402f998e33245108aff19862dbc0558079019608c47fd9017034a1bd40838037005e02ec0b740278026003c1eb840b0002012c0788827004e01146638aff198609a4490803f197d0116000835300722c341358921160a00fe2c180e0804f0004009800f07ae162c0134013818a0cf4007808b07ae102c000804101e256840728827002600fc6178c3f187202b404b804302ba04aa021c3d7187e30bc0568097187a2d5c02483f8807f004c007800300de102c02083ed018a0cf404580430ad600fc07888270002011434e8493026a14c400b40458026003c001806f081601041f680c5067a022c02189490ad5010e0078003002600fc037840b008203c4413800103a22524000840b008203c4413800f0006004c01f93ff045100fe131918a8027003c00583f10002003c1eb840b008203c441383ed018a0cf404584990ad6009c02880032572004c45985cf0451009e6178ae3187a30e461a82671241004e19e80c500a24ae406380eb08164b9c02084992936127ca4680610522078a007c40b067a0314000804b1e8e003c0098051093e009c03892b90285009e009800b011e102c335867100960cf41f680c500a2128410387d902fa080c23982e12799004e007840b009603c441380e52b420fb419e8f470dc2000401d80870ade30bc61e8c39068a24a44b182d91856004c12d80428027076c0f8803e801f102c02580f1104e039419e8f470dc20004a748045264e013498f8013004e003c029825b0b22078a029c001243e06249078aff161e2c2471480ad0cf209cc04b404b800a102a024cb7f2a5a5722021c0432a5a344a002c675000e0cf410380048057322c01c40058dd2010435b86b1018a0004250807b09361254024866b052e00ac01680290096038c1fa812d0a9a022412d93cd204a483c90a9221243647941ba82e9214618cc094827f012a0012025c07127320602024c03b0936008a023c04100f6003a022d4e90075010eae491de806309b4018809c80732c241a98c38806b000461c8ce106aa330a015c63b005611ca007c4950936003c2508022806700cc003800119a20d546194033800232f200ac01515fd00c60198058805b00cc0ec402b8066075a014c0330321008601980a4803f0d4c1aa8b0f000e33a200ec03301b100269b180090c51003e368949b017d001622a805528bd000e31f804507320e6c1c08393000653a400e8493092a003c024802d0052001404f801f0042062c2cb934b01aa175420b859f005648a441991ec8057)) (q (ReplayFast.packedGroup 4 0xd545bb400d800a001c0048035045a0a54000800d001e23cca2c400f80023afa006c00119562b946734009800a013c005800700ad000e002804f001601b410380c50006007434a8009056e55ca004c0a10009000e0028007009e002c01d822d0cba4c44001820100da0c8c06283f9265e0f1c00488290042003404094a711ea0b74ad6843c801b0314002804f001600ec1fc80070402523c10380a111ea07540194009800a001c027800b00760fe43df806d009e002c05088a118a655ca002c40b00020014066800d01e20fb407288270012005401c801115c62c3c58683e703c6004c00785cf012d004e0008ae307ce15bc2b88577160a2b2ca3e8b870ac6522c2838b070b9e088c04b4009881619c419e949b278213c424c8493092a002401d81e30e56005a008c00106a603ba006c40b002200640064011804a102a006c6e900ce102c06280410ade4a540668005040e0004358849b008e19ac2508297004600b4014800d002a004c00780970022006c059820e80370314108803c8023029c1b080b12572095c00880308027096c3ec8070801f000401c8c8b187e0004015801e801b16340f1400588160cf40078005001a3d1a002c40b067a004c00292da8027009c007840b00021fa407288270026010c61c4013804e102c41380e5100e) (q (ReplayFast.packedGroup 3 0x140038009006a004c008822d052a003c4bf8001009e002c100800d2b3e22841aa8c2b03fe1f2c6894013800200140038009006a0044001856f198a30ec6738815002632ac060893e802700140038001001200d4027825b000615bc1008cc5045a01b419180a3002a44b2006c005000e00240008011040208b400682ad002601cc05780158002001c11c826f010a314c0d440138022003400280090002013c12d80030ade004c8ef8001185e00140038009009e002c100959f1142025c689841f00bd004e0078005000e0044004803504ca0004027825b00060d544908cbf0b0200ca008c005009e001c0008b6f16ae) (ReplayFast.packedGroup 1 0x280010006163c0194001802200140038201009e000412d8009006a00340098817001e002c048949b2b9a11d408d8cbe8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33971 : (runProg 6 (evenMask 217) (s33971,get4 s33971 0) p33971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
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
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h24 h42 h84 h86 h88 h90 h96 h100 h102 h104 h110 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3260 127),Z6763,(R u1 Z3 1)⟩,⟨(R Z697 u46 46),(R Z4208 u84 84),(R Z7617 u104 104),(R Z697 u46 46)⟩,⟨Z1470,(R Z5131 u42 42),Z1470,Z1470⟩,⟨(R u49 Z2513 49),Z5992,(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3465,Z6965,(R Z166 u36 36)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4544 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1788 u36 36),(R (R Z5296 u42 42) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2717 49),Z6140,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z366,Z3697,(R Z7130 u104 104),Z366⟩,⟨(R u24 Z1087 24),(R Z4791 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5458 u96 96),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),Z6305,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3885,Z7263,(R u79 Z550 79)⟩,⟨(R u90 Z1316 90),Z4960,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u100 Z2270 100),(R Z5747 u96 96),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u116 Z3111 116),Z6566,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3293 127),Z6818,(R u65 Z30 65)⟩,⟨Z718,(R (R Z4271 u86 86) u96 96),(R Z7672 u104 104),Z718⟩,⟨Z1504,Z5179,Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6035,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3536,Z6992,(R u1 Z211 1)⟩,⟨Z937,(R Z4668 u42 42),Z937,Z937⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5325 u86 86),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2762,Z6184,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z420 1),Z3741,Z7176,(R u1 Z420 1)⟩,⟨Z1155,(R Z4855 u96 96),Z1155,Z1155⟩,⟨Z2128,(R Z5587 u96 96),Z2128,Z2128⟩,⟨(R (R Z2991 u26 26) u42 42),Z6416,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z588,(R Z4024 u42 42),Z7332,Z588⟩,⟨(R u90 Z1332 90),(R Z5006 u96 96),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2312,Z5830,Z2312,Z2312⟩,⟨(R u127 Z3162 127),Z6610,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,Z6888,(R u65 Z64 65)⟩,⟨(R u79 Z746 79),(R Z4326 u96 96),(R Z7713 u104 104),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5210 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),Z6072,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3593,(R Z7046 u104 104),(R Z271 u38 38)⟩,⟨(R u24 Z976 24),Z4724,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5368 u86 86) u96 96),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u63 Z2814 63),(R Z6208 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z459,Z3810,Z7201,Z459⟩,⟨(R u24 Z1190 24),Z4892,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u110 Z2179 110),(R Z5660 u96 96),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨Z3018,Z6470,Z3018,Z3018⟩⟩,⟨⟨Z611,Z4092,Z7424,Z611⟩,⟨Z1370,Z5044,Z1370,Z1370⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5855,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3208,Z6669,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R Z6910 u104 104),(R u65 Z116 65)⟩,⟨(R u15 Z763 15),Z4464,(R Z7753 u104 104),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5257 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6107,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3641,(R Z7100 u104 104),(R u15 Z320 15)⟩,⟨Z1065,Z4767,Z1065,Z1065⟩,⟨Z1984,(R Z5412 u86 86),Z1984,Z1984⟩,⟨Z2859,Z6248,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z499 90),Z3859,Z7238,(R u90 Z499 90)⟩,⟨(R Z1256 u26 26),(R Z4931 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2229,(R Z5727 u96 96),Z2229,Z2229⟩,⟨Z3074,Z6514,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z647 79),Z4140,Z7568,(R u79 Z647 79)⟩,⟨Z1403,(R Z5070 u84 84),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5935,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6724 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3265 63),(R Z6772 u104 104),(R u1 Z8 1)⟩,⟨Z705,(R (R Z4228 u42 42) u84 84),Z7633,Z705⟩,⟨Z1482,Z5137,Z1482,Z1482⟩,⟨(R u49 Z2520 49),(R Z6004 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3491,Z6971,(R u100 Z176 100)⟩,⟨Z864,(R Z4624 u42 42),Z864,Z864⟩,⟨(R u100 Z1798 100),(R Z5301 u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2731 113),Z6150,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z380,Z3716,Z7143,Z380⟩,⟨(R u24 Z1091 24),(R Z4795 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2096,(R Z5462 u96 96),Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6319,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3966,Z7270,(R u79 Z557 79)⟩,⟨(R u90 Z1320 90),Z4983,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u100 Z2276 100),(R Z5751 u96 96),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u116 Z3115 116),Z6572,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3316 u96 96),Z6827,(R u1 Z36 1)⟩,⟨(R u15 Z730 15),(R (R Z4288 u42 42) u86 86),Z7691,(R u15 Z730 15)⟩,⟨Z1514,(R (R Z5193 u84 84) u86 86),Z1514,Z1514⟩,⟨(R u113 Z2540 113),Z6042,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3557,Z6999,(R u65 Z225 65)⟩,⟨Z941,Z4680,Z941,Z941⟩,⟨(R Z1892 u38 38),(R Z5348 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2777 u38 38),Z6190,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3760,Z7183,(R u1 Z426 1)⟩,⟨(R Z1176 u88 88),(R Z4876 u42 42),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,(R Z5606 u96 96),Z2135,Z2135⟩,⟨(R u90 Z2998 90),Z6430,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z595,Z4038,Z7341,Z595⟩,⟨(R u90 Z1336 90),(R Z5011 u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u110 Z2326 110),(R Z5838 u42 42),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3166 127),Z6627,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3359,(R Z6894 u104 104),(R u65 Z69 65)⟩,⟨(R u79 Z750 79),(R Z4344 u42 42),Z7726,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5216 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6080,Z2594,Z2594⟩⟩,⟨⟨(R u102 Z277 102),Z3613,Z7052,(R u102 Z277 102)⟩,⟨Z984,(R Z4734 u84 84),Z984,Z984⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z5372 u86 86) u96 96),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u63 Z2824 63),Z6216,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3817,Z7218,(R Z481 u42 42)⟩,⟨(R u24 Z1194 24),(R Z4905 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2189,(R Z5691 u42 42),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z6486,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z615,Z4104,Z7435,Z615⟩,⟨Z1381,Z5049,Z1381,Z1381⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5859,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3214,Z6684,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3420,Z6916,(R u65 Z127 65)⟩,⟨(R u15 Z767 15),Z4492,Z7762,(R u15 Z767 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5263 u84 84) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u116 Z2678 116),Z6120,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3647,Z7116,(R u79 Z335 79)⟩,⟨(R Z1074 u86 86),(R Z4772 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2002,(R Z5416 u86 86),Z2002,Z2002⟩,⟨(R u116 Z2896 116),Z6260,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u90 Z505 90),Z3864,Z7242,(R u90 Z505 90)⟩,⟨(R u90 Z1262 90),(R Z4937 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2238,(R Z5731 u96 96),Z2238,Z2238⟩,⟨Z3087,Z6532,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),Z4168,Z7573,(R u79 Z659 79)⟩,⟨Z1413,(R Z5076 u86 86),Z1413,Z1413⟩,⟨Z2454,Z5959,Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z6735,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3269 63),Z6791,(R u65 Z19 65)⟩,⟨(R u110 Z710 110),(R Z4242 u84 84),Z7647,(R u110 Z710 110)⟩,⟨Z1494,(R Z5145 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z6012,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3498,Z6982,(R u100 Z185 100)⟩,⟨(R Z889 u26 26),Z4644,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1817,(R Z5310 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6164,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3726,Z7151,(R (R Z402 u88 88) u104 104)⟩,⟨Z1095,(R Z4802 u96 96),Z1095,Z1095⟩,⟨Z2110,(R Z5490 u42 42),Z2110,Z2110⟩,⟨Z2965,Z6342,Z2965,Z2965⟩⟩,⟨⟨Z569,(R Z3986 u86 86),Z7278,Z569⟩,⟨(R u90 Z1324 90),Z4989,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u100 Z2283 100),(R Z5819 u42 42),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u63 Z3126 63),Z6582,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,Z6837,(R u1 Z40 1)⟩,⟨(R u15 Z735 15),(R Z4298 u86 86),Z7697,(R u15 Z735 15)⟩,⟨(R Z1522 u26 26),(R (R Z5200 u84 84) u86 86),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2548 49),Z6056,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3572,Z7022,(R u65 Z233 65)⟩,⟨(R Z965 u84 84),Z4694,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1897,(R (R Z5352 u86 86) u96 96),Z1897,Z1897⟩,⟨(R u102 Z2782 102),Z6195,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,Z7190,(R u65 Z440 65)⟩,⟨Z1181,(R Z4883 u42 42),Z1181,Z1181⟩,⟨(R u110 Z2168 110),(R Z5637 u42 42),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u90 Z3004 90),Z6448,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z602,Z4052,Z7357,Z602⟩,⟨(R u90 Z1340 90),Z5034,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2339,(R Z5842 u42 42),Z2339,Z2339⟩,⟨Z3184,(R Z6636 u104 104),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z88,Z3373,Z6901,Z88⟩,⟨(R u79 Z754 79),Z4360,Z7735,(R u79 Z754 79)⟩,⟨Z1629,(R Z5221 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2609 49),Z6096,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3618,Z7071,(R u102 Z288 102)⟩,⟨Z1031,(R Z4744 u42 42),Z1031,Z1031⟩,⟨(R u102 Z1969 102),(R (R Z5400 u42 42) u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2840 127),Z6230,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3842,Z7225,(R (R Z485 u26 26) u42 42)⟩,⟨(R u24 Z1198 24),Z4915,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2197,Z5696,Z2197,Z2197⟩,⟨(R u127 Z3051 127),Z6494,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4108,Z7442,(R u15 Z619 15)⟩,⟨Z1390,Z5054,Z1390,Z1390⟩,⟨(R u110 Z2393 110),Z5869,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u110 Z3220 110),Z6710,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨Z139,Z3451,Z6937,Z139⟩,⟨(R u79 Z789 79),(R Z4524 u96 96),Z7790,(R u79 Z789 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R (R Z5267 u84 84) u96 96),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6125,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3663,Z7120,(R u79 Z344 79)⟩,⟨(R u24 Z1079 24),(R Z4778 u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2027 u104 104),(R Z5436 u42 42),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2917 49),(R Z6268 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3874,Z7248,(R u15 Z517 15)⟩,⟨(R u90 Z1268 90),(R (R Z4945 u42 42) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2248,(R (R Z5735 u42 42) u96 96),Z2248,Z2248⟩,⟨(R Z3095 u52 52),(R Z6544 u104 104),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z676,Z4184,Z7587,Z676⟩,⟨(R u90 Z1423 90),(R Z5083 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2478 u46 46),Z5964,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3252 127),Z6748,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3273 63),Z6812,(R u65 Z24 65)⟩,⟨Z714,(R Z4254 u86 86),Z7662,Z714⟩,⟨Z1499,Z5170,Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6028,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3517,Z6986,(R u1 Z200 1)⟩,⟨Z923,(R Z4656 u42 42),Z923,Z923⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5316 u86 86) u96 96),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2750,Z6172,Z2750,Z2750⟩⟩,⟨⟨Z406,Z3733,Z7161,Z406⟩,⟨(R u24 Z1135 24),Z4848,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2119,Z5495,Z2119,Z2119⟩,⟨(R Z2987 u26 26),Z6404,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z580,(R Z4006 u96 96),Z7286,Z580⟩,⟨(R u90 Z1328 90),Z4998,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2287,Z5825,Z2287,Z2287⟩,⟨(R u63 Z3140 63),Z6599,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3326,(R Z6867 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z742 79),(R Z4308 u86 86),Z7704,(R u79 Z742 79)⟩,⟨Z1536,(R (R Z5204 u84 84) u86 86),Z1536,Z1536⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6063,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z247,Z3582,Z7040,Z247⟩,⟨(R u24 Z971 24),Z4708,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1905 102),(R Z5362 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),Z6202,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3787,Z7194,(R u65 Z449 65)⟩,⟨(R u24 Z1186 24),(R Z4888 u42 42),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u110 Z2173 110),Z5643,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3008,Z6456,Z3008,Z3008⟩⟩,⟨⟨Z607,Z4064,Z7391,Z607⟩,⟨Z1362,(R Z5040 u42 42),Z1362,Z1362⟩,⟨(R u110 (R u102 Z2379 102) 110),(R Z5849 u42 42),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R Z3198 u46 46),Z6655,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3395,Z6906,(R u1 Z101 1)⟩,⟨(R u15 Z759 15),Z4440,Z7742,(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5247 u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6102,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3633,Z7096,(R u15 Z308 15)⟩,⟨Z1046,(R Z4752 u86 86),Z1046,Z1046⟩,⟨Z1978,(R Z5405 u86 86),Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z6236,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u90 Z495 90),Z3848,(R Z7231 u104 104),(R u90 Z495 90)⟩,⟨(R u24 Z1202 24),(R Z4922 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2211,Z5704,Z2211,Z2211⟩,⟨(R u127 Z3062 127),Z6502,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4120,(R Z7472 u104 104),(R u15 Z631 15)⟩,⟨Z1399,(R Z5061 u84 84),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5906,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z6714,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z158,Z3458,Z6959,Z158⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4536 u96 96),(R Z7832 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,(R Z5289 u84 84),Z1783,Z1783⟩,⟨Z2700,Z6130,Z2700,Z2700⟩⟩,⟨⟨(R u24 Z356 24),Z3690,Z7126,(R u24 Z356 24)⟩,⟨Z1083,(R Z4783 u84 84),Z1083,Z1083⟩,⟨Z2039,(R Z5447 u42 42),Z2039,Z2039⟩,⟨(R u49 Z2930 49),Z6288,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3880,Z7255,(R u79 Z539 79)⟩,⟨Z1277,(R Z4950 u86 86),Z1277,Z1277⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5739 u96 96),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u116 Z3105 116),Z6552,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z688,(R (R Z4191 u84 84) u86 86),Z7596,Z688⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5091 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2509 49),Z5982,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),Z6754,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3261 127),Z6767,(R u1 Z4 1)⟩,⟨Z702,(R (R Z4210 u84 84) u96 96),Z7625,Z702⟩,⟨Z1471,Z5134,Z1471,Z1471⟩,⟨(R u49 Z2514 49),Z5996,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3467,Z6966,(R Z167 u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4548 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u36 36),(R (R Z5297 u42 42) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6143 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3703,Z7131,(R u24 Z369 24)⟩,⟨(R u24 Z1088 24),(R (R Z4792 u42 42) u86 86),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5459 u96 96),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),Z6306,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3886,Z7264,(R u79 Z551 79)⟩,⟨(R u90 Z1317 90),Z4962,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2272,(R Z5748 u96 96),Z2272,Z2272⟩,⟨(R u116 Z3112 116),Z6567,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3295 127),Z6819,(R u65 Z32 65)⟩,⟨(R u15 Z726 15),(R (R Z4272 u86 86) u96 96),Z7680,(R u15 Z726 15)⟩,⟨Z1508,Z5181,Z1508,Z1508⟩,⟨(R u113 Z2536 113),Z6036,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3551,(R Z6994 u104 104),(R u1 Z213 1)⟩,⟨Z938,(R Z4672 u42 42),Z938,Z938⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5326 u86 86),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2768,Z6186,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z421 1),Z3756,Z7177,(R u1 Z421 1)⟩,⟨Z1167,(R Z4856 u96 96),Z1167,Z1167⟩,⟨Z2130,(R Z5591 u42 42),Z2130,Z2130⟩,⟨Z2992,Z6420,Z2992,Z2992⟩⟩,⟨⟨Z590,Z4028,Z7333,Z590⟩,⟨(R u90 Z1333 90),(R Z5008 u96 96),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2316 u46 46),Z5832,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3163 127),Z6611,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3353,Z6889,(R u65 Z66 65)⟩,⟨(R u79 Z747 79),(R Z4328 u96 96),(R Z7716 u104 104),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5211 u84 84) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2574 113),(R Z6076 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3595,Z7047,(R Z272 u38 38)⟩,⟨Z978,Z4728,Z978,Z978⟩,⟨(R u102 Z1956 102),(R (R Z5369 u86 86) u96 96),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2815 63),Z6210,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z460,Z3813,Z7215,Z460⟩,⟨(R u24 Z1191 24),Z4894,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u110 Z2180 110),(R Z5661 u96 96),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u63 Z3024 63),Z6472,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z612,(R Z4096 u42 42),Z7429,Z612⟩,⟨Z1371,Z5045,Z1371,Z1371⟩,⟨(R u110 (R u102 Z2385 102) 110),Z5856,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u110 Z3211 110),Z6670,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,Z6911,(R u65 Z117 65)⟩,⟨(R u15 Z764 15),Z4468,Z7754,(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5260 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6108,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3642,Z7102,(R u79 Z328 79)⟩,⟨(R Z1070 u86 86),(R (R Z4768 u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1989,(R Z5413 u86 86),Z1989,Z1989⟩,⟨(R u24 Z2875 24),Z6250,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u90 Z501 90),Z3860,Z7239,(R u90 Z501 90)⟩,⟨(R Z1257 u26 26),(R Z4933 u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2230,(R Z5728 u96 96),Z2230,Z2230⟩,⟨Z3075,Z6516,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z656 79),(R Z4148 u96 96),Z7569,(R u79 Z656 79)⟩,⟨Z1404,(R Z5072 u84 84),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5947,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),Z6726,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3266 63),Z6774,(R u1 Z9 1)⟩,⟨(R u110 Z706 110),(R Z4232 u84 84),(R Z7636 u104 104),(R u110 Z706 110)⟩,⟨Z1490,(R Z5140 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6007,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z3493,(R Z6975 u104 104),Z178⟩,⟨(R Z885 u26 26),Z4628,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1799 100),(R Z5304 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2732 113),Z6152,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z390,Z3719,Z7144,Z390⟩,⟨(R u24 Z1092 24),(R Z4796 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2104 u42 42),(R Z5463 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2956 113),Z6326,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z565,Z3976,(R Z7273 u104 104),Z565⟩,⟨(R u90 Z1321 90),(R Z4984 u42 42),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u100 Z2277 100),(R Z5752 u96 96),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u116 Z3117 116),(R Z6576 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,Z6829,(R u1 Z37 1)⟩,⟨(R u15 Z731 15),(R Z4290 u86 86),Z7692,(R u15 Z731 15)⟩,⟨Z1515,(R (R Z5195 u84 84) u86 86),Z1515,Z1515⟩,⟨Z2541,Z6044,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z226 65),Z3559,Z7000,(R u65 Z226 65)⟩,⟨Z960,Z4684,Z960,Z960⟩,⟨(R Z1893 u38 38),(R Z5349 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2778 u38 38),Z6191,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z429,Z3761,Z7186,Z429⟩,⟨(R Z1177 u88 88),Z4877,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 Z2163 110),(R Z5632 u42 42),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u90 Z3001 90),Z6432,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z599,Z4040,(R Z7346 u104 104),Z599⟩,⟨(R u90 Z1337 90),(R Z5029 u42 42),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u110 Z2328 110),(R Z5839 u42 42),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3175,Z6628,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3365,Z6896,(R u65 Z70 65)⟩,⟨(R u79 Z751 79),Z4348,Z7732,(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5218 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2606 49),Z6082,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3614,Z7057,(R u102 Z282 102)⟩,⟨(R u24 Z987 24),(R Z4735 u86 86),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1960 102),(R Z5396 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2826 63),Z6226,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3823,(R Z7220 u104 104),(R (R Z482 u26 26) u42 42)⟩,⟨(R u24 Z1195 24),Z4908,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2191,(R Z5692 u42 42),Z2191,Z2191⟩,⟨(R u127 Z3045 127),Z6488,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z616,Z4105,Z7436,Z616⟩,⟨Z1382,Z5051,Z1382,Z1382⟩,⟨(R u110 Z2390 110),Z5860,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u110 Z3217 110),Z6686,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3432,Z6921,(R u65 Z128 65)⟩,⟨(R u15 Z768 15),Z4500,Z7768,(R u15 Z768 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5264 u84 84) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6122,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3649,Z7117,(R u79 Z340 79)⟩,⟨Z1075,(R (R Z4773 u84 84) u96 96),Z1075,Z1075⟩,⟨Z2016,(R Z5417 u86 86),Z2016,Z2016⟩,⟨(R (R Z2909 u88 88) u104 104),Z6262,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z507,Z3866,Z7243,Z507⟩,⟨(R u90 Z1264 90),(R Z4939 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2240,(R (R Z5732 u42 42) u96 96),Z2240,Z2240⟩,⟨(R Z3092 u52 52),Z6536,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z660 79),Z4172,Z7577,(R u79 Z660 79)⟩,⟨Z1414,(R (R Z5077 u86 86) u96 96),Z1414,Z1414⟩,⟨Z2471,Z5960,Z2471,Z2471⟩,⟨(R u127 Z3249 127),Z6737,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3270 63),Z6807,(R u65 Z20 65)⟩,⟨Z711,(R Z4244 u84 84),Z7650,Z711⟩,⟨Z1495,(R Z5146 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6023,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3500,Z6983,(R Z188 u84 84)⟩,⟨(R (R Z913 u84 84) u86 86),Z4648,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5311 u84 84),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2743 113),Z6167,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3729,(R Z7153 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1096,Z4810,Z1096,Z1096⟩,⟨Z2112,(R Z5491 u42 42),Z2112,Z2112⟩,⟨Z2966,Z6344,Z2966,Z2966⟩⟩,⟨⟨Z576,(R Z3988 u86 86),Z7281,Z576⟩,⟨(R u90 Z1325 90),(R Z4991 u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2284,(R Z5821 u42 42),Z2284,Z2284⟩,⟨(R u63 Z3127 63),Z6584,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,Z6838,(R u1 Z41 1)⟩,⟨(R u15 Z737 15),(R Z4300 u86 86),(R Z7698 u104 104),(R u15 Z737 15)⟩,⟨(R Z1525 u26 26),(R (R (R Z5201 u42 42) u84 84) u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2549 49),Z6057,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3575,Z7029,(R u65 Z237 65)⟩,⟨(R Z966 u84 84),Z4696,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1899 102),(R (R Z5356 u42 42) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),Z6196,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,Z7191,(R u65 Z441 65)⟩,⟨(R u24 Z1183 24),(R Z4885 u42 42),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u110 Z2169 110),Z5638,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3005,Z6450,Z3005,Z3005⟩⟩,⟨⟨Z604,(R Z4056 u84 84),(R Z7378 u104 104),Z604⟩,⟨Z1341,(R Z5036 u42 42),Z1341,Z1341⟩,⟨Z2347,(R Z5843 u42 42),Z2347,Z2347⟩,⟨Z3188,(R Z6648 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3376,Z6902,(R u1 Z91 1)⟩,⟨(R u79 Z755 79),Z4364,Z7736,(R u79 Z755 79)⟩,⟨Z1659,(R (R Z5236 u84 84) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z6098,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3619,Z7077,(R u102 Z291 102)⟩,⟨Z1032,Z4748,Z1032,Z1032⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R Z5401 u42 42) u86 86),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u127 Z2841 127),Z6231,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z486,Z3843,Z7226,Z486⟩,⟨(R u24 Z1199 24),Z4917,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2198,Z5698,Z2198,Z2198⟩,⟨(R u127 Z3056 127),Z6496,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4112,Z7443,(R u15 Z620 15)⟩,⟨Z1392,Z5056,Z1392,Z1392⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5871,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3221,Z6711,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z141,Z3452,Z6940,Z141⟩,⟨(R u79 Z791 79),(R (R Z4526 u42 42) u96 96),(R Z7802 u104 104),(R u79 Z791 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5285 u42 42) u84 84),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6126,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3680,(R Z7121 u104 104),(R u79 Z346 79)⟩,⟨(R u24 Z1080 24),(R Z4780 u84 84),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2028 u104 104),Z5439,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),Z6272,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3875,(R Z7250 u104 104),(R u15 Z518 15)⟩,⟨(R u90 Z1271 90),(R Z4946 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2249,(R (R Z5736 u42 42) u96 96),Z2249,Z2249⟩,⟨(R Z3096 u52 52),Z6545,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z679,Z4188,Z7588,Z679⟩,⟨(R u90 Z1424 90),(R Z5084 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2479,Z5966,Z2479,Z2479⟩,⟨(R u127 Z3253 127),Z6749,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3274 63),Z6813,(R u65 Z25 65)⟩,⟨(R u110 Z715 110),(R Z4256 u86 86),(R Z7667 u104 104),(R u110 Z715 110)⟩,⟨Z1500,(R Z5176 u42 42),Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6030,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3521,Z6987,(R u1 Z201 1)⟩,⟨Z925,(R Z4658 u42 42),Z925,Z925⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5320 u42 42) u86 86),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2753,Z6174,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z408 1),Z3735,Z7165,(R u1 Z408 1)⟩,⟨(R u24 Z1136 24),(R Z4851 u96 96),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2121,Z5497,Z2121,Z2121⟩,⟨(R (R Z2988 u26 26) u42 42),Z6408,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z581,(R Z4008 u96 96),Z7292,Z581⟩,⟨(R u90 Z1329 90),Z5000,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u100 Z2288 100),Z5826,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3151 127),Z6600,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R Z6868 u104 104),(R u1 Z45 1)⟩,⟨(R u79 Z743 79),(R Z4310 u86 86),Z7706,(R u79 Z743 79)⟩,⟨(R u90 Z1545 90),(R (R Z5205 u84 84) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6064,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z249,Z3585,Z7041,Z249⟩,⟨Z972,Z4712,Z972,Z972⟩,⟨(R u102 Z1907 102),(R (R Z5365 u86 86) u96 96),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2796 102),Z6203,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3791,(R Z7195 u104 104),(R u65 Z450 65)⟩,⟨(R u24 Z1187 24),Z4889,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u110 Z2174 110),(R Z5655 u96 96),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u90 Z3009 90),Z6460,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z608,Z4072,Z7412,Z608⟩,⟨Z1364,(R Z5041 u42 42),Z1364,Z1364⟩,⟨(R u110 Z2380 110),(R Z5852 u42 42),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R Z3200 u46 46),Z6656,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3403,Z6907,(R u1 Z102 1)⟩,⟨(R u15 Z760 15),(R Z4444 u42 42),Z7743,(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5251 u42 42) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6103,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3635,Z7097,(R u15 Z309 15)⟩,⟨Z1048,Z4756,Z1048,Z1048⟩,⟨Z1980,(R Z5406 u86 86),Z1980,Z1980⟩,⟨(R u127 Z2850 127),Z6242,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z496,Z3849,Z7233,Z496⟩,⟨(R u24 Z1206 24),(R Z4924 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2212,Z5707,Z2212,Z2212⟩,⟨(R u127 Z3063 127),(R Z6507 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4124 u84 84),Z7481,(R u15 Z634 15)⟩,⟨Z1400,(R (R Z5062 u84 84) u96 96),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5914,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z6719,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3460,Z6960,(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4538 u96 96),Z7836,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1784,(R (R Z5292 u42 42) u84 84),Z1784,Z1784⟩,⟨(R u49 Z2706 49),Z6132,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z360,Z3691,Z7127,Z360⟩,⟨Z1084,(R Z4784 u86 86),Z1084,Z1084⟩,⟨Z2040,Z5450,Z2040,Z2040⟩,⟨(R u49 Z2932 49),Z6290,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3881,Z7257,(R u79 Z543 79)⟩,⟨Z1280,(R Z4951 u86 86),Z1280,Z1280⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5740 u96 96),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u116 Z3106 116),Z6562,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4192 u84 84) u86 86),Z7604,(R Z694 u46 46)⟩,⟨Z1447,(R Z5095 u42 42),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z5984,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z6757 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3263 127),Z6768,(R u1 Z5 1)⟩,⟨Z703,(R (R Z4212 u84 84) u96 96),Z7626,Z703⟩,⟨Z1478,Z5135,Z1478,Z1478⟩,⟨(R u49 Z2515 49),Z5999,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z172,Z3488,Z6969,Z172⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4550 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1796 100),(R Z5299 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2724,(R Z6144 u104 104),Z2724,Z2724⟩⟩,⟨⟨(R u24 Z372 24),Z3704,Z7135,(R u24 Z372 24)⟩,⟨(R u24 Z1089 24),(R Z4793 u86 86),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5460 u96 96),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),Z6310,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),(R Z3946 u42 42),Z7266,(R u79 Z555 79)⟩,⟨(R u90 Z1318 90),Z4964,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u100 Z2273 100),(R Z5749 u96 96),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3113,Z6568,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3296 127),(R Z6822 u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z727 15),(R Z4284 u86 86),Z7688,(R u15 Z727 15)⟩,⟨Z1509,Z5189,Z1509,Z1509⟩,⟨(R u113 Z2537 113),Z6038,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z218,Z3553,Z6995,Z218⟩,⟨Z939,Z4676,Z939,Z939⟩,⟨Z1871,(R (R Z5341 u86 86) u96 96),Z1871,Z1871⟩,⟨Z2775,Z6188,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z423 1),Z3758,Z7178,(R u1 Z423 1)⟩,⟨Z1168,(R Z4857 u96 96),Z1168,Z1168⟩,⟨Z2131,(R (R Z5601 u42 42) u96 96),Z2131,Z2131⟩,⟨Z2994,(R Z6424 u104 104),Z2994,Z2994⟩⟩,⟨⟨Z591,Z4032,(R Z7336 u104 104),Z591⟩,⟨(R u90 Z1334 90),(R Z5009 u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2318 u46 46),Z5833,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3164 127),Z6612,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3355,Z6890,(R u65 Z67 65)⟩,⟨(R u79 Z748 79),Z4340,Z7721,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5214 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z6078,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3596,Z7048,(R Z273 u38 38)⟩,⟨(R u24 Z981 24),Z4732,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1957 102),(R (R Z5370 u86 86) u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2820 63),Z6212,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z470,Z3814,Z7216,Z470⟩,⟨(R u24 Z1192 24),Z4899,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u110 Z2181 110),(R Z5662 u96 96),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u63 Z3025 63),Z6474,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z613,Z4098,Z7432,Z613⟩,⟨Z1375,Z5046,Z1375,Z1375⟩,⟨(R u110 Z2387 110),Z5857,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨Z3212,Z6672,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,Z6912,(R u65 Z118 65)⟩,⟨(R u15 Z765 15),(R Z4472 u96 96),Z7758,(R u15 Z765 15)⟩,⟨Z1712,(R (R (R Z5261 u42 42) u84 84) u96 96),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6110,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3644,Z7105,(R u79 Z331 79)⟩,⟨(R Z1071 u86 86),(R Z4769 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1990,(R Z5414 u86 86),Z1990,Z1990⟩,⟨(R Z2880 u52 52),Z6254,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u90 Z502 90),Z3861,Z7240,(R u90 Z502 90)⟩,⟨(R Z1259 u26 26),(R Z4934 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2236,(R Z5729 u96 96),Z2236,Z2236⟩,⟨Z3083,Z6526,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z657 79),Z4160,(R Z7571 u104 104),(R u79 Z657 79)⟩,⟨Z1411,(R Z5073 u86 86),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5955,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),Z6729,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3267 63),Z6777,(R u1 Z12 1)⟩,⟨(R u110 Z707 110),(R Z4236 u84 84),Z7641,(R u110 Z707 110)⟩,⟨Z1491,(R (R Z5141 u42 42) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6008,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3495,Z6977,(R u100 Z180 100)⟩,⟨Z887,Z4636,Z887,Z887⟩,⟨(R u100 Z1800 100),(R Z5307 u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2733 113),Z6161,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3722,(R Z7145 u104 104),(R Z400 u88 88)⟩,⟨Z1093,(R Z4797 u86 86),Z1093,Z1093⟩,⟨(R Z2107 u42 42),Z5484,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2958 113),Z6328,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z567,Z3980,(R Z7276 u104 104),Z567⟩,⟨(R u90 Z1322 90),Z4985,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u100 Z2279 100),(R Z5817 u42 42),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3120,Z6579,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R Z6832 u104 104),(R u1 Z38 1)⟩,⟨(R u15 Z732 15),(R Z4292 u86 86),Z7695,(R u15 Z732 15)⟩,⟨Z1516,(R (R Z5196 u84 84) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z6052,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3560,(R Z7017 u104 104),(R u65 Z227 65)⟩,⟨Z961,Z4688,Z961,Z961⟩,⟨(R Z1894 u38 38),(R Z5350 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2779 u38 38),Z6192,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z7187,(R u65 Z434 65)⟩,⟨(R Z1179 u88 88),Z4879,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2166,(R Z5635 u42 42),Z2166,Z2166⟩,⟨Z3002,Z6444,Z3002,Z3002⟩⟩,⟨⟨Z600,Z4044,Z7348,Z600⟩,⟨(R u90 Z1338 90),Z5030,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u110 Z2329 110),(R Z5840 u42 42),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3177,(R Z6632 u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3370,Z6899,(R u65 Z71 65)⟩,⟨(R u79 Z752 79),Z4354,Z7733,(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5219 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2607 49),Z6084,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z284,Z3615,Z7066,Z284⟩,⟨Z1023,Z4738,Z1023,Z1023⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z5397 u42 42) u86 86),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u127 Z2834 127),Z6227,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3829,Z7221,(R (R Z483 u26 26) u42 42)⟩,⟨(R u24 Z1196 24),Z4909,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2192,Z5693,Z2192,Z2192⟩,⟨(R u127 Z3049 127),Z6490,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z617,Z4106,(R Z7437 u104 104),Z617⟩,⟨Z1388,Z5052,Z1388,Z1388⟩,⟨(R u110 (R u102 Z2391 102) 110),Z5862,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨Z3218,Z6687,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,Z6930,(R u65 Z129 65)⟩,⟨(R u79 Z785 79),Z4504,(R Z7777 u104 104),(R u79 Z785 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5265 u84 84) u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6123,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3651,Z7118,(R u79 Z341 79)⟩,⟨(R u24 Z1077 24),(R Z4776 u84 84),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2024 u104 104),Z5431,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z6264,Z2912,Z2912⟩⟩,⟨⟨Z512,Z3868,Z7246,Z512⟩,⟨(R u90 Z1265 90),(R Z4940 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2241,(R (R Z5733 u42 42) u96 96),Z2241,Z2241⟩,⟨(R Z3093 u52 52),Z6539,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z669,Z4176,Z7582,Z669⟩,⟨(R Z1415 u26 26),(R (R Z5081 u42 42) u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2475 u46 46),Z5962,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u127 Z3250 127),Z6746,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3271 63),Z6809,(R u65 Z21 65)⟩,⟨(R u110 Z712 110),(R Z4248 u84 84),(R Z7653 u104 104),(R u110 Z712 110)⟩,⟨Z1496,(R Z5147 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6024,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z194,Z3505,Z6984,Z194⟩,⟨Z917,(R Z4652 u42 42),Z917,Z917⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5314 u86 86),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u113 Z2744 113),Z6168,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3730,(R Z7156 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1129,(R Z4827 u96 96),Z1129,Z1129⟩,⟨Z2113,(R Z5493 u42 42),Z2113,Z2113⟩,⟨Z2976,Z6346,Z2976,Z2976⟩⟩,⟨⟨Z577,Z3992,Z7282,Z577⟩,⟨(R u90 Z1326 90),(R Z4995 u42 42),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u100 Z2285 100),Z5823,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u63 Z3128 63),Z6595,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3324,Z6847,(R u1 Z42 1)⟩,⟨(R u15 Z739 15),(R Z4304 u86 86),Z7699,(R u15 Z739 15)⟩,⟨(R u90 Z1532 90),(R (R Z5202 u84 84) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2550 49),Z6058,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3578,Z7036,(R u65 Z238 65)⟩,⟨(R Z967 u84 84),Z4700,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1900 102),(R Z5360 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,Z6198,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z446 65),Z3769,Z7192,(R u65 Z446 65)⟩,⟨(R u24 Z1184 24),(R Z4886 u42 42),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2171,Z5639,Z2171,Z2171⟩,⟨(R u90 Z3006 90),Z6452,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z605,(R Z4058 u86 86),(R Z7381 u104 104),Z605⟩,⟨Z1343,(R Z5038 u42 42),Z1343,Z1343⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z5847 u42 42),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3190,(R Z6652 u104 104),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,Z6904,(R u1 Z92 1)⟩,⟨(R u79 Z757 79),Z4368,Z7740,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2619 u52 52),Z6099,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z294 u86 86),Z3620,Z7080,(R Z294 u86 86)⟩,⟨Z1044,Z4749,Z1044,Z1044⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5402 u42 42) u86 86),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2846 127),Z6232,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u90 Z488 90),Z3845,Z7227,(R u90 Z488 90)⟩,⟨(R u24 Z1200 24),Z4920,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2203,Z5700,Z2203,Z2203⟩,⟨(R u127 Z3057 127),Z6497,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4113,Z7448,(R u15 Z621 15)⟩,⟨Z1393,(R (R Z5057 u84 84) u86 86),Z1393,Z1393⟩,⟨(R u110 Z2397 110),Z5874,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u110 Z3222 110),Z6712,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨Z146,Z3454,Z6941,Z146⟩,⟨(R u79 Z793 79),(R (R Z4528 u42 42) u96 96),Z7811,(R u79 Z793 79)⟩,⟨Z1765,(R Z5286 u84 84),Z1765,Z1765⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6127,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨Z353,Z3684,Z7122,Z353⟩,⟨Z1081,(R Z4781 u84 84),Z1081,Z1081⟩,⟨Z2029,Z5442,Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6276,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3878,Z7251,(R u15 Z519 15)⟩,⟨Z1273,(R Z4948 u86 86),Z1273,Z1273⟩,⟨Z2252,(R (R Z5737 u42 42) u96 96),Z2252,Z2252⟩,⟨(R Z3097 u52 52),Z6548,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z682,(R (R Z4189 u84 84) u86 86),Z7591,Z682⟩,⟨Z1430,(R Z5085 u86 86),Z1430,Z1430⟩,⟨(R u110 Z2493 110),Z5968,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u127 Z3254 127),Z6752,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3291 127),Z6816,(R u65 Z27 65)⟩,⟨(R u110 Z716 110),(R Z4262 u86 86),(R Z7668 u104 104),(R u110 Z716 110)⟩,⟨Z1502,(R Z5177 u42 42),Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z6032,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3522,Z6990,(R u1 Z206 1)⟩,⟨Z926,(R Z4660 u42 42),Z926,Z926⟩,⟨(R u100 Z1859 100),(R Z5323 u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2755,Z6176,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z414 1),Z3737,Z7172,(R u1 Z414 1)⟩,⟨Z1141,(R (R Z4852 u42 42) u96 96),Z1141,Z1141⟩,⟨Z2122,Z5504,Z2122,Z2122⟩,⟨(R (R Z2989 u26 26) u42 42),Z6410,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z585,Z4017,Z7296,Z585⟩,⟨(R u90 Z1330 90),Z5001,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2291,Z5827,Z2291,Z2291⟩,⟨(R u127 Z3152 127),(R Z6604 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,Z6876,(R u65 Z62 65)⟩,⟨(R u79 Z744 79),(R Z4312 u86 86),Z7710,(R u79 Z744 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5206 u84 84) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6068,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z261,Z3589,Z7042,Z261⟩,⟨Z973,Z4716,Z973,Z973⟩,⟨Z1911,(R (R (R Z5366 u42 42) u86 86) u96 96),Z1911,Z1911⟩,⟨(R Z2801 u86 86),Z6204,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3792,Z7197,(R u65 Z452 65)⟩,⟨(R u24 Z1188 24),Z4890,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u110 Z2175 110),(R (R Z5656 u42 42) u96 96),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u90 Z3010 90),Z6464,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z609,(R Z4078 u96 96),Z7422,Z609⟩,⟨Z1366,Z5042,Z1366,Z1366⟩,⟨(R u110 Z2381 110),Z5853,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R Z3201 u46 46),Z6667,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3405,Z6908,(R u1 Z104 1)⟩,⟨(R u15 Z761 15),Z4456,(R Z7749 u104 104),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6104,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3637,Z7098,(R u15 Z315 15)⟩,⟨Z1063,(R Z4757 u96 96),Z1063,Z1063⟩,⟨Z1981,(R Z5407 u86 86),Z1981,Z1981⟩,⟨(R u127 Z2852 127),Z6244,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3854,Z7236,(R u90 Z497 90)⟩,⟨Z1235,(R (R Z4926 u84 84) u96 96),Z1235,Z1235⟩,⟨Z2214,(R (R Z5725 u42 42) u96 96),Z2214,Z2214⟩,⟨Z3068,Z6510,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),(R Z4126 u86 86),Z7482,(R u79 Z645 79)⟩,⟨Z1401,(R (R Z5066 u42 42) u84 84),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5915,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z6720,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3462,Z6961,(R Z164 u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4540 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),(R (R Z5294 u42 42) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2707 49),Z6135,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z364,Z3694,Z7128,Z364⟩,⟨Z1085,(R Z4786 u86 86),Z1085,Z1085⟩,⟨Z2050,(R Z5456 u96 96),Z2050,Z2050⟩,⟨(R u113 Z2940 113),Z6292,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3882,Z7259,(R u79 Z544 79)⟩,⟨Z1287,Z4953,Z1287,Z1287⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5741 u96 96),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u116 Z3108 116),Z6563,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4194 u84 84),Z7611,(R Z695 u46 46)⟩,⟨Z1452,(R Z5120 u42 42),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z5988,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),Z6759,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3264,Z6769,(R u1 Z6 1)⟩,⟨(R u110 Z704 110),(R Z4224 u84 84),Z7632,(R u110 Z704 110)⟩,⟨Z1481,Z5136,Z1481,Z1481⟩,⟨(R u49 Z2518 49),Z6000,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3489,Z6970,(R u100 Z174 100)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4552 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1797 100),(R Z5300 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2727 113),Z6148,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z375,Z3706,Z7136,Z375⟩,⟨(R u24 Z1090 24),(R Z4794 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2083,(R Z5461 u96 96),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6312,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3958,Z7267,(R u79 Z556 79)⟩,⟨(R u90 Z1319 90),(R Z4980 u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2275,(R Z5750 u96 96),Z2275,Z2275⟩,⟨(R u116 Z3114 116),Z6571,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3298 127),Z6824,Z35⟩,⟨(R u15 Z729 15),(R (R Z4286 u42 42) u86 86),(R Z7690 u104 104),(R u15 Z729 15)⟩,⟨Z1510,Z5192,Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6040,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3555,Z6996,(R u65 Z221 65)⟩,⟨Z940,Z4678,Z940,Z940⟩,⟨Z1886,(R (R Z5345 u42 42) u86 86),Z1886,Z1886⟩,⟨(R Z2776 u38 38),Z6189,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z424 1),Z3759,(R Z7181 u104 104),(R u1 Z424 1)⟩,⟨Z1174,(R Z4858 u96 96),Z1174,Z1174⟩,⟨Z2134,(R Z5605 u96 96),Z2134,Z2134⟩,⟨(R u90 Z2995 90),Z6428,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z593,Z4036,Z7338,Z593⟩,⟨(R u90 Z1335 90),(R Z5010 u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2319 u46 46),Z5837,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3165 127),Z6623,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3357,Z6893,(R u65 Z68 65)⟩,⟨(R u79 Z749 79),(R Z4343 u42 42),Z7725,(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5215 u42 42) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),Z6079,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z275,Z3602,Z7051,Z275⟩,⟨(R u24 Z982 24),Z4733,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z5371 u86 86) u96 96),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u63 Z2823 63),Z6214,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3816,Z7217,(R Z480 u26 26)⟩,⟨(R u24 Z1193 24),Z4901,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2186,(R Z5689 u42 42),Z2186,Z2186⟩,⟨(R u63 Z3036 63),Z6476,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z614,Z4100,Z7434,Z614⟩,⟨Z1376,Z5047,Z1376,Z1376⟩,⟨(R u110 (R u102 Z2388 102) 110),Z5858,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u110 Z3213 110),Z6682,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3418,Z6915,(R u65 Z126 65)⟩,⟨(R u15 Z766 15),(R Z4488 u42 42),Z7761,(R u15 Z766 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5262 u84 84) u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z6119,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3645,Z7106,(R u79 Z334 79)⟩,⟨(R Z1072 u86 86),(R Z4771 u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2001,(R Z5415 u86 86),Z2001,Z2001⟩,⟨(R u116 Z2886 116),Z6256,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u90 Z504 90),Z3863,(R Z7241 u104 104),(R u90 Z504 90)⟩,⟨(R Z1260 u26 26),(R Z4935 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2237,(R Z5730 u96 96),Z2237,Z2237⟩,⟨Z3084,Z6530,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z658 79),(R Z4164 u42 42),Z7572,(R u79 Z658 79)⟩,⟨Z1412,(R Z5075 u86 86),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5956,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z6731,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3268 63),Z6782,(R u1 Z18 1)⟩,⟨Z708,(R Z4240 u84 84),(R Z7645 u104 104),Z708⟩,⟨Z1493,(R Z5144 u96 96),Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z6010,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3496,Z6980,(R u100 Z182 100)⟩,⟨(R Z888 u26 26),Z4640,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1808,(R Z5308 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z6163,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3724,Z7150,(R Z401 u104 104)⟩,⟨Z1094,(R Z4798 u86 86),Z1094,Z1094⟩,⟨(R Z2108 u42 42),(R Z5489 u42 42),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2961,Z6330,Z2961,Z2961⟩⟩,⟨⟨Z568,(R Z3984 u84 84),(R Z7277 u104 104),Z568⟩,⟨(R u90 Z1323 90),Z4987,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u100 Z2282 100),(R Z5818 u42 42),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3124,Z6580,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z6834,(R u1 Z39 1)⟩,⟨(R u15 Z734 15),(R Z4296 u86 86),Z7696,(R u15 Z734 15)⟩,⟨Z1520,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2547 49),Z6054,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3561,(R Z7020 u104 104),(R u65 Z232 65)⟩,⟨(R Z964 u84 84),Z4692,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1896 u38 38),(R Z5351 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,Z6194,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z437 65),Z3763,Z7189,(R u65 Z437 65)⟩,⟨(R Z1180 u88 88),Z4881,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 Z2167 110),(R Z5636 u42 42),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3003,Z6446,Z3003,Z3003⟩⟩,⟨⟨Z601,Z4048,Z7351,Z601⟩,⟨(R u90 Z1339 90),Z5032,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u110 Z2330 110),(R Z5841 u42 42),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3182,(R Z6634 u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z87,Z3372,Z6900,Z87⟩,⟨(R u79 Z753 79),Z4356,(R Z7734 u104 104),(R u79 Z753 79)⟩,⟨(R u24 Z1617 24),(R Z5220 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2608 49),Z6094,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3616,Z7067,(R u102 Z286 102)⟩,⟨Z1025,(R Z4740 u96 96),Z1025,Z1025⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z5399 u42 42) u86 86),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u127 Z2837 127),Z6228,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3830,Z7222,(R (R Z484 u26 26) u42 42)⟩,⟨(R u24 Z1197 24),(R Z4910 u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2193,Z5694,Z2193,Z2193⟩,⟨(R u127 Z3050 127),Z6492,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z618,Z4107,Z7439,Z618⟩,⟨Z1389,Z5053,Z1389,Z1389⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5864,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R u110 Z3219 110),Z6688,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,Z6935,(R u65 Z130 65)⟩,⟨(R u79 Z786 79),Z4512,(R Z7781 u104 104),(R u79 Z786 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5266 u84 84) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u116 Z2684 116),Z6124,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3661,Z7119,(R u79 Z343 79)⟩,⟨(R u24 Z1078 24),(R (R Z4777 u42 42) u84 84),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2025 u104 104),(R Z5432 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2914 49),(R Z6266 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3873,Z7247,(R u15 Z513 15)⟩,⟨(R u90 Z1267 90),(R (R Z4941 u86 86) u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2242,(R (R Z5734 u42 42) u96 96),Z2242,Z2242⟩,⟨Z3094,Z6540,Z3094,Z3094⟩⟩,⟨⟨Z671,Z4180,Z7586,Z671⟩,⟨(R Z1416 u26 26),(R Z5082 u86 86),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2477 u46 46),Z5963,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3251 127),Z6747,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3272 63),(R Z6811 u104 104),(R u65 Z23 65)⟩,⟨(R u110 Z713 110),(R Z4252 u84 84),Z7655,(R u110 Z713 110)⟩,⟨Z1497,Z5166,Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6027,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3506,(R Z6985 u104 104),(R u1 Z195 1)⟩,⟨Z922,(R Z4654 u42 42),Z922,Z922⟩,⟨(R u100 Z1853 100),(R Z5315 u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2745 113),Z6170,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3732,(R Z7157 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1130 24),(R Z4838 u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2115,Z5494,Z2115,Z2115⟩,⟨(R Z2986 u42 42),Z6348,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z579,Z4000,Z7285,Z579⟩,⟨(R u90 Z1327 90),Z4996,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u100 Z2286 100),Z5824,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3136 63),Z6596,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R Z6864 u104 104),(R u1 Z43 1)⟩,⟨(R u15 Z741 15),(R Z4306 u86 86),Z7703,(R u15 Z741 15)⟩,⟨(R u90 Z1533 90),(R (R Z5203 u84 84) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2551 49),Z6062,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3579,Z7038,(R u65 Z239 65)⟩,⟨Z969,Z4704,Z969,Z969⟩,⟨(R u102 Z1901 102),(R Z5361 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),Z6200,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,Z7193,(R u65 Z447 65)⟩,⟨(R u24 Z1185 24),(R Z4887 u42 42),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2172,Z5641,Z2172,Z2172⟩,⟨(R u90 Z3007 90),Z6454,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z606,(R Z4060 u86 86),(R Z7382 u104 104),Z606⟩,⟨Z1355,(R Z5039 u42 42),Z1355,Z1355⟩,⟨(R u110 Z2378 110),(R Z5848 u42 42),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3195,Z6654,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3380,Z6905,(R u1 Z100 1)⟩,⟨Z758,(R Z4428 u96 96),(R Z7741 u104 104),Z758⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6100,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z300,Z3632,Z7095,Z300⟩,⟨Z1045,(R Z4751 u84 84),Z1045,Z1045⟩,⟨Z1977,(R Z5404 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6234,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z491 90),Z3847,Z7228,(R u90 Z491 90)⟩,⟨(R u24 Z1201 24),(R (R Z4921 u84 84) u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2204,Z5703,Z2204,Z2204⟩,⟨(R u127 Z3061 127),Z6500,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4116,Z7451,(R u15 Z622 15)⟩,⟨Z1394,(R Z5058 u84 84),Z1394,Z1394⟩,⟨Z2401,Z5886,Z2401,Z2401⟩,⟨Z3225,Z6713,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z147,Z3456,Z6944,Z147⟩,⟨(R Z810 u96 96),(R Z4532 u96 96),(R Z7825 u104 104),(R Z810 u96 96)⟩,⟨Z1782,(R Z5288 u84 84),Z1782,Z1782⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6128,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨Z354,Z3689,Z7123,Z354⟩,⟨Z1082,(R Z4782 u84 84),Z1082,Z1082⟩,⟨Z2038,(R Z5443 u96 96),Z2038,Z2038⟩,⟨(R u49 Z2927 49),Z6286,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3879,Z7252,(R u15 Z531 15)⟩,⟨Z1274,(R Z4949 u86 86),Z1274,Z1274⟩,⟨Z2261,(R Z5738 u96 96),Z2261,Z2261⟩,⟨(R u116 Z3099 116),Z6550,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z683,(R (R Z4190 u84 84) u86 86),Z7592,Z683⟩,⟨(R u90 Z1436 90),(R Z5086 u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2505 u104 104),Z5980,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3255 127),Z6753,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3292 127),Z6817,(R u65 Z28 65)⟩,⟨(R u110 Z717 110),(R (R Z4270 u86 86) u96 96),(R Z7671 u104 104),(R u110 Z717 110)⟩,⟨Z1503,Z5178,Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6034,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3524,Z6991,(R u1 Z207 1)⟩,⟨Z936,(R Z4664 u42 42),Z936,Z936⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5324 u86 86),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2757,Z6182,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z415 1),Z3739,Z7173,(R u1 Z415 1)⟩,⟨Z1142,(R Z4853 u96 96),Z1142,Z1142⟩,⟨Z2125,Z5505,Z2125,Z2125⟩,⟨(R (R Z2990 u26 26) u42 42),Z6412,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z587,Z4020,Z7331,Z587⟩,⟨(R u90 Z1331 90),(R (R Z5005 u42 42) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2295,Z5828,Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6608,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,Z6884,(R u65 Z63 65)⟩,⟨(R u79 Z745 79),Z4320,(R Z7712 u104 104),(R u79 Z745 79)⟩,⟨Z1553,(R (R Z5207 u84 84) u86 86),Z1553,Z1553⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6071,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3591,Z7044,(R Z270 u38 38)⟩,⟨(R u24 Z975 24),Z4720,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1923,(R (R Z5367 u86 86) u96 96),Z1923,Z1923⟩,⟨Z2806,(R Z6206 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z455,Z3803,Z7200,Z455⟩,⟨(R u24 Z1189 24),Z4891,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2178,(R Z5659 u96 96),Z2178,Z2178⟩,⟨Z3012,(R Z6468 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z610,(R Z4080 u96 96),Z7423,Z610⟩,⟨Z1369,Z5043,Z1369,Z1369⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5854,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R Z3203 u46 46),Z6668,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3408,Z6909,(R u65 Z115 65)⟩,⟨(R u15 Z762 15),Z4460,(R Z7752 u104 104),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5255 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6106,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3639,Z7099,(R u15 Z318 15)⟩,⟨Z1064,(R Z4761 u42 42),Z1064,Z1064⟩,⟨Z1983,(R Z5409 u86 86),Z1983,Z1983⟩,⟨Z2855,Z6246,Z2855,Z2855⟩⟩,⟨⟨Z498,Z3858,Z7237,Z498⟩,⟨Z1248,(R (R Z4930 u42 42) u84 84),Z1248,Z1248⟩,⟨Z2217,(R Z5726 u96 96),Z2217,Z2217⟩,⟨Z3071,Z6512,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),(R Z4128 u86 86),Z7488,(R u79 Z646 79)⟩,⟨Z1402,(R Z5069 u84 84),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5918,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3240 63),Z6721,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3463,Z6962,(R Z165 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4542 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u36 36),(R (R Z5295 u42 42) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2712 49),Z6136,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3696,Z7129,(R u24 Z365 24)⟩,⟨Z1086,(R (R Z4788 u86 86) u96 96),Z1086,Z1086⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5457 u42 42) u96 96),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),Z6300,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3883,Z7260,(R u79 Z545 79)⟩,⟨(R u90 Z1315 90),(R Z4955 u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5744 u96 96),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3109,Z6564,Z3109,Z3109⟩⟩,⟨⟨(R Z696 u46 46),(R Z4196 u84 84),(R Z7616 u104 104),(R Z696 u46 46)⟩,⟨Z1465,(R Z5127 u96 96),Z1465,Z1465⟩,⟨(R u49 Z2512 49),Z5990,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3259 127),Z6762,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33971 ok33971)
