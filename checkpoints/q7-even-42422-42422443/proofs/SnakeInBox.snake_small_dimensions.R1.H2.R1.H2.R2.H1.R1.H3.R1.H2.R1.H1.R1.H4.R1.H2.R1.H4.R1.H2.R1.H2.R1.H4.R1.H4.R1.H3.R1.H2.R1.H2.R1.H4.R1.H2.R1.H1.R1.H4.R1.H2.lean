import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s28208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 1826967) (lf 7084387477402337886232) (lf 1826967) (lf 1826967)) (node (lf 15772278987) (lf 972882533879054372) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 738671709728833556) (lf 16040911055) (lf 16040911055))) (node (node (lf 9740061028098951421958) (lf 878301993096364056) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7046766631) (lf 9150404808059149271080) (lf 7046766631) (lf 7046766631)) (node (lf 6241853509) (lf 882810542942093372) (lf 6241853509) (lf 6241853509)) (node (lf 16712130805) (lf 9002893903664964468772) (lf 16712130805) (lf 16712130805))) (node (node (lf 5435957261) (lf 1135014320159031342) (lf 5435957261) (lf 5435957261)) (node (lf 1548453) (lf 8043708263219759530048) (lf 1548453) (lf 1548453)) (node (lf 9224371956382669815962) (lf 122610042732624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 7453376421863937851452) (lf 2056431) (lf 2056431))) (node (node (lf 119307280490633) (lf 105562780467216) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685107357) (lf 882810539720867852) (lf 12685107357) (lf 12685107357)) (node (lf 1925283) (lf 7748479262460251439112) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 9002983994349209714758) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 10805813393) (lf 9298167903037351002136) (lf 10805813393) (lf 10805813393)) (node (lf 120959836651660) (lf 1004406082137194534) (lf 120959836651660) (lf 120959836651660)) (node (lf 7986896947) (lf 7453367392674450538516) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033385995) (lf 878304192388087836) (lf 5033385995) (lf 5033385995)) (node (lf 837765199679471754) (lf 102266795671606) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 47834326425623) (lf 122608700489796) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 1062939679261524004) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422773267) (lf 1008911880586788928) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730988573316399126) (lf 8265123247394833252438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853149) (lf 115455701016658) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 9002956967253887303740) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111123) (lf 7600923328666862616592) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 1098983321835044876) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 1062924286098538504) (lf 16443613413) (lf 16443613413)) (node (lf 3277107) (lf 1062960569982451786) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 1400995) (lf 6862972507520915324956) (lf 1400995) (lf 1400995)) (node (lf 131405532684431) (lf 91266445205542) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131109) (lf 81370840432660) (lf 8121131109) (lf 8121131109))) (node (node (lf 1206980094170578948) (lf 963877533915988008) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1071961176664227982) (lf 123158187999296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 909835989198389318) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 9002983976757023670310) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1677893637) (lf 1135030262339436640) (lf 1677893637) (lf 1677893637)) (node (lf 2040001) (lf 860277697908342792) (lf 2040001) (lf 2040001)) (node (lf 1843297) (lf 1098999268176199772) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 8117477227315245695044) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186381) (lf 9298140877041540218896) (lf 103914386186381) (lf 103914386186381)) (node (lf 1876165) (lf 105013293219860) (lf 1876165) (lf 1876165)) (node (lf 1108016365720617126) (lf 7231925394598193938444) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 8117540285406610391122) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9597689991) (lf 9597689991)) (node (lf 100617059377319) (lf 9298167905236374257692) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605092909203) (lf 990896932791222314) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 7231871364596804927524) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956875) (lf 14362632278) (lf 9731956875) (lf 9731956875)) (node (lf 11289920815357025861650) (lf 7084369475098456277038) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711950553) (lf 111057050402890) (lf 16711950553) (lf 16711950553)) (node (lf 9445872513899808129212) (lf 882803388868755506) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429642899) (lf 8043483056850111528976) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 1004421473286946824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 8117197971152999383048) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 990899677141106756) (lf 3195157) (lf 3195157))) (node (node (lf 221199) (lf 7895963151853741735960) (lf 221199) (lf 221199)) (node (lf 13356277897) (lf 1004393987374891044) (lf 13356277897) (lf 13356277897)) (node (lf 16846250187) (lf 945832893065330700) (lf 16846250187) (lf 16846250187)) (lf 3359055)))) (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 1318945) (lf 9150449835259330035736) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 105014367158308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449976937) (lf 747678907372978196) (lf 7449976937) (lf 7449976937))) (node (node (lf 9731907717) (lf 963859940656201752) (lf 9731907717) (lf 9731907717)) (node (lf 57727112224777) (lf 8265105207707556298792) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973254165) (lf 103360469008444) (lf 5973254165) (lf 5973254165)) (node (lf 16712114393) (lf 972867685371740196) (lf 16712114393) (lf 16712114393))) (node (node (lf 88520417976457) (lf 927848737836482614) (lf 88520417976457) (lf 88520417976457)) (node (lf 2007205) (lf 9298140903429819285568) (lf 2007205) (lf 2007205)) (node (lf 53332555816989) (lf 12818645072) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 8707755018878469062716) (lf 2023647) (lf 2023647))) (node (node (lf 7969714099905612644488) (lf 123154966773776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980123837) (lf 909832137485139980) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 9002857859474782650376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 945866977925791818) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 12953329817) (lf 9150341751067296202780) (lf 12953329817) (lf 12953329817)) (node (lf 129757137633420) (lf 1004411579695415334) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846332147) (lf 8117450179329202356244) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 981891931620196380) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 119858981978166) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215052822) (lf 1004421477313478724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 7748515307749944885286) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 1008919577168183374) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9298167937122211463254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218653) (lf 1099000918718709842) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 8707854098070271393852) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 9298023783451228373008) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 860278798225293332) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443547813) (lf 8117540244724680163336) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 115455700910160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 1315106069458231330) (lf 9297996768450533867548) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1071978770998018190) (lf 1098983323579875366) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712114419) (lf 8117513229723985657876) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246859) (lf 1116999921246863400) (lf 10537246859) (lf 10537246859)) (node (lf 385065) (lf 123159127523406) (lf 385065) (lf 385065)) (node (lf 66526963769431) (lf 122608834707526) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719085) (lf 909820588586516522) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537312389) (lf 6420151563962208682000) (lf 10537312389) (lf 10537312389)) (node (lf 16711688361) (lf 860280996443275272) (lf 16711688361) (lf 16711688361)) (node (lf 106390194929471084095537184) (lf 129757338239080) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178761) (lf 990899676335702084) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 6198808653873847435288) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883271) (lf 972858889748545556) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196222757368004648) (lf 8117414146134136815628) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293509) (lf 1062964968028962898) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 927831143100301328) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 102265856147496) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970752647314) (lf 1062972119015325738) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 9002758795676143108132) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222795) (lf 15033720928) (lf 11745222795) (lf 11745222795)) (node (lf 16308986035) (lf 8265123225404600696878) (lf 16308986035) (lf 16308986035)) (node (lf 1117015867454570648) (lf 1004423676739420234) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1056863) (lf 972875381953134642) (lf 1056863) (lf 1056863))) (node (node (lf 1253401) (lf 92368640737296) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 122604674154504) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843811) (lf 666607517010395144) (lf 843811) (lf 843811)) (node (lf 3424537) (lf 1098986069003403332) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614215221262) (lf 9297915701458217795608) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118760544960648) (lf 860290893927120932) (lf 118760544960648) (lf 118760544960648)) (node (lf 8389501035) (lf 1062926485121794060) (lf 8389501035) (lf 8389501035)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 6509830173) (lf 8265069170114444247064) (lf 6509830173) (lf 6509830173)) (node (lf 15906611403) (lf 1062972118612672548) (lf 15906611403) (lf 15906611403)) (node (lf 8657936465) (lf 9002758786880050085908) (lf 8657936465) (lf 8657936465))) (node (node (lf 11342585993) (lf 1135014318682636312) (lf 11342585993) (lf 11342585993)) (node (lf 11342766217) (lf 9298167911833444024360) (lf 11342766217) (lf 11342766217)) (node (lf 7852498965) (lf 122608163815484) (lf 7852498965) (lf 7852498965)) (node (lf 8389615723) (lf 1098968476817162276) (lf 8389615723) (lf 8389615723))) (node (node (lf 87970662170764) (lf 1135014320695902262) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443220117) (lf 8265105228598277226574) (lf 16443220117) (lf 16443220117)) (node (lf 8389402717) (lf 129749620613200) (lf 8389402717) (lf 8389402717)) (node (lf 9445859000902036996286) (lf 909830485801779260) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 7084333429808762830864) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 1004418175020449804) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 882780300735184904) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 1062960569982255178) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 15101075617) (lf 102265050841116) (lf 15101075617) (lf 15101075617)) (node (lf 61028331806791) (lf 945860936248999974) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880243) (lf 7748524305053594992660) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 1135014318951071772) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 105565599039546) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441649815) (lf 107759119401023) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084797) (lf 891803991053746214) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12013756563) (lf 1008923975214694486) (lf 12013756563) (lf 12013756563)) (node (lf 2039991) (lf 9298276029010826690656) (lf 2039991) (lf 2039991)) (node (lf 794719) (lf 122610042863704) (lf 794719) (lf 794719)) (node (lf 17249018049) (lf 891820483728162884) (lf 17249018049) (lf 17249018049))) (node (node (lf 51131384569877) (lf 9150512881256066826256) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 1004400583371014164) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1062924286098735112) (lf 7047274567) (lf 7047274567)) (node (lf 3244349) (lf 1062968266563715152) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 11342749829) (lf 8043708243428550230044) (lf 11342749829) (lf 11342749829)) (node (lf 5436465169) (lf 1004406082405629994) (lf 5436465169) (lf 5436465169)) (node (lf 16712114405) (lf 972858890352525332) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537246853) (lf 12215148598) (lf 10537246853) (lf 10537246853)) (node (lf 4362412049) (lf 136353804124246) (lf 4362412049) (lf 4362412049)) (node (lf 6510288921) (lf 108864469794886) (lf 6510288921) (lf 6510288921)) (node (lf 141304224522429) (lf 1062942977796210730) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3691192343) (lf 8264825971336519286800) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 891817738707189768) (lf 1531963) (lf 1531963)) (node (lf 123709890961569) (lf 1099008064269221996) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326217) (lf 7969939303522319876164) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 7600761203478323494936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 1004423673115541524) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 882782498147827724) (lf 7315742763) (lf 7315742763)) (node (lf 3227975) (lf 8707854113463434182744) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 1008895936393117712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 119858042454056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7852466259) (lf 1004411580500721714) (lf 7852466259) (lf 7852466259)) (node (lf 2039929) (lf 846766895268331556) (lf 2039929) (lf 2039929))) (node (node (lf 13892968591) (lf 16643981379) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 8043744286519220420662) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072629275) (lf 1062960575552520266) (lf 67626072629275) (lf 67626072629275)) (node (lf 974911) (lf 990889781536456754) (lf 974911) (lf 974911))) (node (node (lf 10330573015638421454868) (lf 7600815242275805528080) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 68723570860061) (lf 860268902083624972) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 9002677715489687502856) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 945864778902536262) (lf 3440925) (lf 3440925))) (node (node (lf 1564833) (lf 105563317338136) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 1004411579561197604) (lf 1663051) (lf 1663051)) (node (lf 138554371817700) (lf 8707854071681992327180) (lf 138554371817700) (lf 138554371817700)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 4362346513) (lf 9150548914451132366872) (lf 4362346513) (lf 4362346513)) (node (lf 14832672909) (lf 1004396186532397094) (lf 14832672909) (lf 14832672909)) (node (lf 13577380159482921549904) (lf 846758099175309332) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1812045835) (lf 878297595318222876) (lf 1812045835) (lf 1812045835)) (node (lf 10994736874783047434250) (lf 105564793733166) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544308438262711091220) (lf 1004413780731969604) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8255135803) (lf 972867686445547556) (lf 8255135803) (lf 8255135803))) (node (node (lf 1543675923) (lf 981891933633462330) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 9150566958536455831630) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 134155384815696) (lf 15101305051) (lf 15101305051)) (node (lf 8658067553) (lf 990895278289190972) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 7084369458605781860368) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 76972794044428) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 945830694042075144) (lf 7315693605) (lf 7315693605)) (node (lf 3178801) (lf 9002956974950468698186) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 352291) (lf 119857237147676) (lf 352291) (lf 352291)) (node (lf 100949364644900102929432590) (lf 1004421475300212774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 9002920916466635718676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 138550948364346) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 1062957277017636932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68726792364093) (lf 1062940778772955174) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1220629) (lf 1008926176385433690) (lf 1220629) (lf 1220629)) (node (lf 12282306713) (lf 860264503768612872) (lf 12282306713) (lf 12282306713)) (node (lf 1843423) (lf 120953259155548) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 9002902928456405270596) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 9150548910053085855760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 1004410478975811604) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 7748299120674179547148) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 1098999263142838352) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 878285499884830736) (lf 2617319431) (lf 2617319431)) (node (lf 30239724216359) (lf 8265105201110486532124) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107619411) (lf 1004411579963850794) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 9003001981259928535060) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 12885426211) (lf 5301739535) (lf 5301739535)) (node (lf 1369129474180055056) (lf 138553095848026) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 123709622509721) (lf 1062972120894373958) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104127525053) (lf 1062942977796407338) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893331) (lf 85771570872336) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393259) (lf 105012487913480) (lf 138001394393259) (lf 138001394393259)) (node (lf 1153045214564941984) (lf 6936606350433440595976) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260685) (lf 9002956971651933814852) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615890572) (lf 92369177608216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503909063) (lf 1062972117538930708) (lf 15503909063) (lf 15503909063)) (node (lf 16846266603) (lf 9002893890470824935436) (lf 16846266603) (lf 16846266603)) (node (lf 3195211) (lf 9003074076237361938520) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 878294296514854936) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751782949) (lf 6862972514117985091624) (lf 2751782949) (lf 2751782949)) (node (lf 6241804309) (lf 990896933328093234) (lf 6241804309) (lf 6241804309)) (node (lf 13872528070710259515480) (lf 882795692287361060) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1140973577) (lf 878301994572759086) (lf 1140973577) (lf 1140973577)) (node (lf 2007219) (lf 9298140900131284402234) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029675210) (lf 115461539381328) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 882808886426894396) (lf 2105583) (lf 2105583))) (node (node (lf 84122774184073) (lf 9297915697060171284496) (lf 84122774184073) (lf 84122774184073)) (node (lf 1423205656265465884) (lf 860278797688422412) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990887) (lf 747672311913824264) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 7969939304621831503942) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 123155503644696) (lf 1564827) (lf 1564827)) (node (lf 12175256455500754599946) (lf 90166329475108) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 909359) (lf 738671708118220820) (lf 909359) (lf 909359)) (lf 3539287))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 1564815) (lf 9297996766251510611992) (lf 1564815) (lf 1564815)) (node (lf 13893197963) (lf 1004421475165995044) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 9002749779680795328532) (lf 16040911023) (lf 16040911023))) (node (node (lf 9740061028098951421956) (lf 878304192119652376) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 57727112241161) (lf 9297978760649094119464) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852499033) (lf 1004410481660166204) (lf 7852499033) (lf 7852499033)) (node (lf 16712130777) (lf 891802891542118436) (lf 16712130777) (lf 16712130777))) (node (node (lf 44532435656713) (lf 837769597188259894) (lf 44532435656713) (lf 44532435656713)) (node (lf 1548437) (lf 8043744292016778559552) (lf 1548437) (lf 1548437)) (node (lf 1810525) (lf 120959097602128) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 891816085681651772) (lf 2056415) (lf 2056415))) (node (node (lf 14563877013) (lf 113259361976336) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 1004410478438940684) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 8117414143935113560072) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 8707854103567829532742) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 12953329821) (lf 92369446043676) (lf 12953329821) (lf 12953329821)) (node (lf 129755929673868) (lf 882810541465698342) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255332403) (lf 882786896194338836) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 927848736091652124) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422562) (lf 105565330604086) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 103367511432038939215151174) (lf 945863680263340100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315739) (lf 1098968476817358884) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 1116998271643877440) (lf 5570453523) (lf 5570453523)) (node (lf 12282388647) (lf 9150566962934502342742) (lf 12282388647) (lf 12282388647)) (node (lf 139103053766813) (lf 122609640210514) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056865) (lf 972880880585080892) (lf 1056865) (lf 1056865))) (node (node (lf 12550627467) (lf 7896071233846752313360) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 1099000914021089292) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1098953083654373384) (lf 15906676933) (lf 15906676933)) (node (lf 3309875) (lf 1098989367538286666) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 7896026204447548293148) (lf 1466531) (lf 1466531)) (node (lf 1071978770998051014) (lf 122606687420454) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8389566565) (lf 1062930883168305172) (lf 8389566565) (lf 8389566565))) (node (node (lf 1206980094371930116) (lf 981891932425502760) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8781505959233624260750) (lf 136352327729216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510288983) (lf 1004413780866187334) (lf 6510288983) (lf 6510288983)) (node (lf 139105067180253) (lf 1062940778773151782) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182728842672787832836) (lf 1135030264486920288) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1384601) (lf 1004392885984198664) (lf 1384601) (lf 1384601)) (node (lf 53332555800657) (lf 1099000919389798492) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293443) (lf 9002920942854914785348) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 9150593946049359642640) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613957) (lf 81370236452884) (lf 1613957) (lf 1613957)) (node (lf 8121032807) (lf 801717704855011340) (lf 8121032807) (lf 8121032807)) (node (lf 3178821) (lf 9002984000946279481426) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 878297594512916496) (lf 10134560903) (lf 10134560903)) (node (lf 96218610196615) (lf 9298275991627431346204) (lf 96218610196615) (lf 96218610196615)) (node (lf 1089990970954113218) (lf 1004423674591936554) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 747687703466000420) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956871) (lf 14362894422) (lf 9731956871) (lf 9731956871)) (node (lf 12550856883) (lf 7896071250339426730030) (lf 12550856883) (lf 12550856883)) (node (lf 15101272217) (lf 122609103142986) (lf 15101272217) (lf 15101272217)) (node (lf 9335178535360133824700) (lf 882803390479368242) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282159239) (lf 8264843985735028801552) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 1004423672310235144) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 6051198663690790535176) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 8707854102468317904964) (lf 3293461) (lf 3293461))) (node (node (lf 778267) (lf 8043537104443686584344) (lf 778267) (lf 778267)) (node (lf 14564253833) (lf 860280998322323492) (lf 14564253833) (lf 14564253833)) (node (lf 16846250155) (lf 972854491232206860) (lf 16846250155) (lf 16846250155)) (lf 3457359)))) (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 2214830105) (lf 9298023787849274884120) (lf 2214830105) (lf 2214830105)) (node (lf 14832722117) (lf 90166933577764) (lf 14832722117) (lf 14832722117)) (node (lf 909417) (lf 7748380189865518874644) (lf 909417) (lf 909417))) (node (node (lf 11342520453) (lf 963877532842246168) (lf 11342520453) (lf 11342520453)) (node (lf 7046766601) (lf 9150548923247225389096) (lf 7046766601) (lf 7046766601)) (node (lf 7852466197) (lf 122608163618876) (lf 7852466197) (lf 7852466197)) (node (lf 17249018073) (lf 990882084149657636) (lf 17249018073) (lf 17249018073))) (node (node (lf 720655664502898824) (lf 963877534855512118) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2007189) (lf 9150593972437638709312) (lf 2007189) (lf 2007189)) (node (lf 8389369947) (lf 6980100176) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 9002902924058358759484) (lf 2023615) (lf 2023615))) (node (node (lf 1269787) (lf 136349106503696) (lf 1269787) (lf 1269787)) (node (lf 139101174472861) (lf 105012756348940) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 882780299124572168) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 972888576092667978) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 15100813465) (lf 9297915703657241051164) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 909832139229970470) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 882786897804951572) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 1008895937198424092) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 990899682979577924) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 7969876236634862157862) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 1008919579315667022) (lf 14161191059) (lf 14161191059)) (node (lf 1581239) (lf 9150593986731289870426) (lf 1581239) (lf 1581239)) (node (lf 16980353181) (lf 990910671653404760) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 9003002003250161090620) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537319477269) (lf 7896134284241535614992) (lf 33537319477269) (lf 33537319477269)) (node (lf 1597507) (lf 860280997248581652) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 8707836055084459556872) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 1098993765584617552) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 8265006121918684200988) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092016033906830) (lf 1099000915765919782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 945837292588253204) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321394720901) (lf 11678277678) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461201) (lf 136353267253326) (lf 4362461201) (lf 4362461201)) (node (lf 53332287348761) (lf 1004418178912763974) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719069) (lf 972870983906623530) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 702645114753925252) (lf 7084234350616960499728) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711688345) (lf 860285394489851912) (lf 16711688345) (lf 16711688345)) (node (lf 106390194929471084095471648) (lf 134153237332072) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 107759119499332) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730837) (lf 85772107743256) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736550504854511682) (lf 1004421474092253204) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1925227) (lf 846753702739410956) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 1098993765584797778) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 927848735286345744) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 105564391079976) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 1098983323848310826) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 765702101975515172) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706443) (lf 15033983072) (lf 13892706443) (lf 13892706443)) (node (lf 16308920467) (lf 9298167915131978907694) (lf 16308920467) (lf 16308920467)) (node (lf 51133398278219) (lf 111063493050442) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 990889780731052082) (lf 1007735) (lf 1007735))) (node (node (lf 13745439023113) (lf 6420223621556246741008) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 1062954524547579912) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 7748299118475156291592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 9003074065242245660740) (lf 3490073) (lf 3490073))) (node (node (lf 1319067) (lf 95667712540696) (lf 1319067) (lf 1319067)) (node (lf 13289160840) (lf 882810541331480612) (lf 13289160840) (lf 13289160840)) (node (lf 1639378441399517284) (lf 1098955282677628940) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 2214797329) (lf 9298086838244058185752) (lf 2214797329) (lf 2214797329)) (node (lf 14832722061) (lf 1098983323445657636) (lf 14832722061) (lf 14832722061)) (node (lf 893009) (lf 6936741465019331723284) (lf 893009) (lf 893009))) (node (node (lf 11342651529) (lf 878294296783290396) (lf 11342651529) (lf 11342651529)) (node (lf 11342749833) (lf 9298275998224501112872) (lf 11342749833) (lf 11342749833)) (node (lf 7852302357) (lf 891820491177246788) (lf 7852302357) (lf 7852302357)) (node (lf 8389615707) (lf 8117513238520078680100) (lf 8389615707) (lf 8389615707))) (node (node (lf 87970662170760) (lf 927848738104918074) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443023509) (lf 9150548944137946316878) (lf 16443023509) (lf 16443023509)) (node (lf 6510321693) (lf 129757338239056) (lf 6510321693) (lf 6510321693)) (node (lf 2105473) (lf 8707773033276978577468) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 7895990169053459496976) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 1004421473555382284) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 9002893888271801679880) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 1098989367538090058) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671490523280) (lf 105563585773596) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 61028197556295) (lf 1004418176765280294) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 8117459186528457113620) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 11274616867) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 113262180548666) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 107764958167108) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 972868784883367974) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 1008923977362178134) (lf 14161240211) (lf 14161240211)) (node (lf 12953510057) (lf 107764958093380) (lf 12953510057) (lf 12953510057)) (node (lf 778331) (lf 1062972122102333528) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 7748524331441874059332) (lf 17248821441) (lf 17248821441))) (node (node (lf 51131384569869) (lf 9298086833846011674640) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 860290892853379092) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 6051198665889813790732) (lf 7047274535) (lf 7047274535)) (node (lf 3277117) (lf 1098997064119550032) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369314469) (lf 8265069172313467502620) (lf 15369314469) (lf 15369314469)) (node (lf 6510223377) (lf 882810541734133802) (lf 6510223377) (lf 6510223377)) (node (lf 16980549861) (lf 8707836061681529323540) (lf 16980549861) (lf 16980549861))) (node (node (lf 702640716170477700) (lf 12214362166) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 532521) (lf 138552827412566) (lf 532521) (lf 532521)) (node (lf 8120901657) (lf 108858631249990) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527069) (lf 8117513241818613563434) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838675991) (lf 9150269686876188377104) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 1004411577682149384) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564942040) (lf 1099008066416705644) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178765) (lf 8117513256112264724548) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 8043483061248158040088) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430101703) (lf 105013293416468) (lf 14430101703) (lf 14430101703)) (node (lf 8255266891) (lf 8117450174931155845132) (lf 8255266891) (lf 8255266891)) (node (lf 3293511) (lf 9003002018643323879512) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 1008913528579162128) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 123156577386536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973368853) (lf 105015306485810) (lf 5973368853) (lf 5973368853)) (node (lf 66528440393833) (lf 8117414159328276348964) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7600842263877932630150) (lf 16644595832) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548467) (lf 8265123229802647207990) (lf 1548467) (lf 1548467)) (node (lf 104576584825608357357961242) (lf 1062972121162809418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 9003001997752602951730) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330573011789929414664) (lf 7895963147455695224848) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723839311901) (lf 1004384090159480844) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 6125057697579801018376) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 108858631127110) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 113259898847256) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 909832139095752740) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 9003001976861882023948) (lf 1957999) (lf 1957999)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 6509830161) (lf 8265123213309972791320) (lf 6509830161) (lf 6509830161)) (node (lf 15906414733) (lf 860285396503117862) (lf 15906414733) (lf 15906414733)) (node (lf 1990771) (lf 846758100785922068) (lf 1990771) (lf 1990771))) (node (node (lf 2885787659) (lf 819744752848519196) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 123156980039726) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 107757508788287) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 9002983975657512042532) (lf 16980599027) (lf 16980599027))) (node (node (lf 1812111379) (lf 1008913531397734458) (lf 1812111379) (lf 1812111379)) (node (lf 11437260579116744491030) (lf 9298140911126400680014) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 139103322218715) (lf 972892974609006674) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 103361072988220) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 9297978747454954586128) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 122604942589964) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 972852292208951304) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 8117540281008563880010) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 417827) (lf 123155772080156) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 990896932522786854) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 945837291111841812) (lf 2007157) (lf 2007157))) (node (node (lf 9887580933094851559428) (lf 819747502097350696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 113262583201856) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 1062972120760156228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419804) (lf 9002956955159259398182) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 15944596496403) (lf 1135026965952036954) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711606441) (lf 1004379691844468744) (lf 16711606441) (lf 16711606441)) (node (lf 1827035) (lf 122610311299164) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 909834882237677636) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 9298122862643030704144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 1004411578487455764) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 8117234002149041668108) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 129749620686928) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 878287698908119056) (lf 4764803079) (lf 4764803079)) (node (lf 56628540153895) (lf 8265123215508996046876) (lf 56628540153895) (lf 56628540153895)) (node (lf 7718199315) (lf 1004413778987139114) (lf 7718199315) (lf 7718199315)) (node (lf 8121147447) (lf 1062930883168501780) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723147) (lf 12886237248) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 1098987168514752575) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131228) (lf 846774591849726002) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893319) (lf 6862891436130552741904) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 74773166686216) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564909216) (lf 7231754255613330292744) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293453) (lf 8117540277710028996676) (lf 3293453) (lf 3293453))) (node (node (lf 270359) (lf 6420223625954293252120) (lf 270359) (lf 270359)) (node (lf 14430036103) (lf 1098983322371915796) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 891789697402585100) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 1062970465587101788) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9739988966106397196292) (lf 10939990040) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 22542605918217) (lf 7084333443002902364200) (lf 22542605918217) (lf 22542605918217)) (node (lf 7852417093) (lf 122607492726834) (lf 7852417093) (lf 7852417093)) (node (lf 13872496543863466164312) (lf 7748515306650433257508) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 44531361898505) (lf 927848737299611694) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443220147) (lf 9298167921729048674362) (lf 16443220147) (lf 16443220147)) (node (lf 8191345281055680184474) (lf 115455096930384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 882808888037507132) (lf 2105567) (lf 2105567))) (node (node (lf 14563877015) (lf 95667175669776) (lf 14563877015) (lf 14563877015)) (node (lf 12953559227) (lf 1004393985764278284) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 7231889363602151653384) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 8117513257211776352326) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 136349643374616) (lf 1826971) (lf 1826971)) (node (lf 12175328513094792527882) (lf 122606553006116) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 7748371182666264117268) (lf 7449731119) (lf 7449731119)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 1826959) (lf 7896071238244798824472) (lf 1826959) (lf 1826959)) (node (lf 14698504331) (lf 990896932388569124) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 6936723450620822208532) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731907719) (lf 864780748853870616) (lf 9731907719) (lf 9731907719)) (node (lf 2751766537) (lf 8265069178910537269288) (lf 2751766537) (lf 2751766537)) (node (lf 6241853461) (lf 1004411581171810364) (lf 6241853461) (lf 6241853461)) (node (lf 141303956283609) (lf 909817290051633188) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5435957257) (lf 878304194132918326) (lf 5435957257) (lf 5435957257)) (node (lf 2007229) (lf 8265105220901695832128) (lf 2007229) (lf 2007229)) (node (lf 6510321755) (lf 120952655151184) (lf 6510321755) (lf 6510321755)) (node (lf 2056383) (lf 8117459208518689669180) (lf 2056383) (lf 2056383))) (node (node (lf 14563942553) (lf 117657408552976) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021021) (lf 891817738975625228) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 846751503716155400) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 9003002008747719229510) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 15100813469) (lf 6715371533333206204444) (lf 15100813469) (lf 15100813469)) (node (lf 129757137682572) (lf 1004410480183771174) (lf 129757137682572) (lf 129757137682572)) (node (lf 7718199347) (lf 7748515297854340235284) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 963877533110681628) (lf 9597722763) (lf 9597722763)) (node (lf 1053937981793255562) (lf 113261912113206) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 103366625961301253300994070) (lf 1004418178778546244) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315707) (lf 846767994779959334) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 963883583041880142) (lf 10134659219) (lf 10134659219)) (node (lf 12282290327) (lf 9298140915524447191126) (lf 12282290327) (lf 12282290327)) (node (lf 16980386013) (lf 1062972121699680338) (lf 16980386013) (lf 16980386013)) (node (lf 1056833) (lf 8707836083671761879100) (lf 1056833) (lf 1056833))) (node (node (lf 14698111115) (lf 8043645186436697161744) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705601568) (lf 860277698713649172) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676901) (lf 8117513223126915891208) (lf 15906676901) (lf 15906676901)) (node (lf 3326259) (lf 972892974139195472) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 9297978754052024352796) (lf 1351717) (lf 1351717)) (node (lf 999912930287337614) (lf 1062954526560845862) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 1098959680724140052) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321394720907) (lf 1008898686447255592) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461225) (lf 138551351017536) (lf 4362461225) (lf 4362461225)) (node (lf 8120901719) (lf 108864469598278) (lf 8120901719) (lf 8120901719)) (node (lf 139105067180221) (lf 1098969576328986662) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537312403) (lf 5756068777307456864272) (lf 10537312403) (lf 10537312403)) (node (lf 2039977) (lf 860278797419986952) (lf 2039977) (lf 2039977)) (node (lf 106390194929471084095537232) (lf 129755190755432) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3318163) (lf 945863679390908484) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 9298167898639304491024) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 122605479264276) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 846753701128798220) (lf 8121032805) (lf 8121032805)) (node (lf 3195205) (lf 990907373722501202) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 878301992559493136) (lf 11208302727) (lf 11208302727)) (node (lf 127005338443943) (lf 95668786282536) (lf 127005338443943) (lf 127005338443943)) (node (lf 981902380672499858) (lf 105014769811498) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 7969741127546529169444) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745239183) (lf 14631067738) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 8265006131814288850990) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930329) (lf 1004418179181199434) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445872510601273245884) (lf 909824988243640370) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14429642887) (lf 9150287701274697891856) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 105012488110088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 6936642379230459625480) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 9003002007648207601732) (lf 3326229) (lf 3326229))) (node (node (lf 188431) (lf 8264898033328603856920) (lf 188431) (lf 188431)) (node (lf 14564237449) (lf 1004396186398179364) (lf 14564237449) (lf 14564237449)) (node (lf 15772246187) (lf 990868890010124300) (lf 15772246187) (lf 15772246187)) (lf 3490127)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 7896134288639582126104) (lf 2214830097) (lf 2214830097)) (node (lf 15906463941) (lf 122606553202724) (lf 15906463941) (lf 15906463941)) (node (lf 7315726417) (lf 7969741118750436147220) (lf 7315726417) (lf 7315726417))) (node (node (lf 92919001391241) (lf 981891931351760920) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766245) (lf 8265123222106065813544) (lf 11342766245) (lf 11342766245)) (node (lf 7852499013) (lf 1004418178241675324) (lf 7852499013) (lf 7852499013)) (node (lf 1153058410315284696) (lf 90166933454884) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 720655664502898824) (lf 981891933365026870) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12684927125) (lf 9298276011418640646208) (lf 12684927125) (lf 12684927125)) (node (lf 6241869853) (lf 14966128720) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 909830484191166524) (lf 1958111) (lf 1958111))) (node (node (lf 1946378259) (lf 138548129792016) (lf 1946378259) (lf 1946378259)) (node (lf 16980091037) (lf 76972189941772) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 7748515291257270468616) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 990902974870585418) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 95667980976156) (lf 12953329809) (lf 12953329809)) (node (lf 44535523139655) (lf 1004413778718703654) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 8707745989688981749780) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 1008913529384468508) (lf 11476787339) (lf 11476787339)) (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415315) (lf 990899676537126980) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 882796793409601574) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 1135020368882270286) (lf 12013723795) (lf 12013723795)) (node (lf 1499305) (lf 9298167939321234718810) (lf 1499305) (lf 1499305)) (node (lf 1135030266232520860) (lf 1004423677678944344) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050817) (lf 1062952873401057340) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537050976269) (lf 8043708236831480463376) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 1004396185324437524) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 8707854069482969071624) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3522871) (lf 990910671452045392) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 10773348921001831055364) (lf 9150449837458353291292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510223439) (lf 1004400584847409194) (lf 6510223439) (lf 6510223439)) (node (lf 139104933028069) (lf 9002956945263654748180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940485) (lf 11677491246) (lf 9731940485) (lf 9731940485)) (node (lf 532527) (lf 138552290541646) (lf 532527) (lf 532527)) (node (lf 66526426882073) (lf 1004421477447696454) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224653533) (lf 990885382684540970) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1237015) (lf 7600743184681767469072) (lf 1237015) (lf 1237015)) (node (lf 16711491737) (lf 882810539452432392) (lf 16711491737) (lf 16711491737)) (node (lf 106390194929471083827036192) (lf 134148204068959) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3227913) (lf 1062957271447371844) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730829) (lf 6862891440528599253016) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027664488512300269574) (lf 990896931314827284) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 8707709956493916209164) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 9003074072938827055186) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 963877532305375248) (lf 11208417415) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 113260972589096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241853523) (lf 882810542271004722) (lf 6241853523) (lf 6241853523)) (node (lf 16577650871) (lf 801730898994544676) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222791) (lf 16643981347) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 9297996782744185028662) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 111057654505546) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007711) (lf 1062947375842721842) (lf 1007711) (lf 1007711))) (node (node (lf 18143619751945) (lf 6862945479326081286160) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026781) (lf 1062972116733624328) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 8117233999950018412552) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 7748542346939895201862) (lf 3375389) (lf 3375389))) (node (node (lf 1319063) (lf 100065759117336) (lf 1319063) (lf 1319063)) (node (lf 14497136776) (lf 1004410480049553444) (lf 14497136776) (lf 14497136776)) (node (lf 16980484331) (lf 8117513225325939146764) (lf 16980484331) (lf 16980484331)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (node (lf 4362346521) (lf 8043744270026546003992) (lf 4362346521) (lf 4362346521)) (node (lf 15906463885) (lf 1099000915631702052) (lf 15906463885) (lf 15906463885)) (node (lf 860241) (lf 765693305882492948) (lf 860241) (lf 860241))) (node (node (lf 6198790635083801870468) (lf 10940022812) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92919873962120) (lf 100067235512366) (lf 92919873962120) (lf 92919873962120)) (node (lf 12544308438262711205956) (lf 1004411581708681284) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8389615675) (lf 9002956954059747770404) (lf 8389615675) (lf 8389615675))) (node (node (lf 87970662154376) (lf 963877535123947578) (lf 87970662154376) (lf 87970662154376)) (node (lf 1098981675118133396) (lf 9298122896727891165262) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725987057693) (lf 134153237332048) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067577) (lf 945859281344397372) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 8264925050528321617936) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 1004423672578670604) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 8707754990291166740488) (lf 7852630117) (lf 7852630117)) (node (lf 3195179) (lf 7969939306820854759498) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 303139) (lf 113260167282716) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465414) (lf 972882534013272102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846315699) (lf 9002902902068126203924) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 11275624488) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 123157785346106) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 107759119622212) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 990883183661285414) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 1135024766928781398) (lf 14161436819) (lf 14161436819)) (node (lf 12953510041) (lf 14966128703) (lf 12953510041) (lf 12953510041)) (node (lf 778327) (lf 1099000919121363032) (lf 778327) (lf 778327)) (node (lf 1157563659344150720) (lf 7969885260326791331908) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 85837127537679366701088780) (lf 8043744265628499492880) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 1004406080929234964) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 7231790286609372577804) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 120953259130960) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1105927) (lf 1105927)) (node (lf 1026913085091496068) (lf 9150512887853136592924) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1513262256791076880) (lf 1004410480452206634) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1135043461982863588) (lf 990873288862040084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1171471) (lf 13087719478) (lf 1171471) (lf 1171471)) (node (lf 335889) (lf 123159932829786) (lf 335889) (lf 335889)) (node (lf 66526963769369) (lf 122608834904134) (lf 66526963769369) (lf 66526963769369)) (node (lf 139104664527037) (lf 8117540263416377835562) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838659603) (lf 9297843639466133225488) (lf 5838659603) (lf 5838659603)) (node (lf 67624059232307) (lf 909832137216704520) (lf 67624059232307) (lf 67624059232307)) (node (lf 1013431976714764448) (lf 5460866824533992112136) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195149) (lf 945863680867319876) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939724) (lf 8264843990133075312664) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503843527) (lf 81370840555540) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 882782499758440460) (lf 7181262891) (lf 7181262891)) (node (lf 3342663) (lf 1062968266563846232) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13745036271623) (lf 1135014318145765392) (lf 13745036271623) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 136350717116456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241804357) (lf 97862910869554) (lf 6241804357) (lf 6241804357)) (node (lf 66528306077785) (lf 846766896878944292) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (node (lf 1466533) (lf 9150449853951027707962) (lf 1466533) (lf 1466533)) (node (lf 121510733439179) (lf 1098989367538040895) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 1062947375842918450) (lf 2105595) (lf 2105595))) (node (node (lf 10330573015638421454856) (lf 8043537100045640073232) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1423205656265465914) (lf 860277698176778252) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876131) (lf 738665111048454152) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 1062958370958999622) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 117657945423896) (lf 1269911) (lf 1269911)) (node (lf 58829174300683) (lf 1004413778584485924) (lf 58829174300683) (lf 58829174300683)) (node (lf 909419) (lf 1062926485121990668) (lf 909419) (lf 909419)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 6510092321) (lf 9298140881439586730008) (lf 6510092321) (lf 6510092321)) (node (lf 15906611341) (lf 1004400584578973734) (lf 15906611341) (lf 15906611341)) (node (lf 8255348851) (lf 9002857866071852417044) (lf 8255348851) (lf 8255348851))) (node (node (lf 5033271307) (lf 878301993364799516) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 136351119769646) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106587207) (lf 107764957970500) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 8707854084876131860516) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 1135009371618508858) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 9150593980134220103758) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709890977949) (lf 1004421478253002834) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056889) (lf 1062952873400860732) (lf 1056889) (lf 1056889))) (node (node (lf 14698127515) (lf 7084387473004291375120) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 1062954524816015372) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 990866690986868744) (lf 7852564517) (lf 7852564517)) (node (lf 3195187) (lf 9002983996548232970314) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 1351843) (lf 136349911810076) (lf 1351843) (lf 1351843)) (node (lf 113813078204559) (lf 1004423674323501094) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131123) (lf 972858889278717972) (lf 8121131123) (lf 8121131123))) (node (node (lf 1206973497100812292) (lf 878301994170105896) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1071961176664260774) (lf 117660629778496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 1098986074036666436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 8117540261217354580006) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677893651) (lf 1117015863829921888) (lf 1677893651) (lf 1677893651)) (node (lf 1581225) (lf 860268901815189512) (lf 1581225) (lf 1581225)) (node (lf 1827031) (lf 1062970471157170268) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 7748542345840383574084) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 8265123208911926280208) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 909832138022010900) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 738667310071709708) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 134148204068944) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 10939924496) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 9298140883638609985564) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 133605361377491) (lf 105014769614890) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 1098959680724336660) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301723143) (lf 12885450816) (lf 5301723143) (lf 5301723143)) (node (lf 11289668611578869858322) (lf 138553498501216) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14564384921) (lf 1099000917913403462) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 846774593460338738) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429659287) (lf 7084252365015470014480) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109979) (lf 122604673957896) (lf 138001260109979) (lf 138001260109979)) (node (lf 843877) (lf 630578719991365640) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 972885278631592004) (lf 3326221) (lf 3326221))) (node (node (lf 778273) (lf 6715371531134182948888) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 1099000914557960212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 909804095912099852) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 1098999263142936668) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061023700435124228) (lf 13087473688) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 7896026211044618059816) (lf 57727112241189) (lf 57727112241189)) (node (lf 5570600981) (lf 1098983324385181746) (lf 5570600981) (lf 5570600981)) (node (lf 13872528070710259417176) (lf 8117450188125295378468) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1140957193) (lf 963877534318641198) (lf 1140957193) (lf 1140957193)) (node (lf 12013838485) (lf 9298276008120105762874) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029675162) (lf 122609640030288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 8707746011679214305340) (lf 2105535) (lf 2105535))) (node (node (lf 88520954912905) (lf 100065222246416) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557187741) (lf 860280996711710732) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 8707664918298619166728) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 9002956972751445442630) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 138548666662936) (lf 1237135) (lf 1237135)) (node (lf 12175328519691862294538) (lf 945860936114782244) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 7969732111551181389844) (lf 16040943823) (lf 16040943823)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 8191210140627507527822) (lf 8265006119719660945432) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314768011) (lf 1004423674189283364) (lf 129207314768011) (lf 129207314768011)) (node (lf 1076488969238724782) (lf 7231871355800711905300) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11342520455) (lf 927848735823216664) (lf 11342520455) (lf 11342520455)) (node (lf 7046766629) (lf 9150512894450206359592) (lf 7046766629) (lf 7046766629)) (node (lf 7852466245) (lf 909832140706365500) (lf 7852466245) (lf 7852466245)) (node (lf 17249018101) (lf 945846087204864036) (lf 17249018101) (lf 17249018101))) (node (node (lf 79724190736521) (lf 864791194952532022) (lf 79724190736521) (lf 79724190736521)) (node (lf 1351829) (lf 8265123235300205346880) (lf 1351829) (lf 1351829)) (node (lf 68725987057755) (lf 122610311200848) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 891816087292264508) (lf 2023663) (lf 2023663))) (node (node (lf 14563877001) (lf 119856431841296) (lf 14563877001) (lf 14563877001)) (node (lf 12953559197) (lf 1004411577950584844) (lf 12953559197) (lf 12953559197)) (node (lf 1597603) (lf 8707709954294892953608) (lf 1597603) (lf 1597603)) (node (lf 3309861) (lf 1062958370959196230) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10805780625) (lf 8264898035527627112476) (lf 10805780625) (lf 10805780625)) (node (lf 1062970471896088716) (lf 891817740720455718) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577896691) (lf 7969876226739257507860) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 981874339434151964) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 117659958689846) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215151126) (lf 972885278027612228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 882796791798988838) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 981897981551394894) (lf 10403094675) (lf 10403094675)) (node (lf 16577388711) (lf 9150593984532266614870) (lf 16577388711) (lf 16577388711)) (node (lf 15101304989) (lf 1098993765584617535) (lf 15101304989) (lf 15101304989)) (node (lf 8657838145) (lf 990895279094595644) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 8265006115321614434320) (lf 14698373275) (lf 14698373275)) (node (lf 17248559293) (lf 1004392886789505044) (lf 17248559293) (lf 17248559293)) (node (lf 16443547845) (lf 9002956938666584981512) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 990907372917112912) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (node (lf 1315073083908046852) (lf 9150422815860589019164) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1071978770998050958) (lf 1062972118746890278) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 7969939277134040809492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940491) (lf 1008913530189774888) (lf 9731940491) (lf 9731940491)) (node (lf 3154452497) (lf 117661569302606) (lf 3154452497) (lf 3154452497)) (node (lf 5973401625) (lf 108858027147334) (lf 5973401625) (lf 5973401625)) (node (lf 139105067049149) (lf 882798990822244394) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537345173) (lf 83572547584016) (lf 10537345173) (lf 10537345173)) (node (lf 2039961) (lf 1004393985495842824) (lf 2039961) (lf 2039961)) (node (lf 106389051217826615441096736) (lf 129749620686943) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326211) (lf 972885277557784644) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 9298275985030361579536) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687948871) (lf 1004418175557320724) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121032745) (lf 7748479264659274694668) (lf 8121032745) (lf 8121032745)) (node (lf 3227973) (lf 9003002015344788996178) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 878304191582781456) (lf 13355786375) (lf 13355786375)) (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (node (lf 1089988771729391762) (lf 122606955855914) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 747687705076613156) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892722831) (lf 14631329882) (lf 13892722831) (lf 13892722831)) (node (lf 12550824083) (lf 8265105211006091182126) (lf 12550824083) (lf 12550824083)) (node (lf 16711884953) (lf 1004421477716131914) (lf 16711884953) (lf 16711884953)) (node (lf 1056887) (lf 945853783786258482) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 9297861653864642740240) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 74773770788872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843843) (lf 7231790284410349322248) (lf 843843) (lf 843843)) (node (lf 3375385) (lf 1062957271447568452) (lf 3375385) (lf 3375385))) (node (node (lf 778263) (lf 9150341748868272947224) (lf 778263) (lf 778263)) (node (lf 14497136836) (lf 860285396368900132) (lf 14497136836) (lf 14497136836)) (node (lf 1941613) (lf 76972793921548) (lf 1941613) (lf 1941613)) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 4362346525) (lf 8043708241229526974488) (lf 4362346525) (lf 4362346525)) (node (lf 13624713357) (lf 1062954526426628132) (lf 13624713357) (lf 13624713357)) (node (lf 893033) (lf 747678908983590932) (lf 893033) (lf 893033))) (node (node (lf 10268844169) (lf 1008913529116033048) (lf 10268844169) (lf 10268844169)) (node (lf 92919941079177) (lf 9150593959243499175976) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241689621) (lf 990896933999181884) (lf 6241689621) (lf 6241689621)) (node (lf 2056315) (lf 1062939679261327396) (lf 2056315) (lf 2056315))) (node (node (lf 79724123619464) (lf 1008913531129298998) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443220133) (lf 8043744299713359953998) (lf 16443220133) (lf 16443220133)) (node (lf 68725718605853) (lf 129755190755408) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 8117477222917199183932) (lf 1958079) (lf 1958079))) (node (node (lf 1946378251) (lf 6715398548333900709904) (lf 1946378251) (lf 1946378251)) (node (lf 1135012671898730652) (lf 122604942393356) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 8117450172732132589576) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 111057654382666) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 2483101701) (lf 2483101701)) (node (lf 15100813457) (lf 100066027552796) (lf 15100813457) (lf 15100813457)) (node (lf 61028331806795) (lf 105014501179430) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577880275) (lf 9002893894868871446548) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 1134996726765027356) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 138550679928886) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415303) (lf 1004423676336767044) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 9002893904764476096550) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 981902379597906006) (lf 14161207443) (lf 14161207443)) (node (lf 1499289) (lf 9298276025712291807322) (lf 1499289) (lf 1499289)) (node (lf 1826911) (lf 118754235899992) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 1098981670956892220) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 8265069165716397735952) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 860285395295158292) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 9003001974662858768392) (lf 1892455) (lf 1892455)) (node (lf 3178813) (lf 118754235842640) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 1315106069256880132) (lf 7896134290838605381660) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750412305) (lf 860290894329774122) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980582645) (lf 8117540251321749930004) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537279629) (lf 12214255651) (lf 10537279629) (lf 10537279629)) (node (lf 385041) (lf 123159664394326) (lf 385041) (lf 385041)) (node (lf 8120967257) (lf 1004423676470984774) (lf 8120967257) (lf 8120967257)) (node (lf 141304224653501) (lf 93465468338218) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910023) (lf 7895891089861657165840) (lf 1677910023) (lf 1677910023)) (node (lf 1116998272919339160) (lf 1004410478170505224) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 141302345474265) (lf 134155384815720) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293449) (lf 1098986069003206724) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 7084252369413516525592) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106338197510) (lf 990873288258060308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 9002857861673805905932) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 990910672257384536) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 981891930814890000) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 117659019165736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5973368901) (lf 1004410480989077554) (lf 5973368901) (lf 5973368901)) (node (lf 9150697582724241866934) (lf 7231970443788607258660) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706439) (lf 16644333688) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 9298023804341949300790) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033349713947) (lf 122609103339594) (lf 50033349713947) (lf 50033349713947)) (node (lf 974943) (lf 1098976173398556722) (lf 974943) (lf 974943))) (node (node (lf 48929945329673) (lf 7084306408210998558736) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311931) (lf 1099000913752653832) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 666607518621007880) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 9002920943954426413126) (lf 3391773) (lf 3391773))) (node (node (lf 1319055) (lf 102264782405656) (lf 1319055) (lf 1319055)) (node (lf 14497120392) (lf 891817740586237988) (lf 14497120392) (lf 14497120392)) (node (lf 16980484325) (lf 9002956940865608237068) (lf 16980484325) (lf 16980484325)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 6509830169) (lf 8265105198911463276568) (lf 6509830169) (lf 6509830169)) (node (lf 15906611397) (lf 860280998456541222) (lf 15906611397) (lf 15906611397)) (node (lf 1056849) (lf 7231970434992514236436) (lf 1056849) (lf 1056849))) (node (node (lf 1138699) (lf 13087506460) (lf 1138699) (lf 1138699)) (node (lf 10994736881380318601250) (lf 102266258800686) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12544308438262711205908) (lf 909834889686761540) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8255332443) (lf 8117540260117842952228) (lf 8255332443) (lf 8255332443))) (node (node (lf 1204243) (lf 981886984287633466) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8265123242996786741326) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 134148203995216) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 972880879511273532) (lf 1056893) (lf 1056893))) (node (node (lf 10537361555) (lf 9150368766067990708240) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 105012756545548) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 8707773004689676255240) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 8117513259410799607882) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 117658213859356) (lf 319523) (lf 319523)) (node (lf 100949364644900102929465358) (lf 972868785353195558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 7748542319452104507412) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 11274838056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 136351925076026) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 122608700686404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329235005) (lf 91266445082662) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7748434236364146507923) (lf 1008926174237950042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688375) (lf 12818645087) (lf 16711688375) (lf 16711688375)) (node (lf 778319) (lf 120959097700444) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 8117459212916736180292) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 8265105194513416765456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 882810540257738772) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 666609716033650700) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 1062970465587003472) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006706695) (lf 107214866432035) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 8043744272225569259548) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 891817740988891178) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8707854076080038838292) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 12483584058) (lf 3154255887) (lf 3154255887)) (node (lf 532497) (lf 136354072559706) (lf 532497) (lf 532497)) (node (lf 15101272279) (lf 1062958376529264710) (lf 15101272279) (lf 15101272279)) (node (lf 139104664395965) (lf 9003001993354556440618) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838921751) (lf 6198808649475800924176) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949019) (lf 1004413776705437704) (lf 67623924949019) (lf 67623924949019)) (node (lf 9445746397716005191840) (lf 6051162634893771505672) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244301) (lf 8707809066472044118084) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 9297861658262689251352) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13893165191) (lf 122605479460884) (lf 13893165191) (lf 13893165191)) (node (lf 16040960235) (lf 8707745985290935238668) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 1098997064119681112) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13745036271621) (lf 878287699444989976) (lf 13745036271621) (lf 13745036271621)) (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (node (lf 7852499027) (lf 1004418177570586674) (lf 7852499027) (lf 7852499027)) (node (lf 113643749955258445950943320) (lf 9002857874867945439268) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9346855575561) (lf 16913031292) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466517) (lf 8043744288718243676218) (lf 1466517) (lf 1466517)) (node (lf 121510733439131) (lf 1099000918181838922) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 1098976173398753330) (lf 2105591) (lf 2105591))) (node (node (lf 10330573015638421438472) (lf 8264898028930557345808) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1423205656064114716) (lf 1004392886252634124) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1925351) (lf 738665112659066888) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 1098987168514834502) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 119856968712216) (lf 1269903) (lf 1269903)) (node (lf 12175328519692063694914) (lf 105014366961700) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 909391) (lf 6125057704176870785044) (lf 909391) (lf 909391)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 10805813401) (lf 9150593950447406153752) (lf 10805813401) (lf 10805813401)) (node (lf 129757137682628) (lf 860290894061338662) (lf 129757137682628) (lf 129757137682628)) (node (lf 7852679219) (lf 7305793440084505690132) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885902347) (lf 837759151358033948) (lf 2885902347) (lf 2885902347)) (node (lf 129205167055019) (lf 138550143057966) (lf 129205167055019) (lf 129205167055019)) (node (lf 65426781003847) (lf 107758515519556) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 9003001990056021557284) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 1135014320964337722) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503480342) (lf 9298167932724164952142) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16980353243) (lf 1004423677276291154) (lf 16980353243) (lf 16980353243)) (node (lf 8658034785) (lf 1098981670956695612) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627475) (lf 9297996761853464100880) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 1062972117002059788) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 74773770665992) (lf 6778560549) (lf 6778560549)) (node (lf 3227955) (lf 9003002010946742485066) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 1368227) (lf 138548935098396) (lf 1368227) (lf 1368227)) (node (lf 131405532717199) (lf 105014501376038) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389599349) (lf 990873288056635412) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206980094371930122) (lf 927848736896958504) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1071961176664260750) (lf 119859653066816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 1099000917779185732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 972868785957175334) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946361877) (lf 1117015865977405536) (lf 1946361877) (lf 1946361877)) (node (lf 1581209) (lf 1004384089891045384) (lf 1581209) (lf 1581209)) (node (lf 1827023) (lf 1062972122370768988) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 7969903274725300846660) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 9150566924451595370512) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459221259480481796) (lf 1004413777510744084) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 9002749775282748817420) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 1099008059235991632) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 9664225296) (lf 4765048839) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 9150593952646429409308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410953375891) (lf 93464864358442) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 9003074038853966594068) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301985295) (lf 13087801408) (lf 5301985295) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 138555109113976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136903762043033) (lf 111063492853834) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445872513900345000124) (lf 7453367409167124955186) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159251) (lf 7600761199080276983824) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 1004418174752014344) (lf 138001260044443) (lf 138001260044443)) (node (lf 876645) (lf 7969624018563054534664) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 9002983993249698086980) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 6862945483724127797272) (lf 221207) (lf 221207)) (node (lf 14564253893) (lf 860278799299035172) (lf 14564253893) (lf 14564253893)) (node (lf 16040943787) (lf 7748542315054057996300) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 1099008059235991656) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740061028098481635332) (lf 878297595049787416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 2751782921) (lf 8264961092519480180776) (lf 2751782921) (lf 2751782921)) (node (lf 7852417045) (lf 1099000916571226162) (lf 7852417045) (lf 7852417045)) (node (lf 13872528070710125199448) (lf 882795693897973796) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 44531361882121) (lf 1008913530592428078) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443138213) (lf 7896134310629814681664) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956933029609626) (lf 118753631862864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 9002893916859104002108) (lf 2056439) (lf 2056439))) (node (node (lf 10268876937) (lf 102264245534736) (lf 10268876937) (lf 10268876937)) (node (lf 139101174472891) (lf 860290892316508172) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925315) (lf 846751502105542664) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 8117540278809540624454) (lf 3178789) (lf 3178789))) (node (node (lf 1564823) (lf 7084333434206809341976) (lf 1564823) (lf 1564823)) (node (lf 14698537163) (lf 1004418176631062564) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 8117306064141126238228) (lf 16040943791) (lf 16040943791)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p28208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeec848504f8b7e413a6d7c5d51b5d418e1169062a0ab18dc82a50cb8b32093a81bc3af206d0af61d082bc85870e84161444b8a7e112a150c24105410a9612082a48547090415144f98a7613e2204c3b90811111629f8444888714fc22144498a7e1122194c39f0651118e1dd846286d30e741b44363873a0d8a1b0c39d06c109ce11f827284df08fc1374275847e09d2153c241054d11ae1dd846a88cb0eec232426d847e09b225fc53d097d12f629e84bc897714f425d4fef873a3fba178c24305e10aa612082a887bb0edc1ee4469877611a225bc53d096d12e629e84b88aaf14e42ab45018a76140227ec53b09f913ee29d84fa89ff14ec27f45558a7215522a9c5390aa5156629c8558a17b0edc85e50bb89ba42ea84ac5a5209942161dd9084a0f3090483c45878b0e42521c5c2230715406629e9018a193044c0348270a18f05c4862c8070ed320dc3b442bf84da09cc2dc82be8fef20343fb47a9906e1ea275dc2270225382e7058ebaa187088c1d450c184520ea285fc7110572081a85ec06f0b7e0f7285ac0ed01d2009a755c5310e4e1522754c72709a2144c09f90a1208e42d2706ce0d08e2122c2438e249c1b383423f847b1c4d383672384931ea1119e1dd84669c0f381c75584931c19381e24584871c0d382e85e8e0b09263aa285ec47f08f6381a85dc15d213542e611e8043210e42de2b68254a16b083c1b68191036d42ce23f8f52a163124c23f8f54a15b1c7c29a90a908b21fec3fe884d108a200c3f990ad20d142be0c88535215211643fd87fd109a21143b687f3036e42b60ed84a68eeb1f043ba50ab85ae25a2854c1950d321164279454d8a621532262c4cf098a2a22853c4d3099e131450b50a59eba39442478fcea147201c41ac8371069428629882110a2615226aad0a1214606c40d98d54a14735b40d68d60a14335946ac81af1b0501462d58050a13f39647b2847d1f8d119e31b8466a13b425c51e509b8a7a19a41ec84bc9d77384475d847d1d5d3c865ee8d2908fa32fa70ece1d1e4211f477f4467826a119a84cc3b90bca162284bcac306da2ada84ac57b003a09ca1b2c39d06c9424e021806501293f9650c8fe508b22c9a848c12b08d1423e8419086a11b006c04a508b8a7a14e4274508985e2009c14e81a306cd421e0328272a10b14ec29e8462a10716f42dc871085bf08ec16f50818d420d9283fc3bb08cd1d3e400874e9e733ce47a1842d1e9d0d9e1ce8366a0fb0e743508366a0f7066c0ea50798bca02d415342c187420b0283bc5910b9141d64b582cd12dd41ce15e90718c0617fc2c4506f82ba12ea6d7c23901460a6a3e4c8010f911d8e40087628ecb1ed43b2405180a209526c7cda51b5e11ec6c7506da0da124423c8da6a0db369423f8daea0d715bc2b886ac9fe716fc7f95069899e1522833c7330ab1419639982310751418e072811087170e2c830c72d0751417e38d83a4a0bb08b41d4505b875a165c1df4ffd8b2a3ff282cc3b70a7e14f41ee5057845e40fa2adc7330ab51e6e0518298822b20f43cd410f822a07bc087499185920b4c4c8455b8a7208c42ad5055826a11aa18ec3970639414e01883bf00f61f163a587c4a0a300c41df406b876e01ac07883dca09f0c8c7f9504d80920952825c53d02c6009c0cb8206a09307c4101810ca08f20143b7c8450edd411626a900ca0871a7434d8588a08308b481fc0e50225095611e825484e308fc1384ff3847e3fca81ec22d02291e7629f80f10f39111e1db82c1088e01bc1ee503b8f7a202e406880aa07314ec1ce86ab0e210766072822d0215075e0eb81eb03b1207e2b5881f0bd509362c9824ca06f16d402f83d0a06b092c819c07d107f1e043a5c83f0e9540c60b4807ea05f03f405e502d90421e0a815c17120531fc44268766a04f0a2412550258d6617aa811c02b01fe02f2810c7390f85207e40f883d1021093e11a8035049d070e11a824e837b034c0de81c3040d40761df85eb0f8e208641888208f2740743c9501f850e092a3ebc7d7203b20f43e1417d8fae20f43bf417982fa05e4103501b8b3a093a80cc66d02ce12ea80bc21103d215243bb884d100540563eb883d0ea5404e0a9865902ea404633e900f8ed6203441c500d872e054432d831f0cfa1e9c4268832a0171a7c27e50098152034a803c5390ab540162e785ea824b049c09282068f3b181422346e587420afa371c6e30dea1b92003c00700061e72801c53f088d1f4e40087d28f9b20f43eb47398e721f32800c83d0f253ffe3e787d89ffb1ad42f54ffb82ba081a40cc00700021e862d883ce8e7b1cf440c47418e821e823e7c73d0f9d1e762e783fa8f1b1e3441f879c9ff317ac3eb883d103d3fde41f878c8fbb16ac2d28f6685770e8415d47458e8a1f723cac78d107e1e527fac71d0cf11e2e41e878a8f2f1e7c418879682c705840b2802682b7058c0af802682b3056c0ac802687530e6c1d44ff380de09ca7f8c53b07fe111a7f7c37d04460ea250cc4d1099e130c50c4fed83da07d40ea4feb83de07dc0ea424b846a092a7f4c6fd0dea066c1b24f2d8c2618547964fe780d201b41034997859a0b5c4cb4fe59fca133c2628b209fcb2cac2618b229b673f947f3802b005e36ca7f3cfe51ac600d46aa4fe5805a00cc01c8d569fc716142c180870116009a7f0c21d0749) (q (ReplayFast.packedGroup 6 0xf141f551c7834e1aac27e51738e3245ca8e2c0e101c6009a8e1c22b21ef1cac87b51c1846220c28dfc22f200d467632e8157063d3fbe16091130df23fba2c3c0e50b0e467482051bd8a2a06e28ddc1530cb2129a8dcc2db0c760c528dbc44d13e546d62a691b30f5b1eb440745878656442c83180a90482039411691b507521bd437c82c10b0e410401f8065210e009c2bb82a7033e0b9c1b251b5a216418c05480e506f6444c1538577210e410286dc2110326142486d8548a367054432d831ea36346c456c8509147d46c62838515147146be0b384bea22f085c88b51ad8a0e275a85fc693217d46ae10b8174a353196433c51a782a2054c55351a582a2467a8d1c197039d4686099812f040d467e38f821709aa445a8cec6e50576180c19e832b210d466e1c49060a333066c1c081cea32f0e740cd8206a32b0b9c84049c3819e043a4d8c9b108a6114458e49b1938611344d851938c0a03c4224519181a205240eb516b82ae45aa8c7c0a92315463656d84531315462e2ee82a4a31314ac3705187833642028c2c03f01a545b6302916ca3070aec0fe8328a303178c153517f8d261afa8bec4370fc71f8c40451758a22085c8ba517b82ce12f28bcc15d097945de16a8a74a2eb13448b9c549215e1af28b8c7ad0de542fe38c90bea2df42d416044fb87760ee427d516d81e20b028b5c65d063945a63ce9079219d459e271855a880b10140d284fea04b0ffc8b34771a04a1dc28b3c6f50df213fc0fb9002a207440c0dc51658b220efa8b1d1030d79458602380d2a2bf0574829515d83ee13fa867c0f1219d456e1df9159817a1d743e551578f960efa897c39d225d45561e98442a2a7018c04a5151a15e15228a7c1f7022543be34f90eea29b0f5c22251398422134409f91392141452e83c841ea2931ff4402514780e60faa8a2c1ef0751450e3f888030a99412e06280cb8196412a8a0c1970332009a89fc19f040d41861169060a27b06740ea513b8a9a44e68628176a26f1bdc37f86e0a26b1d7441151338e561a8437051318cca1c42897c6a506ca18c63188710a0f7088c83d512d8b9244ae39e8780a2531be416051278f7a4496405854ca2471aa41b3512183220db40dc511f8a2a1c642a550c18e5a430288ec5dd05453fee29e8ffa8f7320bc3dc511b819e4402294c72b0a5144660ce90eea22f15348628174a22b1cac29290d4a2270aec16085ff054d43a6292872b21d144463c487caa21f0e94869817481bf037c21c510d8d561402885c09120814426046822702150bbe35282eea20f038c08942ef833e0bbc1b451058812108a881c77510914406048810ea1ff039c08950fd83de07f40c450fb811e3aea87cc06504e142fe85f854a8a5308942948558a1ef14942ac50f5833a13fa879c5f7086d43c60fb810ca1df0ffc27f50ed8b32432c875d02d0bd543a61188558a113089484450e7834e1aac27f50e587a61112871c13f036d4386108854aa1bf039c08850dd81ca1b9286dd047037143660c981b8a1af40ec2a547c18e4e1f0286ac22f0ab1434e3b587bca1a3064c349845909e5433e30286e4a19b20bc42550bf8d7e42be4178804a15b138c854c22b200d423e06781d0a113149c2ac5073877e1f243bd50699022200a833c3dd07d5018e0308063040d07a60f48814a0bf006404a505387a612f2828c5150a9140963b48174a03b02e4087501b84864222223c3a1088d405e1d090bea027143485741bd808e06f27f2c531202d3f861d6901c857f08fc15f49918cb242b242ad0a71fc9214e1d0907290a308fc847484f875a414a426c4cd2025211638f906890871654812483d8a6642a241bc2d5132120c629c906690570e4c82f480d875a41423cdc5d50f351e861d787a0900300e480d47ff8b3a070a126c23504990b7611d82dc848f08d4123429784720a5a14dc23905350a6611c82988a9714c42a543cb875e0f2a1e8c3af07a10c7e1cb831e84bb08dc12e425f846e097a1fdc3b107f50c861cb832086370e5c18d4249846a0922170c23b05c11f061c98fe0874b0e4c1d243bf875a0efa1e6c3af07990f3e1d783ce886f14dc21b47798f821de23dfc7c10f7d1eb63e087ac83d320340f44773901a1dca3f2c80d0fc91ed640687fe8ed720343b5400d8f6a00323c4c7b50f111d763da875c8ea31ed43a847a58f6a1e923a1c8010e851fae40087ea8eb720043ad4829905620a23f1c82b0fc51fbe41b87ee8feb20dc3fa482f908a210a3fec8450ff91fb642287ec902321344084747909a1d1a3fdc84d0ff51fc642687f08fc321343f047a7909a1e9a412c825105d1ece41287b28fd320c43f447db90621f6a3d8c8310f611d5e41887568ad720f42b54737907a1cda379c8550de5212e42786f2902b214c379481390a21bca408c84b0de515ae408856a8efb20542b5477b902615aa0f4c77b03d11de63be81e88eef1de40f447478eee07a2006c74700191d0e3a1800c8e7f1cfc006473b8e76003239bc737001913ce29984f2894714d425144a78a6a129a252c535094912a629a84a8886b14dc21a44398a6e10e21fcc3b107f10ff61d883fc87ef0ec41fb45498a6215222a2c5310a89151e29885469d57087475550b9851e42e2805c53b2015424e1479092a10f08fc843506f8a7a41ba84cc241213142061ce9080a123) (ReplayFast.packedGroup 6 0x2d9401781c310862f7c668877f0f0e1f343e48cc1196610346848ceb085a02741fd4cc18f4200bc1df4c3f972e2d9461f8ceb013a33043c3875b20463422817c3bf1965330686587a0987f1e845cb859916ca00bc61f8c6519823ffe142824a9983026c3c3875b205d20662e885cf18ca30fc6754007885a001c7ff8818982f184c6844755817a1d543a5807c9813210c5ef8b5118ae03f461f80bd013a33025a0cb7910851e863d08b41051a210a5fbcc1717152fbe30a8b58968347e460447a1873a0e84421839f04de15dc13680190552482485b8be300aa30245ef8bef17d6477c3d08b411812080c0f89213021641d23d0c40f08362fdc5f98c0f0b9e10b405187a1243f3ffc1fd521d8eb647d285bd0b7108541d61d0839b051641d2904c843243a4824604920923f127fe16782d713fd487642183bd17be0faa90ac09b013a314c61f8c96a42703f45ba520f8bba0aa2906c7d30ef51e4e3c983bea16f0e7c1d0826d001e0e7c1d090b704dd2de61ce839f07420a8c5bc82a0a4130a3c8ef5205a40a164c2c88beaa40b32cc2cf8c08a4030e741cf812905e147fe0a991a923f7403c0b851f98c2a2fda8fbc1c9029547962d086d30ca944b627a8462a0ef00f483b824aa24b016c03f50778f021cf483b502d8522477a7fcc0a90551312604d80bc988b2f7c1cf83a10b5e16c413a806516a130fe1ce83a10bca02d41544c2f8fee2052615c02f0499309e89287aa9783340c0d78bc0984709d42bc82f0983f164c896824c982f18545cb4bdf873e0e845d4c5bf00de09d25bcc577003209d25a2c1c70dbd210e61f8c2323f62f7c421803516f2106c6228599182e307c7fc8c3f184647ec5ef8843006a2de420d8c45182e103c615802f168a000c61783fb085a0f846134843985e30fc6118843188a106c2068b79185602745d487870eb6306e08080bc9753306c9028ba8908730fc61191fb17be210c5bc840f1856307c61dc599038640b48024c1fa3ca30ec60d8ba90d66307a421cc1723f62f7c2cc91e51876306c5d490cb0f0620842f58843183f1ae460f83111891479661791fb17be30fc6118417081610646228c2b16f2305c01a90cb013a478e3bf87870f9a1d6c1fd8451017930fe8fd8bdf186b167c01e921c986316c41e54c1b983631242498c23091630d41f28b45092230ec20c8b79242a1e1c3ad8c3e983748248fd8bdf007230c460d8c3b091e12146118c3507ca48043c38763243e050a60dcc31241247ec5ef803923f248543bf8787022a1d8c0a191e323ca0c1417c8689183e306c1b6837305c2158430d920f0ca947962c585a7184648543c387c923f62f7c01c83bea3c7482461891fb17be00e490a87870ec6050c61a8489184610645bc81ad23fd30fe2058c2b185e02748114c31a3f62f7c01c813f186230d424284891876308c90a84190f0e2de4205875b185602740604c31860a307c17c8c1b027e05a48fd8bdf0e0a1bf41cf839b0d120d3c13b91d30f0a1ecc61f8c3b091e11e46118c310b4e18ac32a86af0dc2478c1bb4c3f987e05a434491fb17be0c1460f839f07360d3c13b91d30efe1ce43c387c923ee2d1491387831042045417c8c1b241247e48f28c310c4a0b841b7920d08fa484a906d1fb17be164c90651e58c56479432a84e90a36118a913d1fb17be00e42d385a11846416c62251f78d120f9461f8c23091e11f461d8c310c56489c32a85a123ed489e36991f6a44b186c1705215a3f62f7c01c92150385484e9098c22a43f06c48ff5201968a47ec5ef828523a547fe1828c1ea3f347fc60f91f9060a31228fcd1f91876124490051f9a3f2487c9128c4909264802912d1ff183e47e4911c1cd073a0e6c910c6d7071d47e68fc92211846105c5bc9201027207c40fc839b187607440d78a32a44347ec5ef8c3f0b26480401c921da3d6070a8ffc39b240204e40f881f906d647fc0e78b79035a28ca8ffd21d23fe306a90ed21d05f2312290fc419184548761b591fb240204e431d8315240e11fc618521b86e22ac2900cba906060bdc60f8c1b240247e290cc7ab0ed605c290bc7870eb6030290ac59f18461664909c417188948461c68a32a41f47ec5ef803903861e0c4109211183e06c461d86d3241d484636a920f988a483660b85eaa41718ac32a5209823e04746188c1b240f0e741cf91f3826a18dc1784c178ba247cc60b5205a3f62f7c0e1859d06163122901d1f101790016001800505361e5c1705201873a0e6c55891e3a23a478a8ffc39d07362ac48f191fd873a0e848f351fb840607c40fc830106120c1c60f8c49175247ec5bc81cf035a124c611805105262d1408580fd12b147ee17a8c1b0602307c1ce820303e20e841cd91fb052647e488e8c1706a62a5c55882cb022625fa88ec39d074244728fdd09523f330fc8fbc60f188947d604d80c0a3e70e741d085cb0b9e0aa405a8c2aa3e31d5c3c151efa3d6092a8f6c24d23d71e1c8f4c7c9077d479e05482a0a3cb126c2558c2707a316c402d83d0a0ef16c483b51e386a6305a8f0c62b2121477e1cf83a123bb019413651bb899a46ea8edc3950d2a20428ecc7a70f6d475e120823f0579475623084be8c6318d431846bf8d2a1afa8e9c039048d47460ae8188a39f010c01351cd815e0294211517d843603648be854ca397033c11081d4a393))) (q (q (ReplayFast.packedGroup 6 0x15842ae82df0f1a097212dc78b022a2ce20e6c79317021c1463682b1039a0c1465e41cda3fa314c30f8491195607342488cab0b3a001c11b839d07420e6c1c786d9197217445168801119a04fc3bf89eb0ad60d0c12d8a648563001c5c091fd0d650abe5b28c528357027c3c9870503562dc42498305174106ae1ce839b055e2ebc247849318f206ac63e42af855e0ac416e848f17a50c66875824a85bb0abc1588bd31a6e124c9118d4a8563001c13e85b305620c645e682dd0b3e00f41d68007046e187c125877f0ad617542098bbc8633123416ec30517b50ac62478493056207341828d4085630e741cd838f05621b5c36a860f1a790ac61cd839d071e350436c860f1aa10abe8fe839d07362eac247849318c231ac0d5c1cd2441027e3c9809f19022dfc0d591fd189d06ae5d9803d0b3e210c3bf9001000e08dc0d58c87052f0ab43cd41ab891e104c647409f8f26027c61a8b80813f1e4c3828b55176e31b418a809f035607fe65c860f196506ae0ff85a118a60d4c08e8007073a0e8413c82ad23a629e43bf8345022a489432a409f976e001c1ce81f103f20e84357809f197207fc3698c531956074c1a981b11481027e01c8b330b32210c3bf87850f06400408a87b31042027c6298b490f41027e08e800707220d4c2e8829705360b841ba837705ba0ac4157809f0c42188c39281ab063207a25aac03d0b3e210c3c387c915f52d06167825e95f7167c01e83be95f317442f54a498f7e20ea3c9c70517d62dd45ac879294632be457d850914911e4e3c98ba50616304c023847b090e12345fe8c01180a04ac0c191f68f272fa45f381f103f204e418a8a310352074c3c9848918011e4e3448b410d5e2d545b58c0f0b2e00ec1a9841317e61e4c6d747a585c21e943be4b6b8b421954315847d17f92d0608e8b41181e07fc2d086d317c619541a9861b06ee0b843d7c1150f5d2d065b585cb0ba22d025b5c59700763f82518ca3117d129061568a4096cb0ab40034a31800e0e741cf83a123fa2f8c1a98aa114622a5c09f825913de0d0c5344ab986e62ae25accbeb06060c145d2849318252d565f187a116a315bc5a5c57d0ca92d262e585ea96831e845f14b3984ba159416f47058e0a0bd459c82f918252ce638282f517d6481c23d8bfc8fab1e2c12f4705848a48143ea82f70e0a2f4c24982f91a95210e1258279000d206601e91ee8fab1c1465947a1873a0e847fc4705968200f4003827d23d91ace1568c5283ff0e741d085dd1ff1001e5aa81ff000e1e8440c859310860e7c1d086b30e0a343c63982490efe1e1c39c875b0f922ce43ea8b5900ca09d42bc920116920efc64e4b498836105c5c58bc123e91f560ff87051a1e1e8440c8593108609243bf873916721e1c3e4874f20022f7c66286b3046a016c660807d193a1034167879b19bd1ace0ff87a11032164c4218bdf0d6601cc017824b0efe1e1c39c874f0eb61f2466087d51692335c649841b18122e125a4c5b100b601f422883ce8fab1e8401781ff10862f7c6628d0f193a016c20d807d01fa2e2a359c00710860e741cf83a10faa1c146398b590d6631723eac00710860e741cf83a10aee15f413a801b00ca0bc45a547058c2a2062359c2a900ca007c61141ff8c1e2062003c7a11032164c11a884317be07fc38281f90e16001c3ea8b49081e106427f8b65075e16c45aa824b0efe1e0c4108b510c1a337c68185cf200a15ac35786b30c36189468a8cf90b4e118c32a84db09792d4640c87d51692106c5a84b658faa2d2420d881910862f7c66b860d19892d5640c82870f412d2640c860f169220645a8c6151a1d2d265fb8843205a001c3d088190b260e741d08bef051203f412587870eb6312405e8b49012e483a5a4c0070f4220642c9884317be2df462b8b4918ba016c14480ff20691fe63bc87f923751f5640c87d51683185464e47d5800e1e8440c8593203e1e8440c859323d50936144824c800f1e840178035007a20642c98843000e2ce43ea8789049209dc8ef8b9708362d3259cc84310321e840178c45006a00f40008bdf1672324c5c08415192e2d0464e4b39908620643d0802f188a00d40008bdf083610345c28b8b16822e22003c84310321e842c9800723be09dc5b28248800f1e840178035007a20644218bdf169a2ce45a88b6b081e2d640038b54972f40b459c4b658f4200d401e8819172e2d943078b9c972f20643078cb896cb1dfc39c8819081e183c42188190f4200bc622800117be335c6878cf1168310b41e748199032305c6a2481990321e8401e80351966106c5cb4819908620648ef82770f42091c3c38b410f922e5c811841b205d2d065a08c6501361e8401a87870eb602f40808d089033210c5ef8c3f1032351420d83ea90332d9461f9023103232cc66087cb0f121e840178ffe9033206461f902310862f7c6688b6500b61e84017840f1a1233ac2168b4118ca028c1fd87a110860e7c1d087df0fb21e243e7824b079e09dc2d7826ea0471e8412292050b32106c6a24c3f96ca2e5c61f8d452046157c83a5023972e30fc6a287a116ca00bc81185cb216e31942ea8ceb081a32cc0e19111198142de3d0802f073a0e841548097050a03f4901824aa0eb210c5ef8cd100b61e84122855d240a10346848ceb085a027490f83cea04730fc6a28b970f42) (ReplayFast.packedGroup 6 0x34ec82a8a1318f610641ef83e51a9208ec2058b9b1a1a33545b48cef075e016c04e842d0e7e12863ed8390893f353c10281f31692348c23b84711a7634c420c83df07ca2e6c686810d19aa2da407f83c9085a102c67743c98a7a14ec29f89ab08b226b207dc0fb1a9d072e3fa87768207054c10b84cb0e32431c2a4407b80f632dc5be875e81f7124c23d8b9d17ad01ee07d8d2316aa116408180fb1a4601ec6a781cb19de1d7c102853903e614ec29f847f08e22f5c698818107be3354686842d162e1064229810d1359040e07d8d2300f6353c23b8d3a81f72d245eb81cb19de14f429d8465210a006c2bc905919aa03ec466807b1a9e17440e58cef07222e6c20c8b8a81f714ec29e8465003642142bc905919aa01ec6a78b4917ae0ed482a8c7b023a187c11d85d10b2a072c67785cf07622d543a287db0ef612441e48d3b08322e6c04e80330e7d01ee5ba863b039633bc1d88b55166a14e4297853f16e234c41f28b69170a2f5c08f802d0d120f7c6868cd50942127c216805b170e1f7c3ec87510f9e01ec1e780f5020603ec2b489b1001a19ec05088350eed2e1e5b88d311a1a072c67783df19aa10b42e885cf07ee0e442758b9b083234ea5c2c1830ebd2dc63af8b55040207cc260849d19aa0f8436bc30b031117462e88b9b1a921b5c6918b4916b22f5c6a7841d17151b5e2e88b9b1a92107469d8d490ba22e6c23a841b196d17466a485d10dae34ec5b88cb716b211d46914b718dae34ec05c81cb19de1d7c10281f30a7614fc6868b591a4613ac23c8bd708da34c40c083df16d2043466a8a2181fe10b44d646d78dae2e143698b710ebd17466a48d4f0ba234ec5108b491a46105c5de4a219a9e2f5c509c4930daf105c65b45d19a9e17445cb46b9817210822e8cba11a9d072e29e853b0396348c29f85d10812007c23245d18396348c2be90848397072c5cd8413081e28820e5c75f14262f5c0a38a1317ae2e1c6a485d1039634ec36b8b550a761ae41868c908d731ae40d9845914b91b5e5098bd7170e072c2e887030df60c3437041cb8ebe284c5eb8b870ba22e240e58bb30dae353c2058bbd88f632da5d9c5390a7614b25c4cb710e061bec18986dc8ba32ebc633875f14262f5c5c38d490ba230342cc803517122ecc5de86af08163f8465b4bbd97662dc629c853b16e12ece6488d4901721c0c37d81f303f634ec37081d50d7206cc51f4b898ebe284c5eb8147006a2e1c6a48599175e319c04d85d117121d4c3ad90010f0e0a64164824a975f14ec29f8ba5816a17942044b89806a284c5eb8c49171232dc5d28b6901fe34325d2c75f16aa0604698849d07c233525c4c5390a7611d423d8d3b1a9e1b5c2964b87881a1044510ccb708ea34ea509c47d196e102c23c8d3a90ab0064069475f96aa1d7c69188550a7214ec6868459089a286a466c42d1a19215629d853f08b2283a3afc8cd16922f5c3af8b9b083228823afc53b210a15f429f853d08ca007c2048cef076215e400d905919aa2d245eb862b1a9e119c63d823b022e14e44668a130d5e14b40d488551a6200cc04e81430ebe1cdc02d8493170e2da242ac85516ea2d5422c85390a76130c50d485589821bec3848b890d1a2f5c42a8b9d9692348a509ca131a92184c6864b7b906a19f242ac5390a7a14ec27488551a61284e4668b7b082e284c65b86d31692353c23d8d2296f72dec5eb4b899a9e122c6984b7b919a105c510cb7b196d284e4668d0d083a081429c81f30a7e284c510844f02222552466cb9d1a7614e429d8b89119a07cc0fd8ba50616074a5d2c305173b2e745eb8d4f1a762e865a484771a452e766a78b8b892234ea5a0c53d0a762d025c4cd3b0e061bec5c58b9d17121b7a5cec6d50606353c5cbc49117ad2e2e38186fb0dc20c1436d48cd919a2e2c50d851514392e2e284850f14412e2629c853d0c9e192c84284e91a4611b46984b8787ca32da5b8c1470a592dae5b58b7096fb2df45c2cb7b17ad2df60c18b4916fa34c25c0c53d0a7614145924b7f8cfe428c2a24b7d88de348a5bdc49308fa353c5bacb591a452d9603d80bb0eae1d325aac5390a7a2b3c5aa8d0d16ca2dae102853d03e614fc226845316d626aa5b8c2050a7214f40f9853f162211444db8b6b811e04325b2cd0d0a7a14fc5b28d3b083a10646a48cb70b2e113422989ab011e0fac85e8b69188601644274b658a0a14e429e853b0a7e2c842268b0e96ab14fc29e8a0d0a72285c2268d0c88d704ac2354b498a7a14ec5aa4b39967200f45a48b7696732ce45cd4b598c56421259ccb390b222d248f78b7696732d2459c4b55825611925a4c30706122dcc2498ba296830eec82a4b39850e2dda599cb4100f929e65c390bd16f50d9e35581a706cd28061b983711401290629885110c7e2114851867893a70e0c84048cd93a646b44ea484383d643c23d9c351054d1e8602f825e8f3702742e791e28f270a942bb82708f1b03fc0614785813a02f20bdc18502f6081a359c19d0a0118862d9805904bd0e4604e83908ac316c402d83ce8723173c1fd43758b62172216ecff70e75097632986dc84b719b48d741cd8e4206ae1d28a490cf1027e3c98705000e027c0d58c6d17022edc8fe8039023a314c0e6825d055a096a158c59d0c3e092c16f81150efd0976003827d1965096e12d877f0496)) (q (ReplayFast.packedGroup 6 0xd3617e830716e50bfe18382ff177e2f6217fc2fd060e2dcc17f830905ea2f745d68bd10e0607ec5d88369069a0c045da434d8e061bec29c81f303f614ec1b586b706a6074c36f8a30861b048c31287a485ff169438181fb0bba02a4153834d06ca0bfc186434d8bba02a415383830be10c362ee87030df61b7c2f842fd80f614ec29f82fd175e0d343aa84110bb610342048097119a25d43ba8be518c63154186916512e631424bac07b006e1cfa3bac53b0a7e176c2048097081a104403d877517f6341c650830d22ca322c4b9c7cb0eba25ca3bac40d082201ec4ba877522c925d605c81f303f62fb4657830d190607540d98101017208140f9811112b125ce0d980c0919b2eb45e28bb90b2200dc1df87758f961d740808c488eab01ec3aa88cd0eaa0d341838bba8de71dd43794755869a2f641838c108e9b14f429f85b30b622e2a24ec32304d90d3601a807b0b260bf429d853f049e1e1c3ad87c9069a176c2068409077e025c60d8ca0869b0bf45d7807b049e1e1c3ad80350c1e31a43a68c4885fb01ec1a682fd006a127412787870eb62efc679809d017a1d360808d128bd7173c04e85ea893b105c01a807b0b26093c3c387c9077e1cfa17ec34d16d20bf401b849d082e2f0239fc61519411276015803700f612745df8cbb07ca2db224ec02b006e02e43078b4919e6349465d8b6d1a660f846898cd90e7e12745b542fd96d22d245df874d05fa3494608875508e234ca3aaccf3013a2d2469280b900f61d544b983e5084525ce05c82050a7a07cc29d8b6d02160a2c07e897308b225d23aac27705262db407e8b970ea90bf61a68b69082e1d3417e8bc1860e2fb217ec07b0e0607ec5eb830d05fa0d943af8bc117991d7e04b8b890ebd2f5e5a4847b17fd2f3603d858f169202e410281f308f6121c6728b5f1a3a0efc0c083e3022233f43e1909319961ce46198bcb885a17423afc09d0136316a3a6c34d16d22efc5e5807b179a1d7c3a68cf68ebf1d7c5e6c41717da0c4c65f475f813a01ec2c8874d1a320efc08091588e9b16443a6875e979730441898d529783164407e915a977f183c03d4bbd8c1a34625ddc07b176718345fd45eb8a7214ec3c387830eb6208406085eb03522e86357852c973b16cc02c828304bd2e6e3068b5c8e7f2d24692853d0a7e0f841f28cd91a661cfc216849d14192e5e29e853f00b601645c5ccd9217a311a5c4c5dd054d1d7e29c853b0da614b40d480c1013a1d7a5c3c5b30b622df65f090bd17e12da65e28a218c2a01ea466c60d17891ae65e2860d17b10d361a686b917a22efc5ee88cd091a2ee2466cbdd00f623344d7c483179523364668bc709d62f1405c820503e614ec29f83df07ca2eec59f810d144123361da809d076214f429d905517624214232823b0af2045c00d83e520b22cfc5dd8bc5005610b402d873b0f9e158235cc34d0172081429c81f30a7614fc46686b916922da45be83df07ca04345c38cfd19962d7c21680ff135e14144d64b87869a233435c8b6916fa11dc68c80b9040a07cc1ef83e519ba04341e48b6e96fb2d245be846d090634a25c2cb5f07c2332a5becd3508ee34725bac18309d12dc60c1908a96d32d24672847719ed2d5629e853f0b6616c461690bd19852cd629e853f0b6616c4509cc25217a32524d5c53d0a7e30e485e8ccc929f14f429f8c4b217a3372235c53d0a7611aa466c34d1a862d2468f8ce9017208140f988cd195e341c2388d2d07ca0f7c0868b68919b02e41de84208eaf14f429f85b30b6230f485e8cce869b26ac1a686b88e9b1d748ab45438bba17c21a6cb59017214e429e853f084a23345aa85431a5a347c683834d0e9a0f84667849d085a2c423a6cd070172081429c853d03e614ec0868b6301fe26f422c89b6869b341c69680b900f6081429e81f30a7e134426184cf0e9a333c85e83e1187a04345b1828301fe25cc4a7834d13711d3629e853f078a10b41f6817f1419150e5ac807b166a347467e854319fa027405c82050a7a07cc29f8b71085a332c85e83e1186604345af8059050600ac07f807d14261d34286875701752dc629c81f303f614ec29f8b170a1a142c5298b1f0daa075259ac5390a7614fc275846d1a022cd407f8b6107c233342168453162d2cd6680809d0172081429c81f30a7614fc509810d07c20c4c6668c03085a00d458b83f90a261f7c3ae80ba942714e429d8b3514252d566728ce708da33a2466c0b916b208140f983e5021a2d546728ce919c62d5c46680ff0a7214f422c8505136d2d5605c820503e60f9408683df16b22d5468f8d0716d32d8c1e48cce96ab02e410281f307ca04341ef8b590a7214fc46684eb19fa2d7c66580ff085a14144d748cd817207cc0fd853b119a0c440ea8a38919b14e429d88cc966b144c4de4a138a7207cc0fd853b12c226f40ea85110daa27024d5cb59017207cc0fd8bd1177e07445e384eb0a7214ec51c88cd8a262b52127c593049d1d7e1898bf481f720d4409407b81f60c2c03d473f893a10b439f407b80f634c407d8b591a4611cc5eb473f8a7214f429f84d116210f2607f842d0791174602f85b5079d01ee07d85390a7a01ec0b481418d1213a207dc0fb028232da24fc53d0a761194842801b0af241620a0c3b51a9e01ec29e853b093e2f5c0a0847f0916124409e8d231a62) (ReplayFast.packedGroup 6 0x17f62fe858896e714641ff90250ab207ac0f784ff0e02400a2abc0d908a217dc21c423184621ccc2ab4b6381520a9a5aac6f90e021b6a5a9c7290d192d1e1178110966b11cc2458489197e2d646524a7983261e02509c4c3107a45242a34975842206da3c0c211037117ae10791208b5f0b5c4c445698e3e46a216fc61f05bd158638f8217228646ea235c11f023a31da1fac13d0d710f263f88832851f1c7c86d413d827a00148e4828f16b20f24244847d056234721e4c28f16b204f4652847319520ac629c853d0d12061c274428f851e00e409e8005053614f429d853f0792309465f847f194a0eec82a8465210a31bc08b801f0af2186c2be840919320fd45a78b6b062e0a1c15843c9851e00e42c9813d0272001414d85390a7a14ec29f849309123c846258d3507764154232908518fe045c00f801b0af2186c2be840919ee0f2416f831704e609dc83b867109d20fd40498b6e87eb164c11a83af00b6409c3bf87390e6e15ac1fa8560879347a43d1428f827a0a3c1e4846b17da15962498c1488d704e429c853d0a76159424984891e42312c69a8465210a0a3423545658a7214f429d8c25197e3294146848b08ca4214654846b803615e45c343c9851e2d641848bfe851f04f4002847d08fe2fb46128cbf239216a42b2413d827a0f942d78417051e122c23983c916b217aa1e4ccfd0c1a3492147cd010c1a34ca0a0c28f00a104f609c80050ad2050420c840b1b660f245ac841708d604f439ecbb3182111ae09c8db316862cec5ab8b6f16da2d7411a879b10010f261e4841717362db21e4c1391b66102c10281f3027a2ddc5fa8bff021a0f245fd413d80b60ebc2c98289027a44943a58781204d04f61448593046a0a6c0b4816f027a092c3bf87810e6e1cf42e486712116339c04e8b92828316bc4ba8a1308d611e45ff8b5f19fa0a24017805b02821d2439c85610c1a10b4692840d19c911ae683860d08d505060a0807e9427284c6a1847f1a3d284e24884791a5125d629e853b0a7e2d642329085003e15f42048a13092230545b78cf712ea3462509cc0716c6341c6748975851210b4615856112e71f4c3c345af8b5e2d644a78d43091634b24a7c491090a34d22d7c5af0e9b121423c8d1c8b5f347c2398d2c8ad30c242b4874d08fe122c4a78d1f187a16bc696494f82721c0c37d853903e607ec29d8419082e0c043ffc1cf0dba14b23a6cd43082e17ae5de8d528ad312442428479189634d42d78d2888d708140f98b631a3e34fc20d840d172a33a4683810d079100162358569000a0bfc614874d13560c244a7847f12ea16be8428579172d00162358569000a0c244a74005893e00144ba45698a7a14fc5be446b88d625d42b4894f000b183c2d7847f05fa001453c45af8a7a14fc5c545698d7211ac4ba85af0ad200bc14485930e9a11f423c89ab0eae0f7c2f5446b8a7a14ec2329085003615e482c846a8eaf14f429f8a128bd7325466784190816105c53c8cc319b217ac125414182d205023a6c48b08e62d522d7c46b0a7e14f485e83e1184a0f8c4d585af09122da22d7c5af02721ae22d7c53d0a7e253c23590bd07c60f844d5848718491596147804304a9050629c853d02810a6e2d885b30eae26ac5a38b3507ca15a42b282fd05fe29e44b9841b051200bc14d874c8acb16c42d987ff129e16bc3ab89ab168e2cd41ef8c29076a15742b2870d040a14f429d802d16e625cc813877f022a2d4c23f897520aa11948428c71022e007c00d857d05c209d41a882a70dc92e5e14685390a7a14ec232801b170f09cc197833109d12dce5a38b350b6216cc3ab89ab07be30a414680508fff16c45a38b350b661d5c3ff89aa968f16c42d98b47092611f45aac94f16b225d25a9c317064631c408e82de968f16c42d9875713562da45a4881f12ea11ec4a747578b6216cc5a3894f16b21d5c4ba846f16692d1e2d885b308e2122c4ba8b4916d11d5e2d885b316b225d4239846d05fa1d5c20c8a788fff0f7c3ff49758a7a14fc61990bd19951ffe2d88b59199611f423c8b350eae105c664860d0e9915a629e853f16a642f45a3429b8b62157412587870f92183414d8b3507be332214dc55d077d001620a800512ea1ae403d870d040a14f429f829b0bba02a4152846b217a0b0214dc07b0a7a14fc14d90bd08d71854664429b80f60bfc4a7829b0b1e2da45f08c2d1852307460c8235076241642ea857908d630cc1868353060630822b3c28918550a6e2c7853d0a7e159c85e806517e2330c6388c5916a608d41d8861f0baa0a2414d45678b1e2f846168c29183a306411a83b100ce187c2ea8a31168e0a6e3be8789185500164ba86b916d20bfc17e807b0b5e15a42b385b30b6225cc4a78a79082a2d540028c29183a416402a801900ce28c45a3802f18561dfc3c3874f00fa03d414d8c1901461cdc0918b4918650a6e023870303f617741539009038e0d92002c07b0e0614f40fd853f217a00142ee80a9054e0c0c1b240058b6231c420a8b550aca158c62c80a3060632141a9829b000a40043bf87fe94f314f429f8a7896d70a448434b398f161d22518c27d05122d1a4bac2f716d125ce29e853f170d0a5e11c8296919b02a4152481f8d122dc23bac51116351ae61858b68869b2ce45c142ff860e01ec1a682ff083a1ae23aac5b1103d)))) (q (q (q (ReplayFast.packedGroup 6 0x3a9212ec18d017209740678a230df208b41d4836b0be6466c19f834106560dec53b89d914ea299c53487170416054432d839703221a543798a7318c201cc2ac855b0a0613043b881b88de714c43798bf084bb31e43028a6d14d61c9405c818d0ada1be412e836b060a0704511820f074a1ef44058773166629cc86a85190a0643645384b33889a152c5ed850316aa29da0e0c0e5044203140e083811a5a444a12ec25d1a622ccc69bcd371e5a3c6a69bc60f0c2a3c72698c6f9180909a6387870d02b6465c1039113032e09a4013418d8b5606344bd8605184a0b544c1853704f20a1c2f9833f06820cac6498c7b12fa1c741cb865b17c646cc4c487a920ca204c1bd838912fe1a5462841778cfe20e43b5817382ee076c0b9422983be06da0c6c2290ca634dc68a897b0c0a30942c58d31067e41940c64d37984a1be43a1c387218508a62c582290e8634c6612833f06820cac1bd838912f618142f98d1519af25a45368c5114d2276453a8a67041a14dc06c8717072a064434a8cd68e87162c1148387184908a64bd8605184a1c0437c90650752430c36e8229144606361a0832b046a25a453688b71a3e29cc4ec8c51049229d453380d90e4614543c384d5072e05448d28fe500ee01d40c6818f0e8534b6380870d0df21c1c64590169a471ea45d841bb8a2a2f6c82381ba9a3f25a42288a6c9a2b31645114d0f87d60fbc26e8d0da17a01ac15d4d09816a108a585c7211615340e4b88cf9889a25da638c56f0ada418c6388110961708548874a09941213445854cf380de09c2661cd73050235da645c06d198503a60748c8a993b1c8410a8c9c99e3196c5204b39805a2ce2674c60f1e99337e6748cde99df3ebc3078fb099d738ac5ca8e5c99d318543098e5a99bf390c3078e4099af196c0a881e899ab3a641408e6499a336f407e8d7498b71c7c10b84d50a99215600788548b5716ac1828c5b199f0f042d64cc993120b545394cc189aa1334567497b99820b2416a897a998b27ac16489d88fa727cc4fe89ed13ee14dc1cb865b0d26312a3cac79504bd1e463c887d3206d330e1928272998325a41678a649973039487d4cb7843a31aa657c9f1059a27aa655cc95158532768d991d90749325e633808d13f532561668a9c98c308bc2b7856d20ae3182413cac315461c744134c57898213548df8ac0988b311462b8ea0988b183c6224c77842a31da649c94705aa2762648c9d905a627c2647caa305a6299a645c0a90575321e110822f14753216863854c98fb27c416b894698f745dc4c54c7998f20b341698a6498f329ac1648a9898ef13546354c73a05612a2638c0e70c0d31be755903b0f8131ae39391270f8131a656182d314e9319e56182d71315319634c906898c715bc2b6904118c343fc3034c5d803e034a62dc3010b55303660682cf059a2602606ca9905ae25ea5bdcac505ae26323eec2d50b8e262a2d5cc0d0fba2dec2d54c5985aa25625bdc5a918ad16ae2d58c568187196c33e40bf8cb62dea001c0c3000602fa62bc6131d191f1601887c4989f29dc62882d320ba2b12612cc2513020b4c4b44c2585aa0b5c53547c580fa1f1440645ab8e021be436e82530b55303e851854c8b570c1c2d58c0f189e315c1698c2498af3cbc62b8efa981f1c0437c83a903d631646128c1d181d316679785ab1df60c1c62bc4931c35314653b82d51319313e56286131e361ad47de47dd981a1f742d48ea0989703ec33e48278cb6186433e8835104d312607282ba8fbb30343ee8ea0988f202441486188fbb3f7c1838e5b09261f72622c6151d1d310e0728c3f8442044a61eca2d059a28ca608cc11182530b60188b3980b22e7459c807c985708840e74c2982a6445a612c7010df229dc6128a69183a29dc6128a6903d6066c1d48b32984b0dbc1b88a6b2186288a606c6151819308e08a82e09843187c08e82e0982f15bc2b68c16983b0bd41b24c1b8442042a60cc11d05bd2cce53b8a2306e629aa3a8c031177601643e187cb0f161d445994c17856a09c400c82a498271c041b18365056a02c41524c1186462142606c60f1819303e1d490c305aa08b44ac897f06e22632606ce8f0b5616a47a68fbf060e124c7214c09875207ac1b2425d8e021be412e4c078c1e3682602c0cf2156430c535444780d6111a186c3b30619300626691fe97fb085c89d4bb58cca2ed2509c50514252fde01b83be94831c54520478d80561e325fac507217d2fce227917c97e308448de4bef8e3245d24c8c4c9132121468ef8850977b2ef442e488b8422222a5f4d0a7143129e62848a788ac313242b04b818a222e025f3c38924212f9628690d0908b14c44224be38e3e41125f0c66523a92f6e108911e97b3147c8774bd78a424462418c22d1061200611a880097a30cf41c74bcd9d9e0ab475b4bc183d607dc0884bbf8b6216cc7584bbd858e22d2162c8db058a22d25ddc59110192ed62c2858302c6009c1ed84bc8807100c0758444976719b48bd4a41899e29025d8c65b06392eb605480a50dc91f8e2a587e308712e6e1128554972f2e5c08281011abd2e5e6cd80fd1bc52e5624684931ca92e2e17b82f303a52e1e10a8170911714242a448899112222c2c44945841e086410a89448ad313242b44b7d8a6214d45934a1f88b214347244a199432287c50c84c7164d) (ReplayFast.packedGroup 6 0x1c748d291ab0c2a1dac41c80c298531c64288854895af14642a942b98a2a0dcc6374121857201cc0ac85a10df21c1c0908c2518f2181462b82d30e4a29b40478c9115ae31a434684e109b613045398a6f089a30a256bcc5702420ae46128c790c0a0b4c536872501ca318456b8a7298c304846128c7901ca056437c8d4095af023c648808500e61c3c226919f02a629bc56b825c98af04846128c7901ca181415c8c5702b12b5e1108ad70221315e2d085e70df217cc3838abb011e324446e8c690d1a138426d84c11582113469d48dd8df2315c53585c70bce1be42f988dd089a209a46ecd411581209e10b8bda824305642d086f90e0e343c63081210c46319a090c12118c2343c15c807302b216942d086f90116024c63e9089065a06342698c7d02a20b5c4ac8215161605d41b5836d06e61d9c4bf8b7b0f4e2ec416d89d3062a067c0a541219a1e05642d086f90e0e0484311c4e10d19048615c809318c23034302807302b2179c2c585f318fa16ac4c08c6701b21144109832d031a134c32d8151072e1c7429b88dd11b2209c0ba85c30ece1e9c3f0874710222ec421b83570242174c31187a49a9305842344d41968e107486a4d0f8572318460686050b5635042d78345089a024c63e80731a1e319a6a0c09318fa01cc5608d411a870d146334d419302114c687d1a5065a0632630c09105712f3617189d289cf343c14582871ae90ae615c8c2518c2139c15c8bcd0c0a0b4c5368c2501ca05642d18d2d14e534fe0fa83289a7b05445d84d2d889a087416985f31d76044c1f583ef192208841e284c114462fc440388030ed21f8421c81e5027e2e1a09dc13b0e7701f43a5873a89cf0ae46128c6102b2168438386f91a5a1a342608bcd0c0a2aec15c85e70be62b0422684db09ce34ea696c2b9184a318415c8c6914d6171c5e68605157605642d28d2d158134ee5358ac1157a32443918153042e445c1458bda9a6313fc27c81a120fd09a606282689a5b1134687ce8d050a367a660c72721ae1f02613c71f182d12a632c84a8982f085c6084bf18e46153215cc345179a05642d2829504c20ae40c685a30ada319c5f882d70e3a0ad412b86051a1e0fbc1f58947098242f48d987ab1016085480684d70c2a15344c44bf1979a05642d2829504c2168c2b68bf097eb146c27f4bf1856a095c3028d0f07de0fac26090bd09ae1f4a56bc5750ae6412a4f7c13905b60c523dbc1eb044e08844f787b715b628f465b836b20fa425a4f7c9f9139632dc1b5836d20fa27ba3dbc22103d6082456b8c87155646cc3d387b7074a0dac1b6907d15692b5e65b854d06d6201c83e87a9236628bc1b68aa08fa72b044f88217182d0ae65e681590b4a0a5430285a30b421be438382b90d1a0fac26d90bc85732f340ac85a5052a0ae4089822103d6082475d8c61021e098412b86050b46179c38085f307de0fac26083c5182e1c942f7841d082a13fc5f887d3147a2b2c56f8ad7089a2fd23e9c725184e185422687d3201a2a92613c725196e153440388030f5220d43f08c27145e313e1b98aae984f196c8d9867d063e27cc30a81e50871305e4f88ac115462aec5618723089a46d2608d1b309aa309a5fac37317e92fc61048c8715aa2b74287837310561ee48bf4bcd98f215bc2b6860702b2168c2d2829507d60f5c5e64bdb8e46311c2a648098a9a201c40187a90fc210e44048aca82b315d40ac4bcd865a09d25bfc131040d2d56807817496672f343098ec3055a3b62558c44d234929e656082cd15352866017856700b640ca414c175201e19e2404d1b315491f563ea877e8f4318fc33f45ab95760b5c4c1415982b216ac3d086130c1e09dc2c583c110323d2a3d0c2770b160f0440c8f4d0c2a3d9a3c0c63f16f516d62da87a08ee307b425e43fd85b60e941b58364831b2a8c16b897c82b306340ac83fd045a31c2379ccc1143118663d3831e8bd3083c1b9882a87fb16ac1fe8159031a0a141698c7901ca2d1c5608723021e023c08889f1044244e451943fd831a056463c80e5021e01cc5a38a730e460444113822113b2097689c8a228387113453941c1806a000c0ddd1f10495063e0c9910322fd05f60178059206905662b685ab031a056412e822d04f20a1c0be8c6321f23adc3098ec282fb06342c3815982b216ac0c6824502fa0c1437c90d5083216b20bec159031a1be40be9115189d05f60c685ab04ba0a1c0ac82d318f2181455d818f04f2033c0be8a32831f08bc37c861318c21564803841307c63e1c2168fa082fb0b4c78d8371156215bc5998c6082b316ac12e8285050e06340be82d318f22b040dd836b031e28cc1088c790c0a2aec226872301ca02e42b9870f0e1a031c06685132272152c6488805044e05643b7820703161e020ddcc790c0a2aec22687230e021be436e86e10c7619342818c69099e2dfa0bec5ab04ba05f40c6418f8ada07020bec28504f20a1c05c858b0be60b4c63c8ac1158a18143918abb089a033c5198bdb0422200c40288090fc21dbc41486190bd21bcc1b581bb17e229e401c81e1031e070c21b817d07f91bce2f98c790c0a2aec226872317b62024414861901ca15bc38086f306e21ad4558877102262cce75b87010e1a1be4608477183d604241b282f91b451bce5ed88050ede02e45f88a7903222afc5588367182e)) (q (ReplayFast.packedGroup 6 0x18742e9885f0e9217142e1856a90130cb409040578de6085c8d39117190a00b403e805700b6016440448f3867a0482475c87b10fa1622474c8ef11e61622413c8e911d616220f0c1e120e2234460b887a83c321f460b88d4824304846128cb903c11e8632e81570e021c1c3fa87a9104d09a6387870709ba41bc7fd91d108c2029c0238bb483c3048461281e1045e304407286f9192246fc26084e109ae156482b811118d2106403980890e3a1e8416985c711be2af4426820b069e09a451947a182421c7403b87010e0e29ac3d08a6f042a054c32c884d02ea18543b3876b0fe220e425391a908ae11ec31d847f0c720bdc71148dd89a2085c09f90c72141078646e81e102423094072860519220b4c5608abb042e1344391844d06622a8c0a89117190a01cc09f8c3f146523760f08121184a039430287010df232441698c6915822aec269871d11ba171c10b844d17e2201c41a867b0c7618fc56286dd17ce0c04181813f032244e20f0c12113b229cc0f08c050662323a602c60514da1134268812114d608543928c2501ca1be40a88c6b222e32141b58073027e288c1108c0502150786539860514da11344ec84d1024229ac10a8bf110061fec3f08807106a1c9403b87a10bfe17cc3838c6918ee0dac1a78c5118c629bc5d9901902ce0f1422b863708ba10e41948a7103c2304c28284f30d3229a2631c4d102a615848d4847f190931460908a7314d62764268860514da113410a8bf118d20d3c63b836b00ee200c3fd87a1184a03942ff84e918a20f7c1f18d2c98a31c1c0b3825b08ae18dc22e832914e2304c2828a690d3206542794c11848208fc624467f8cfe3352563c2170e4618542268acb109a2b1a090c587024122ce0b184bc8cff0a1c33f4827894e45ac22b82db0c711fde26984cf13f119fe13c8ebe82430cfc090867f0de313842ad467f8de2048233dc67f0dce19ea378c5f30c0a22cc6498c7b20ca209c179855b0e3a0b5426990650e021c1c26b86f1130a20e432c81530fee129c22b83050c7122ce63d9065192629b429b88b314de260e26b855a91671c74459838918a122ce32c84d30c7e46a441991db06f629a2413c5ff0c0601dc3d082d50fbb218442e85888f4322d445c90708de30b543ee89850cb219f2090ccc9104e324c37c87070f421bc468785ff0c0601dc38086f9024222d445c85890c960e2436e412198f6181463881208de31e8441383410de11db6289876c8de318146648c71192613a463d849b1822048610b88b3100e20d43b4871f0716134438086f90be60b543ee8d15130619fc33e813f0a2618ec37881710dba07940904c118c0a332463882ab18c629b23d0ccc90682324c26882170c0a31c463d871f1166201c41a8c110f4231ec649821714de29dc32c8a409823085c3028c7118f622cc40388350e3e13441558c110f4331443ee87a09823085c63888b310061f8438f849b14da25a42ab879118223542413c5ff00ee17c487486051992209c638cd1f05aa31c2413c5ff00ee17c437c87071d423a944138d0f8c9e1a32413ccc90bfe01dc2f885e70c0a1c042f98c7b17d2343c38f8e67104e27644b4856117e611641f88a710a3e27642b0845708b213e45384ea58bfe01dc2f886030df21c1c24d8e6718f61a3436a8647066e0ea40f681ef097a0edc7f9858904820aea733ccc90bfe01dc2f885e70c0a0aac2f98e669d433a841a084e89d4333242ff80770be2179c30282ab0be6126c26d8c7b1ccf343c4138c638e3e0e2c2f989d918c625a451188b301b2144c40387e30f521e448d98d50904f209c6494d0f93e6343c5364e658a3e13fa72dc5a307dd395612c8e0a9a9312f46a484b69c8302b41524d79842e05443b64d77a2a21afa6b9c28704f235e26afc3651569353e1b98a3a97df2fbc6a74d518656299a6a7ce8d04f23ada66bd0f921912fbe14382811cc52ce6145827f050a399a4bac217148218fc3758bee8a47148c87a4971a3f619e2459c4d50e3e15323b6d0c70a8d188e0b3832883230a147004121842e14c41b5837f12fe06444ba876d0ede1f843a38805087205440a98547078a25f44c284c1176501de090833f00ee04843118587067a3312311c07702420cf4649460782ae129a16ec0e9222505660bf818307dd01de090860705ba18140ac85a100ee188c37c8121211241941b586070be60cf4195837b0712345463d855b2382130426b851902d2335c16a897d130a25fc4c3865b027e404a311c6f90e0e188a2dac1510ed220d40ba828b018501de090860700ee0b7619e897a80ef056409083410c0e179c2f9860500ee0cf463d8d0f14e501de3028607024205642f385f300ee114c4d8844d1a1e0cf44b840779a9e18141558607024205642f385f3067a31ec687807714d9028659c8c8480ef085c39184d50a9a200c3f0853112d222cc45b8a6717e603642ab839702a22ac460b87470b6a017c64280770236028416e4d4f865604826a5c073052934ee2298c709a1f0b54413898918e311344c1482785aa171c4c484d5104d318e10b821312ed181e0908159045a181c8e0841d18e1181e09083410df2048411683a902d205642d1856f0ada161c181860701ce318c6388415083a11141f183d317d2343c30a90a49a1f38f47d6848f1e8d31862658a8a8f231e442da4c5782a2) (ReplayFast.packedGroup 6 0x4fc0b38b87180217c43b4863b0a4a1eec36f836b074901f606d83a30e0e048403b86030bfe01f402b84d7021606340a886f90275059e32d8151042a1c941d187010df204fc5c387690ed61eec41c83a50cf20dac1b9863b0dba2dea09dc21505ae0e8c844855312b2149409f8b7b170e0dcc869882a81b7036c479812118ce2af4196818d1302236430285ab00ae1be42f9813b027e4224519413b872e19640a980d90426114438e853702e230043b386410f4e1f843f888110e8e2ec42ab84372376174c1ab83c70619036e02b860509ae036c2ad85ab08a2260206dc05709ae04842ff86030c0a01dc38380db0b5601f463389810216063432d816700ae1be409d41678e3a18ec3158679096e20e41e287e50aad04ee2a98fb30a4a1e02085c26102ce406431b832881b7260c02bc121068a015c09088f3158216bc04880e501b63aec4fc40db80ae2b6c09088f3158216bc04880e50e4a01dc30185ff104e1c04383816901b61bcc0f286150226043c0f581ed018e04ec0858aaa83cb01dc09088f300ae2b042d780db03ca05a43798adb0122039430185ff104e1c043838113021e07b409d8aab01ca044c0f5810f0e4a031c085860f07de106c7d841e582d213a20f0c301183904ee130832918920bb45b1410b8cb6054410a900d0186095c419883b22261e9c3df83fd0639036e02b8adb09a6036a06ec0470295036e02b8adb0e0e01dc30185ff0242209c4798ac10b5e036c555865b02a2085404880e50e4a0e4c3028ac90a6e1c042f98113021e07ac643813f170e1d9c3b487a710221eec18e8269074a0d541b58d5e81b70244130816718920ca4176808d96c6043a02bc121068a015c479812101b60374072813b021602344fd8c971d75023607284c9011a27d209dc0e50242181422680911d7627ca085c0770c0617fc09080dd021604ec0f0821d17e2201c0728723024202440f28ebb13f509a616d82e906422d8c12b8c4883cb20d432d86790c761e8475d89f483c30374072812101220cb475d89ec8277048406e80e5011a27c2085c0e511d60236113808d0225037609085ff0c06181403b8c670b5631f403e8339031a03742648abd05ae261206ec65b089a1c8c06e82d7043a26145f88807106a1e8431d867881bb0e5c22687230a621c042f98981157a086c06c8bf302ae2fc41f8880710061fd44088747094e062c27884570a022afa06dc05711e604842ff860300ee1c1c06d813b01ca304406e810b0fee27ea09dc4cf18cd036e02b88f3024217fc301860500ee1c1c06d80e51822037409d844d021627ca09dc8f300ae036c09080770e0e180c2ff8c1101ba0394391810b13e208745f88807100620d41c980e50e0e180c2ff8c1101ba042c4fd80910a621c0437c85f3196e0dac19689ed0cb6204433c863b0d6210d44fe410b8122089c134910881bb23ac2c4815d07760edc25f40db8e4604842ff86030c0a01dc2f9870718ce16ac63e807d089a024c26e833922f241bc0c683c508ba18ac32d80db043a18142d5844d0e021be465b8a4106d62dec36e86df082e0fba06dc981157e086c06c85050fc501f63ee82d711b6237c2c4405780fa015a050c3bb076e12da03ec3450241015e10b81690e4623cc30288090142469c37980570c2a11345638abb0b562b2c552807301ca030c089883910760884405876b0f7e28d4755817103621f0202bc16901421bcc40491a711e6085c3918531024209dc2ff86030c0a01dc2f98bf1190a201c40187a900fa2b0c5688aad11d20e4c16b8cb70cba45ac30d8057102204741aa8c230e9101f60b480a10de6085c5f88807106a20248d3872311e6445c09082770c0a0aac2f9807d01ea015c3a4878b01b6305c5ce80c281b7085c6318aa680fb085c5f88807106a1c8c631807c8143134409085f30556181413b88f31012126c03e809101ca1c8c050844d02262a94110815111ba28d2050c5f305561814090827711e6202424d807d01ea085c3918bf1100e20d406d8acb01422a9206dc5f305561814090827711e6202424d807d00ee02440f08c49042e2fc440180e501ea1c8c29885ff0c061c0406e8ac311e223b455688e9072631ac0a8836b190a445c016810b05d20d940c5819b0e8e036c51e410ba13a2d8c60d40dd8be60aac302812104ee23cc404849b00fa01dc04881e11892085c5f88807106a1ea44018c1101ca03d439185ff0c060c6c2c482d901ba02860a88c57182e028406140dd842e31ac1b583930ff61f8407a85310e02233c46981e5190a467c016810b05d20d940c5819b0e8e28bc06dc0dd01b604ea085caa116c60db40858221145d079638086f90be61c1c0f2814d03be10e41e284bf08ae11743158aa90a0a13cc3498aaf086b1b7436f841d021d0b660b4872305b22a8c3e9879918ae030c3c586208637085c380870707760edc01088df11aa12fc8898c6b02a207d41b58bb105b60d920f0c21717e2201c3d481690e4617fc301860504ae0a343e98c6b06d6078455688e902a20c6c21a8c8505b62adc09c836f062a192c56f41e1842e31ac1b582b504ae03940b485ff03c246cc21a8aa106de2abc3db8112886b0ba4609407d842e1c8c2988c670b56063432d8ab109aa11341cb815117e2305c6428807100608dc3c88059005a20d43f088110aae10d403e80c30cf2))) (q (q (ReplayFast.packedGroup 6 0x193634f869b0dfe136c5a9864d1a920f6482146478e46191a6afc7290db534b61e991928c8f086c229854c8107191c5a940818cc612f2000c08300020202691c72f09c2154a68fc5db081129ee2dd871092d729ec16b82cd12d529ee53d82cf12dd343e23a848d1f9533ce8eb8027216a019416042c3847e0b0a5a5c5a1169617c2677c3b9076a15fc2b985f1083d33563158462990f321c7b44cc98a4e2e6a655c4e30aa91dee2b685770be11d162ec85f087eb0fd403d44e58456139422dc72f200d0ece1d983fb0fbe1d14006845b0ef530161db8caa932314144c84bf583923012571c21315c517ee34f8bf481bf17ec06f431d8e5e0c72291c69f0a45330e2df8cf297c305845f04cb9870a461a3d2c23b0f4932ae2db8588992f010c63849f5898613444fa4ab194e629b45338a7515622762544ca8f151213344f24c93a0f2108263bcc77190f3f2c23e8e5c98ef11ec2498c7704fa392a63bc47b092637ea638c5a504a916e62dc826e98c331844f384c913c1318626a8c6098d7131c5444c478e46311c2a54c6594ce29cc4ec91a514e9318e0a8876d842204fc3b641c3838629b255acab5158131465358cb714e530fe24684751b4d304e7498dff08fe3a7a156c2ad18252ce659c8d73198530b62cd8ea298470a144b94c1d86460c5260bc5930b32167c7b34c13850630b2607cc0f1ace35ac23d8d70981f303c249847d1b4d303e6c9847f1b1905f613d817c980f12fc2744c05808e292a5f9c459027e38ea5f2c27b17c92fc61448bba97cf052c18a4be580b216645ddc02f20692b2e31b8aca973b00e461d424d80622eec888824c93ab194c2d648ed93aa23b2504c23d04a2009a478ca0909a62e72476c8f111d92f8e8d08464976b094c2d64bb19c9211ec7144b9d899e281a57ec12902952ad651d836d156927564788215041e2752523cafd06de0dcc5234afd94c60db457e47e38a221f8a5c3c71f0992303c2b44b7f92b626a25aac63f099e14448b94aeb82a62d548d449ff8a2e438a4cec71509aa41424adc95b12ba0dc44ce498f93fe263a4adc36f06e6256a0bac151201a030c12b883902ea0a52572c6150c263f7a571c21504162572570c21d0a9927fe16b89fe95a313748af4acb826a11a23b8c771200d05d63b581749333167c40c498f931e26624ffc2cf15c11f8e38c87e2934f07ac2ac498f859a263a4c9cacb13fe264a4cac9a713292b2e1678aca934f0b5c4d34acb85ae2b8a4ffc2cd134525264ff894b059a25224d3c2cf15c926564ca82cd134d2b1e30a8be2831f0dcc0c74abf8a2a35da387c70f0e1a04b45bf4ab7845e437a1d2c72507492a7e39083a4949704ac0a54a4989560faa520c135097d27ce1668aea932f265c30a8c06932f367c3098db09307039c2224973805e40cc12348f399de18543098fd491e308741088217139d22ce05088b2867307b419c48ed940e082c52548cf8e1e1c0438686f9119d23ae05380a5040d236602580d291a702c410348cfa10609d2445c7192141217e00f814a909707ac8a7482b89aa0ae22d5c1ed0b55202626982288edb13443b647f78a62319444547e58826043a0bac07302e91f761dd91c712751f4e32c81530f8347ec33e47b78e2a082c269813f0c7e18823d7c69321991eae02490088f4313a41f64799848208fc12191828f172ec43d587a710161dac419884502e2124433c4777865630923a4c10f0de7106c1f746b1841e0dcc4158a49027519ee28c84fc845304fc10a83730a2e20ac3dd87bd0ed21dcc114462182a2196c4b8461d83da12ea2ffc7af06ed17f631690808ba7413412a8043021d16d669187768b5f38541568e088b5707f4088456b932e2b0a1e8c97307a1155e0f583a886431fdc4fd84d115b504860a888dc80af015c1908121195e0d0c63c433983fa044a190c05702420cf419f8cc4861b1c0437c91888243015c1868c79068a048218ec4e1237d0c6e8628548861b0d0409042d9842e2902090c2d900ae1be418d830d19560c8418e8a790242015c1868cab06360c8418e8a7905b230f42ab91150671155e02b831d14f2196c0a882d90df2082c38e85570c7e10d609f8970863b015c63c831d02a21c7446e4321952a0b34551430d80ae0c3419086f905b2048421a4557898246fa21ac32105b2445437c82d9045a0ea402b833d06060c1421b84350c7e04fc1f843218df20b6411683a9070e015c190830d867a0c32190c6f905b208b41d4831b00ae17cc38e919b067a0dec1908437086a14c410b84d50a2a152440388030aae16d432d91db14d1155e54a82c914cd13c62eb85f088af066c1c082e306c910e6851867a845308a40b8443794460b24516443594ee0b2454f43fd8a6a2f9434987fd10950fc672e86151c890ce656282cd153d0c8653982c915350c7661e911b05b10c6e02b832d065631e2186ca9d059229d2176c6010bf90b6602b826992f6079619e8c0c82cf0ba41b2413b8e2a18fc33c41218a4e435202bc121068a015a03ed00f170d015e090805701b601f2085c13f19bd036e048905680fb036c02b86f900fa130408590a918f9042e06d8c6709a601f206dc05700fa13042ad407d80ae048437c807d067a42b463e407d81b60e8c16b8c6700fa26141d1812100ee17fc0a98725042a0cb40c682d700ae1c0437c908912b2) (ReplayFast.packedGroup 6 0x1c1c22147c18b6a18543e083cd09bf185469744b788ba04bc1ea860107fe110a22ec5370c2a0f3425b84df08ba16d46978b6719da120c69c8419082e2e646a380ff005635223e0c4711a4106860d0802688bb137c25b85370a6224ac4948535162204bc1e6861500aa16d469783ed08e20f6c1ec8d21080f117c22e84f50b12101c013804f0fd62002353c6a7090e120c2388cad09ea328a353cca708f6123468d84f51a55137e1e683ef096f16d430a83cd025e12dc0b2c1651a5d12de29b85310a6a2c441f080451a5e120c24584711a722f54690851f0a42292c58f815d09be18fc58e440383ee10f4280412f879a14dc29985350a6204bc2018b21162e1f9c259c4b9096e07f4383844888070f342998535080612cc591872f0cc912ce29a85330966100c592863f0b69100e259812f079a18542da84030c3a0f4c353461d88b6198c30e44b3879a17ea097c3cd0a6614d409784b30f8217ec59247c18a6a12cc29985b5025e0f34332872f0c7e2c8a332c55b0a6a14cc58191bf05ae26d2259c3cd025e18542da840307a612cc33286a70e5e1a32332c3cd025e17ee39585250aa5100e29b8533080607b40f7822b044a12f4040870708922c645078a51027e134c3e0440388b6401c37b86f90e5612f46b386a682cb121c65a412f879a01542da85310a6614dc58b87e723262ba429a8b2117662bcc49b83bb080610040fe812f02c6059422484690786233c1f48fe300822a3412c8e068803399c82987070cca110c2008588879b16d429b85330a6a14c45e485fb079a2c8458b879d15d224f42558443088a1be40f784db165618fc1668b2d160e0e241d4493d979217ec29b85330a620f3458b853516421f9c321c443088a1c1c291c1fd097d0f365e486150b6a148c1e68bcf0886111438081f70a010f362918bc9079a110c5e48523079a3afc28f8642879b18542da83df07c632d45b3859b091a0f3469c46438a4617ec5e4861500aa16d429a8531127a2ca4321894107be32d44d38cd2928314d4298879d15ce260c16789b6927b0eec22e84db05da24f431f89409d7f110c222870122b9148e2fd85b50a6e14d42988b110a462c7c31f8fca8f371e6c8654c0b834e4432291c5fb1792185429885370a46294c29a8b1109ba14d4298853716221304508813f09b61f0458e44f98a3e13e259bcb73162917ee27084d7098218542da85330a6a138c2fd8b23142a18fc592852914ae04fc3e045fb89ae2f242da85fb16e614dc29a8c0a8bf71cac2fd49a78c2a16d41f18bcf196a0f345b346a78a6e14cc59b45fb8a36269c2fd46a38d461a9c2c44bc98a6e14d42988ebf07fe3b0c5888bc909c22c4a5e4cbc90c2a34e475f83ff1d8613042da85350a6214dc588863f09222c548e187c114193b0e7618ebf07fe14dc29884d71f97136c58e4ec39d7e0ffc5e486150b6a135c69c85370a62137431f848d08ee12447e58b1e9d7f2f2475f84d71d851f0637781dd03ce1ba43e04ec397923afc26e8bc90c2a34e429985311d862cac2da863f091a11dc2488b2d1f9732d46908bd5081a0f0c7508a4a9f5f039c2244ec39792136c75fc5350a6614c459091c11606130430a85b51d7e2c8c29985310a6a2c8437781e70dd218fc59291c30a52285452b813f00fa19f275fc5330a6214d42708b20979316d429985350a622f2475f8b210a4a2c9431f84e116453afe29b85350a6214641ff8b1098172c4c31f8b14979f0f7c5e78cb49793302c5e44eb78e0e10ec25f4c0b9816130430a85b50a6607740f3853109ae124c26e84db14362cac0b886ef0dd24042605c6150b6a2f2427a8bcf88f634825e4c615081632d25dac0150046052a42fc01110bd2cde58c863f1635012602480d290032f3c2458d2a8fd7120c2488bc888ab1e1c3f584548faf00dc27b87d7077d1f9e29b85330a6a14c459083d3162d1f1e39591be8b5b006c0a540558782015430a8cb480ab185402a44f78a6e14cc75b40558b6a01545b38cd30b1611ec6908571079a42442498bd4879b14dc29984f519da20343e187cd07ee0fe46a3809d083a2e6202ac5b50ae214bc3e380550bce2cdc2d68043090e1234249847b1a5e34e45ea8d210302424452584f7176a07148a940558fce2bec3e187390f961e2429b853510022f54605805500ce0f32605c47b1a422bec3e187cd1816334e2468d38981715d42b985710a6e14cc020812b2122009c27a809707f233b23f3cd470b4a302a3e3c0f50f8e015403385370a6a14c422a87e70e720f361e68cd28f8f03d42c585370a623afc3e383be9d7f00ec01b80290aea15cc2978b3717322f540848107024a031c01340ab8156009a75dc0a9004d0fde29b85330b9e0fda618c5370a6a30c275bc09d07f1353609580269983135c58747c78f8e11522dac6151a99137e26f80808237087466041198236046408e85b49d63195c383831f04ae0b02752c22b0aa93a861c686e29cf73f9c13a4e678cd212f270ac359230121361098079109903b615e86e501da09ca317c6330c5e1c42704c4771cf537fe23d8e928fd312342498dfe8f8f1fa43e34d9f8c52189c38846bb8d26142c35d4149828a052485a4661827e131c0b89029094d197e330865f0b1135de32c84cd0cf935ce3318d7187a6414c6b3c1fd089135263c29015072112a60a984cd0951)) (q (ReplayFast.packedGroup 6 0xabc13c83748433085410c895083b720cc0ed8618886b010c1498c70880f01ec30a8d06847308e404d8736880b456440643cd9f0211ec7bc43a581360dd61ba855f0aba1e5414c43758496078c3bf856320020a620f3c5930512159c895837483c71f5412541dd8a2a08448b941ab8a1620f2097c7fd0fe502861d086030e21015629b8055014214cc09781ab0a6a330202ac12f098206ac05080550c761bbc29b81dd03ce1ba429a85192382135c27084e315fe2c4c50683cd12e219e45278139107608940ce81d30f7e0dac1d2412f83560154203812f0a3210fc2d385550aa607ac397920b080904be02a84070b4e06ac05086ed0a6e14cc0f181dd0dd214d458784410ab62c0431d85250a4e2c6c52884b3025e401c22d8a0f0dee1954315906e880f06ac2ad80a100aa18ec37685370a66078c0ee86e9086a2c042208503096e2c6c259845b1632149c2038a50896f14940d544b38456283c112812f14a1110629b80a10a6606ac2ad8b010aaa08bc16b89ac886b06ac02a84350ae615d42d084b3096e07ac0f6822b09be154c20286f70dea13fc220845f097a10a41f783db0155137e28c81aa896f12dc0d544b3835612cc25bc5190aa912ce02a80a10a6e06ac25b83ef00e614d4527863b0dde07740f386e903d608ac4e884b30c3a29542698828896714d40d584b7014214dc527845f0a32015421a81ab07ce0fbc03385a10aea15cc2a986f509fe02ac2144441835610fc2ad80a100aa18ec376853703c60774374853515fe2c540978a0c886b06ac25b843f0ab6028402a86ed0a6e078c0ee86e90a6a10d42598aff0882293a25bc51d1735110658a863b0a2e04bc1b98a0d09ca110458944b380aa189c3158629035612ec0fa867a886b06ac21a843f8e56146c2a9443580aa06ac32a872f15ad101627e86f50aa5069628d900a834306940d040ab807e02aa1e6c13f09a625c20d5c0a10a6e14c456440a1880a06ac0508055079a409436586870ca90f361e68405014201542d385a107de1be437a83ff17ae400c21180e701d646121e6c435080a028437c86f500aa1bbc29a853109821a1481283ff17ae1b2c22183cd095629642748b2716520cfc3588b0482cb0594274443596e61012203c3730881101620280a10df21bdc02a863b0dde14cc0ee81e70dd214d4298840716420f4c22e8ad10892130450d80e7105204144de44078c26015420385a1087d101e050872b080a19c40d5865500a9101605084050a6614d42988b210e5e2c8a202c40501421be402a85330a622cac3428d72880b028426b845c880708bc2aa41ab81421be437b80550c7618b43158403080a1cbc3958733080e13040b286ef0a6607743748535164a2c0c59184b30355101e05084050e661cac397840300aa18b431d86ed0a6607743748535080e2c945818b23086a3a942818441096714cc29a836b06e60dbc52b8fe915ed110635e87b9153d10d629a85331646285426984de880f028402a862b0df21bdc0b244058806015431580a10df21bdc29985350a622c840b2c3d302c9100e02a862b01421be437a83ff079b110c201900282cb148c22440a181420f342038529080a02840b283cd080e110402a863b096e1c04259855903d608ac21a84fb09fa18ac83f802305da169c29744358dde14cc0ee81e70dd214d421a8a148a5f01542d4852e896f12dc20380550b52169c297c5a113a912de20383cd21d2015405083cd0a5e14d4259855921aa07bc0f8900308920f544c98d9f2132433a259c4070a4a0f32220c5330a6a130426990070aa608ac28d8a14880f0f3484483cd0142101c202443f8c2a351a203c3cd16e605941e680a10a6614d45928407160642b450a87b706562bc2203c809215a2852202c5330a6a2dcc52b43cd81420f32200c1a70d560d920b2c0a102ca0f3629a8531159d0596050816516e619920b2c5330a6a13845b98b22825f0dcc09740a1814207bc0fe816508020f3429985311656198c26d90528803059405081fd00aa1bbc29981dd03ce1ba42988405127224dc1e98407087e1304200443f8a6214cc02a80a102ca10141e980f115d2039c4de820303de07dc297843f09ba42ec2598bb31cf62bcc8f08c3723a209640498a8c887f015431d86ef0a6607740f386e90a62286c0828828880f18ec2d383e707d6130426e80731052286a202c0a103de0f3626b900682cb05941ff915482cb02840fe8707088212f426d8707014207f422084bf08be015431583bb087e3afc07780eb03ee47945ec81650caa009c2d38423007e0faa0b2c5750b0a1952097c51722c627fa095c1bf029502861e98057089101561e6812f02562b5c0b2812b025e0f3430a80550b6a1bdc37a80a1096e3a945cd855503d607b427f84fd213612f41ed86a7080e2ed420244b7825e1464095445d8df21bdc6b84165825604bc29b853502ca11743978b73162511761e6812b15ae04ba0b2c12b025e0f342da85370a6a059431f845d0aa6401c28d81ef1fe22c5222ec5b50c7e04ac09785370a6a1cac59b4165825604bc1e686f915ad04ae1e686150b6a05943e085b500aa0f34097845d096e185409584059a5e122c5ea412b87fe0ed429a8531009e04ac3f58ebf07a60f5c49880270d4610123f5c04f0a6a14c428f852114961fac594863f068e2df23f5c3d315a2) (ReplayFast.packedGroup 6 0x65c0a281d28c6718cc23146cd8c7e134c31046bf842e26743d68d3c8c473fcc8b645d794660b444ac434b86de2d5213ccbcd22d1097636686c30e21029e2d0844681070dbc35f40678166102200ac7cb04f2188c394825d014e0f8c03383b722da0a5c5a980830b421b0436a85d7069641841d4809503de07cc00a80a1088d175e05383e304f209746128c1101ca175c160462384ba188c3e587e31849175e38386f90bae1a342d0864918091f8e05380e50d091f2e63c8623868209e22ecc5d70bb21c4225ac4d502a246aa13cc25d096a1ee425a808f0f96097413c80a707c20f8c64b8cc50ab629cc53a84d50c4626647a386151eb912d64bd87cb04ba029c3f1872d00ae0b0415e81ef096a18a23f5c62b06291f8e12e827914ee09748b683e30f96156c13c80a7078a1a1406a896914e629b410d84530bee1f8a336c66d07511f560f681fd22520ea23e5c25d0f9331e43dc8c248f830acc89f8b8884bb3fcc195825d1849111e83885890bba1b920add1410442081c08880c502b5097605380911986039404780670b7e41645ef80731916097400f805721ba2e240cf8207045a08bc1108446897b12f46fe46e989ea14b2223c01f19863fcc02b90dd17120cc40cf904f13a60c843cd844705a61ba451946ef8bae177486e444794762b044fc822915b909760488cc30112019c2df9059047e0edc013805721ba2eb405a844720c60f8c0488ff32032330c03385bf01ca023c82c8bdf00e64374377822f044209723cdc9d914e629ac5118a75105629da12ec79b0e4a0b4c4ec825d14e51e6e5198ac10dd327c43919138814f0f8413f80a7186a3112209cc45186a09fa1d2c1610d4d09fe374861519d1029e02180670526029c04a80ab867e3092053c0ab01ca0a4c3e085bf191609fc088822f1fe60cac053808f07c60cc416988f111e509fe03385bf20b203941d08043047a0f8c1db810911d6081c0138133033e45a413f40a78f820a4c7f9808f01560f8c19888f3014e42f43cd879d156e08bc2098554814f0c2414987c11fe602ac03385bf20b20f8c479830719be1f241808d370662322c072808f0742010c11e83b720320e943e591a1040e044405380268f97042411786ed035a289c51484d513911bbe8d086ef02210e96021823d076e08841d247c98c2a183c2458fbe8f8302ac3dcc0e50d4902ae1498043015609523cdcc61151102ae14980ab12f51e5626784c3151502ae1498c7900ce15b482c856f0526330c055801f07c20f8c1cd855b045a0c1c18083a905ea0d0437b879503ee07f40738107026e0f7422f91048f2b023c8d088f317d2058425d47059c5e120c714455f8abe394c2438e5e8abf12242498fd882f3178c1b240ab82f218543ca80ab02f21c142c882790c1e3a3c01e879b0abe1f2a3cdc79b007e12242408e431f6e05fc8fb479587c623ca2afc789049502ae2af80aa852f16ec33183dc81570edc033823d0086009c0bc87050b2209e41f187951d723ec42d987b90b92205c40d90010f921e6c05580a91f220a5c76847b98cea0c247df479b8b222fdc6f447958c2a05e2382c3e10abe05e430a8f4c8ddf090403383b7007e3aea2afc60f02f30f840bc82790abe1ba67a586131ecd157e60b881882f30f841f186e90e0a157c62280a700f623cc37786131ece3514237848909023f2466f8fdb02f22fd2382c067076e311411e91ce8abf311447986ed084602d459986ef0c2604047b3855f1db11bbe7a58489090e337c1898fbc8ddb37d43098de68dd331141f08067076e08f402191cd004d1a9602b82c084f31a941f0867b07c609e433f46a587c20f8c35246b1820206b400146a78cc612ea352c6a70d621a9437446b18d4e1ac4374c3071c0d1ac61408f5d060e122c71546a78d4e1ac414083091ed11ac61848eae8d4f1a94353848906123b02353c309060e3842352c2810d4909e6244848704f21a9c1438df7061639a2353c2791c1e0c2c7624279850209e4700830b1d451a9618386a706121a92353c48709263942352ce5d09123f5a342c2c100ef01dc27846298bba18a233dc67b1cc20a0473f467b850e09e4756466d83de0b021dfc03b077d18b61db83d902c218b2332c61f05c118b625d84610b1118a65c482a3015a0b02313cbad19e5157e01b809b017a1d4c3ae90010f960a642af83be85bf045416f46239d12185474c461d93323d1a30cc0e5058117ae2ee8b628b6b19b431145a987a63eba2c2c0fd1b1109fe13f90bc8abb0984160452f85122862291cfcf0c1e3f4228ec53d2261146e31882f089cb02e42f544df8082353225ec4bd0922121474d44bd9d3e122c74b44998a9212643f6880482cf1a940b344b787a6260a25ac37f075112ce31d86de88b70a8405688d28883108468f8428887f165c2c8859b1fbd0f362c88c2c874b019c8a084b5040d0dd601a879a85870f3479a42af84820b0a13fd0191fe501f6390815300fa35da0ffc033035a030202ec1ff073a0e8402e911d18a60abc54b83530e0a31b202ec00700ba2d3413f8059190244741578c5306022fac0178303074a027a02ec073190211041808c81223a0abc1d0839b1532485421f800717d600d41828375197a01741818bb709160d0c1a289eb16162a72220c3010606027a21fc00719660a0488e82af074229921bacc53000e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19542ab8025002e0ee41dd86bd0f7e1234400847b092617dc3da8e368f7f1af42c185730caa155c012801707720eec7cc8f9d08ea11f42fb8e390f6b0e1429646bd8b0615cc32a80bf11d2155c01283b5002e0edc1dc83bb1816247c31f8f991f3a11f471c8699829606041f5460787720eec23d893c8bef0ed41dc83bb1e823e5c23d8f9e8a8b1c7c2a244fb876a0ee41dd8f3b08f63e221c2c4e302950d4e32d86788697066c1c287ac83bb0edc1dd891504b624120e3c6ff0dbd020e04190af1d5502fe05f81c7097207720e3c1c703bb077444b41c78bee13ec3df85f709f623a430385830ae602fc32a8351004a00842bf83b507720eec31f85110696427c35e831705e20aa47798ed706a63cac0e384208bef148434c86bd11d2181c3df85f70cb623522fbc5f70a621ed22fbc34b062e0edc1dc83bb0c8617dc2fc88fa86971a5410e834a8f7f181c4748695072a24e429987be8f6b1c5434a83950aae1ed23dfc83b0e2a155c44687b5902620d409d46998d7a181c47485570d3224cc41d8939121e06ae06b812f03551af61db83bb04b623f447486070e2a1a541ca86bd126620ec49c81ab0f6a223440a46bd876e0eec12d869991c623a44c888e68c0f02fc47b44e5908a085c26e889083bb02fc0ee88f68993138c2a541dd8a2e0dc447487150d2a06a42c18573017e19541a88557004a15fc1da8017077618fc35e81dd108e20d426484e502963c8470e838f0736036428c87330d5a19e432b80570e211396474871506e21a5431f86bd10921efc19f85e911bd13260d48557004a0ed400b83bb0fc6427c0c1814a817f13e405f41959ba222646f040bf817e034e1da83b90a4a034c21040bf91ce02fc06cc5830ae615fc2bd882681af116430340bf905223a42ab80d701b21acc0ca85f70bf223ec4c88505062e23e475588070c1602fa0cac82901ae03640ca844d0d661a64299839511d2155c4c885050a8a200c408865b0faa206426485c7117a13661da83b709b1132610885570a8a20143b783b507722f6c2f3919b09ca108a0cac6b3072a23a42ab899111f2196c3fb87d51145036634c8533072a23a41db83b907762644282886d1056196c06c881110061324226864310d503662fb85f910d6112c43140d7832a1a641ca821b08a6284c47485330f96155c323880f1006086c1db83bb133a269c4088657097e05343bc80d701b2231a4d3c5f70bf2231e47c844b118d26762ab86471006196c40885f70bf2267416b8316933b0edc1dc83bb0c8623ea474c5830ae615fc2bd88e8928310b44a04993876a0eec7a284931f5525c6722847b1c4525061da83b71c6a11ec70f493f876e0ee41dd8e371c7610b4718493d8926377c0e48e36925f05740a5489988f637aa069c021002e14a488a80d28e8f085c642439380ae110a0c5c8070f52200c42d839303161d1c06c80d71146112c44c418b8316065445089d3179a0b6c69e889c87270e4c1cc831711312426105821310b523261db83bb0cb2232245fc3b9077620448ed8693117d23fe2c185730afe15ec1db83bb0cb2196c444825b11011576072855c90770edc1dd86590cb620ea47ec5350a6624ba426c0d901ae2132432c3b90776219247cc3b70776242412d892490570edc1dd882a91a7302c48f48cf900e1da40b887f3876e0eec0a981510fe515a640388350e3e155c1db83bb0cf215a4464c65b0fe5231e1db83bb11f2096c47e48bd876e0eec460825b117920661db83bb0cb2196c40c46258aae0edc1dd8c010c4224bc12d890c831f083c392818e8247189409148c387260e6418b88fe917f24e4605891a911b17dc2fc884d9256112c47f4817889a17dc62347cb85ae0b3c18b88fc8f2f07ec38842e1876a0eec17087cb08f2123c7a842e1876a0eec7138e4708ea393a091c12306a60b843cb8dae89cb139446f4801876a0ee41dd8f3f08f63e523f9c91104b624d23eac4f900420ed429580cf08811ace1db83b9130512e62938cee82bb057425c45578982152e1da83b707cd0c5e18b858711bd13be40088171161136604883ea862f237c3f984d9109a223444b88610a060e1c1a08151042605a41cb8317089600742bd83b707720eec83290c310520cf437b86f50df209cc35987d5058212fc06a85570a62114c2a588030fc21d1c16a88bf1182230c46490f309de1582446c861067e0cf416a8878909b237c430832b067a0b5445e46a5864e09ca26cc6a5109912e61db83bb09b212e2432c88d1816220a426c1a90042005c06985730afe17c41da83b908451a9646f833d0e5a00742bd838906560ea413981ef0d4920ee487825b126520ae432825b10d9132638f8c5b0a8a216426484dd10d9206e3d491b28fe7237c40d87f290531c74391893e8aaf231c49f888f0aae24ca40dc33d003a15ec40d832b04e5206e0108fef03ee088c2bf8743070e2e2c37c8fe9054e0af240bc8171285206644e825b1149205e284893a901b1c742abc5c710990dfe396837f0aae4202400c8010a1e145449c4801915a141c45447fd8a2e144445647f380420ed400b83b901a6108226ec3b70776057426e84b889f30ee41dd869f09f1112e30283b7077203c422547ed83ea07b40e947e3876a0eec7e08f5b08f63f4a3e5c3b507763f047ad847d1c9d13ee0ce84fa8f5b087c0a381d2832f) (ReplayFast.packedGroup 6 0xedc1dc83bb0c862dd21c9c3b707720eec48f892d1816190c49d845912690e16474863f125a112c3598901059e21d2161c8e9043e12e435e421f8992060606a80bf11d2009400b83b90776060431f891f126a224460584b91276052c5f988b0830303542c185730caa00941da801707763d3c7d5847d08ea25c47dc8527029503562c185730caa23a42fb84eb0302087c1c980d508fa10bc28c82c3085a1af4264871d017e23a41db83b9070a249c4328983121218921c2c5830ae623a42bf857b08b224d4452888910121edc46f832b12150b0e23e8557004a0ed400b83b707760b0c1c28e34885f13ac06a847d0726087c0c085f70b0615cc32a80bf0aae00941da8017076e0ee41dd852d1816246c3df8913085a0b0c34c8e3481ab0e4c10f81810bee160c2b98655017e0edc1dc83bb1efa10b406a852d1816246c48989830f69035647480d5076e0e4c2c185730caa0eec7be85f7085a155c7e18181043e1af427183bb004a005c0a58e4d11d21c541db8f7d085a349c28180bf0a3210c4349842f09e61fec42086130d7510c6454813f10c910be38a8055076e0ee40c98693114621dc40c88a5088646ec2f98c2e81ab0edc1c985830ae619541dd8f7d0bee10b410f8181017e23a41dc891f1162302c296893b032603521c9c18111d218fc45883bb077202fc48f8c0b1276064c10f852d09d6124c23d85f70b0615cc32a8557004a0ed400b83b701aa10b449f8385058503564588055076e0ee435e892d126a112c4c184450886240443a80d50df20e6410690ad11221fcc3fc421f830213ac2fb85830ae619544748021076a0edc1dc83bb085e10b42188393043e18fc23d8493125a3924210898322c1087e0c084eb0b0615cc32a843107260eec10f8fc6872702fc1dc83bb09de1ff4469421f89d606042fb85830ae61954217842d086202fc47483b907760e4c4898c0b043d0e4e1db83b9072510c62c185730caa155c01283b5002e0eec21884e508ea1f8c1c2909e89cb155c012801707763f1c7e1848f070a3932218c5830ae619542ab8025002e0eec246847b09261f8c1c28e48885f0edc1dd842f091a11ec7bd442f876e0eec7be84751f09087e3e58459124d060667784eb017e23a42818527030218fc249891f1286066c1c0842f1122087c0a381cf019e2002217c557042e1fcc16cd0c71089060629384eb0bee160c2b9865511d2155c1db83b9077610bc7e18f7d085a060421884e90936190c47c892d12560b64443443180760eec2ab8fc3035205a421881871b4d10c61db83bb1efa016c2188def083a3f342cb8105109d10c604e80ff16c9060627583b70b0615cc32a83bb085e3df469385571f8606a429085270a0617dc1da83b91c9a07246f78423013a00dc2f3843102d206046d380ff00b62d92217c5210a4e13ac2fb85830ae61954474847d085e181c22c87ae885f149c28183b5076e0ee42168cdb1c6a072421185e711ce10bc02a84ed08b21f744648943126a1c7c83484e48fbb015438a86bb10822044226883a89d713ac677852119de13ac2fb85830ae6195447483b5076e0eec3ee863f1276149c4a187f71e6610b449686b31003114c43a47f78c7e140c1db83b9077611fc22c89350c8618844a0892c8fbb160c2b98655076a0eec7ac84eb19de0ee41db8f390c0e116429387af91d21ebc3e5c92d11f2249449582d909ba221a3d7c3b707720eec359864310da114c4994607924e149c359893908a621ba275c5f70b0615cc32a88e9076a0edc1dc83bb0c0e1ebc3e584eb0c7e22c43ee850d1ea63cdc22c842d126a190c49644eb876a0eec7b28f5909d622a428b87dc8f97160c2b98655017e23a41da891f123218fc2858f648f5f160c2b98655017e23a41da83b707720eec6058ebf123e244c31f8f388c0f160c2b98655017e23a42ab8025076a005c1dc83bb0c0e3d647a8863f123e22c4605852d09c6052c448813f1c49181e2c185730caa02fc1da83b707720eec3038f390f5e14b4605891312361efe35987b588a6219a3d7c557076a160c2b986550c0e3d7c1dc83b71e7202fc4748025002e146435e87b508b222a4271814b0f5e21923dac557076a3d7c2c180250ae615fc2bd8017114a138c0a588890f5f04fc71746bd876e0ee41dd849b0c86057447c892d11461edc44346078bee160c2b98655017e23a40128017076e0ee41dd863f08fe247c605893b0a5a116449a864302ba24b40a589408bef160c2b98655017e23a401283b5002e0ee41dd86071e7a3d0c31f847708fe247c2fb8e21181624ec22c89350c4224bc29646218aae149c0a389431122139410b88ce8c0f160c2b9865507720eec35e86071f3211d42fb85210b0615cc32a83bb0772181c7cc84750bee1af429385830ae619541dc86070d7a0eec7cc84750bee11f471c81c9076e3dbc67a85571f3a0ed421185e7030610c602a88e9076e0ee41dd84e904b6190c31087150f5e20ec49c843112551ebe47487150f5e220448682170d7642bc42247af91d21c5402a80bf0cb60b644438865086310c43d786ba85b3196c16c46218aae250c44889110e3e085c31046078d7a160c2b9865511d2155c1db83b9077618fc320848d100211ec24985f71eda38dc2938607028e250c5fb889109d21f0c24d825b09ca1ce44888807206e206a35ec5830ae6)) (q (ReplayFast.packedGroup 6 0x471226ec01720e1136600b901a8993005c42944b9802e410a0b1c01702c5009e00b8026896b005c2c4422b845632aa259c0170112189c08844a98a3220c2253c11d0c3e1e9224bc4fd088112560fc879681071c6c041433584220cd222bc72715c10f3634f8e64843b167c1e64219843a0862225c0a91c29015602a8bc28867015464f443180aa2d6a217c0551a150ff602a8d0487e7015463a43c980aa317a1e3c05517f10eee02a8b8c8773015468843b780aa33821dac05519f50eae02a8d1687270154663438580aa33fa1a5c017055603c485a43358e322afa18bc4d518ad0b868678d0c85a32f048e542c581ce400a0c0c4d518b6060440342af81e20b2c46d42598ab207b4194423d81e208f412c885d20c20b3446d425981e203d41658bbd067a236a11ec259055e08f411f829501e20244165885c84b3096446d42c380aa3222157c25905030b1407842598486090419e828111ea1c5c15783630d1e0962157c8f50e2e0a0419e88d70d2a096607888b504b217e41cc823f06820cfc477887b0b8e196c8d98c4122e10a06078833d055e0a0416488ba855f234407885f9067a0e64121823f0b6a0cd445a88f510f6235c47087170d2a14d419b88ef0cb2204c41a85c71aed0a06121823f04820d8c1b086ff1a7d087e19e821e84fb088c89e421f977a03c20eec6f9228903c646581dd182203c20eec8cb03ba304442e41dd843e22d446582d723ae1c1c3cc81dd067a241a0eec1dd05ae0cf411e823f06860d1444289231a9646920eec1dd1196087c4628c1110e20b5c19e8920843f232c60880f1047e08f45f740f183ba232c078827d043e21c213ec1dd119603c422984511251087e226886881e303c430282ae83bb232c8eb86f92112232c8eb823f04820aec0f786f903ba1562097c12f1079077646591d7047e090415d81ef0e0e1e6412181f70e020da437c85f3200e130487b851909ae23840ee889b113e229c0d588ae83bb077448b8903123a0e5c32e871707f9077647288f511a206ae32e81aa839715d42c085f0832704fc50f418b8e3e030a0c0c65b02a21da43d4883502e234f433c8139237105761b283610bc623320abcd77079212a20aac5b30b2609f42e440d98e0e1be434640d78a1a145c2898b2c81ab371478c81af1c31034e41b896a802f005c46f82d710c20b4c26c88b8802f0d0400b40bf9c1619ec1408c76804b197406b40218e021b7a00ec7190a91005e1dd83b9017e302c06c801d0042085c474871f0a6205a406980d50aae00941da8017076e05540a588191152055c42288070ed21ea441a867d0cf23834274825b113a05448d984b503160a0c26c889282ab02fc06a8cb905b6007401088e90aae055405f80d50d42115c46a4155842e1c7c32d81510f1502fe06c801d0042085c474871f02d2034c06a80bf0aae0edc1dd88a102aa13e429589190a0a21144038769106a05c409c82e109d20e3424d87ed03ba12fc32d86f70dfe12cc33c4155803a02fc0a8815303b9036647480210e3e00741da83b7228e44e2010c0d301b1007606983b5076e00740aa8021111d055600e88e902aa057426c85c710f105760aa88e90e3e155c00e80d50d661f5443b90a1100e20d447f867c82ab00741da83b70043023c1f5401d81aa13e406980bf11d2155c010857f076a0edc1dc83bb003a14ac0c0885712362464433888302ba0a9c38f8505043613747cb8f7b1ea63b4c42289150baa201c40186590fea1fec25381df09e61a5c0aa8493028e39220c0c0d5003a14ac43e834b01a9007606a84f901a600740abc1570a0a144c4544157915a143449c401d81aa13e406988e90aae007410f88c31076223c43988ad127221340c08193041a14cc197890f01ae055c0e5421f8aae1c7c42290a10436216a0aec0d509f202fc48c888308b2137448a4155906a1fbc47485570756057200ec807106a034c47485570b0600942b9857f0af6005c1db83bb02aa060438f821f111223fc0a5825b0cf2216431d801d05ae237a00ec881003a0ed42bd83bb07460cf418b827310f2395443f421f82aa1374436833f11be0b441a188c083030e14447415d8cee125c24a85b10b2200ec83941558936034c2a584e9076a0edc0c383ea81a7034c06ac18101aa055410f894281ab06041c988b102aa250c16180d50b0615cc32a8025076a005c0ae8891029604fc4b8893e872705540c084b912850606474863f0e2a0554161853701aa160c2b986550aae0edc1dc8181118620ec09d88331f263ddc21988be870b137449941818a96135c271818082ab0edc1dd854102aa096c19784e90a9505562ab88e901aa05542888545100e20d446a865b027505560aa88e90aae03541dd83b9017e247c605893b0a0a15a42a2415591d21c7c2a082c30a6e035405f8557076a0edc1dc83bb0c7e190431e891f1192302c49d85050a8a201c40587f509f60fcc0aa8911072e035c49a838508f613b4798843310290e161dd83b9017e247c60582c301aa160c2b9865511d23e9c4c9852d0c4224fa0aac3bb0772247c605893b0aae0eac1db825b05c624d422c8f71094e3b9c1e381550f490b0e16180d50b0615cc32a80bf11d2155c1da83b907760e147a78fab1f6611d423e8fb912e20e4c38a842f122624ac6058545124e14b440281c9105e108c2f386ba885f) (ReplayFast.packedGroup 6 0x307a11cc0d7080e14e429d8239081601ec29686af0c1a43b42e78ce28473035c20385390a762e8486587831042166457c90ed18aa173c5d78c98807b001406b8407167600f45a7840b16ae111c5b6837516b900f611c800505fa2cea002c005007a2d7211cc49308fa2dbc5ac8b5e807b016400280d7080e1064086807b053616246508bfb007a0a242b38c1f0f0e19c43a79031211508063388c1e83e711f45ff8b590ac906261428bba82b3093403d400581ae101c20c810d0a7a14fc03d83eb078a42f40028b39031226640ac4189853604345a1875117d9056606b84070c1a107465d4155821a2d3c5f6858917e1016602c8155195234040868c0301ae101c0ac8b930312102c673418981ae101c1ba84171a6505660aa8239195105565b0810d18060ef41f483c5135609ec4cc405980b206245b781f3021a2d0c338807b07ea0c4414d8155183e207401e878902b22d3a0f9c2010a7214f40f986d717d106260c4848b167d06265a4847116bd05660868b4301ae101c20c84171676432c5b6405980b2056408682010a7214f40f98be903120d0c185849f182a0a2403d41598c76035c20387030df614e429d828306060bfc0a3852d0dba105c0ac42ff80b214e429e8be88507016410085390a7a07cc0c48be880b30a0c0868059182a2d641858bff08e62da202cc0d7080e016418582050816106420b8d1919ee2e8c1ba8d5280b31bec3848b6902de016434642838df61c2431d868c8473035c20c8406840b2cd41028cbf17ba11bc5a48d28840b2cd4243847117722d2465241fb81fe14ba02cc07b07ea01642b3416782ce12d2086c10d051a081438682c103e60cf40898c0c821b0c2411c810d060e07ea11cc239021a01ec06b84070832113a11cc2ff04720c241de83070a7a14ec826857108c6124c7904239821a0c1c18481fb8602035c20387030df614e40f981fb0a761ffa086c30705fe0c0484a80d7080e105c08683ad069a11b40f981fb039e169429d841100f614e429686d322ca09543e182f513a60044235875f171208e42c4849316dd08e639b823904763132086c1f303f6073c29f80d7080e104403d8205069a320c5a78c99035a043465080ff12ae257c141842d0ead111e06b8417080d016641f805880ff16842234059805e016413d807e898b007c153449f8a7214f42628795151d12061608c0c88db11b401d8031167d11b65dc802d169d113e3078cba888f177436a85f0862301ec1fa830904ae28c41418b4281af113c22384790e06035c37d850308da1b841888b68888f1c0c06b86fb0a0611b4370844f16b2111c652848f0901111e2278b5901ae111c38186fb0a0611b4370848186222f1a223c44f088e127c5ac874d07ca2d7c67e84811722103c672842d07be332a240c2050a7207cc29d80b9035e03fc08689630a0a2582236c447093e113c5ac846d0902329420d840d1722339467e842d19960bf41ef874c8903113c5ac846d091e12045e3881f1a3911b623c86b9089f035c28187030df614f429d853f0db6113c68f840d003e11942368d2908ea32fa236c4770b6d035e22385390a76035c23685050a162982236c53b0a72035c52e851114b5113e223844f0bca11b424fc5f30a1a127a2f2ccf708ee179224fc5390a7614fc5288513162d11b6216849f08ee11b423a8cdd1a6a0f7c65f45e599ca2d242f2449f893e120c24685e51692347466583df1949127e694849f19b917ce29c853b0a7e294c2828a50889f113c67e8b491a3217962488b68889f11dc68c4447889e0c1422385f2823f14f429d8117023e119469444478a0607ec0f985e503a214f429d8b69092211e42478d29197e2d04231849f081e106c1f28c7f0c36337467b8d191aa62dbc11d83af00b601ec2e7842d0b1a0a6c22345f38bca253c4d78bdc88d714f429d811708ca11aa2f2c303089d16de2468ca48b3f14442828ad8889f07ec28181f303a6167c22785b7170204e429d85110a0a130c3d68a1d0b2e1c7c3938b2f06822c222dbc5b70a7214f429d8acf08b22b522dbc44f0a0607cc0fd81d3169233f2227c59f0a0607cc0fd81d31692472c22785b7191a179429c853b165a1adc1858d288bcb14e429f850b0b932c7c22889c48b6f07ec28191cb0b3e113c29c853d0a7614fc2db8b1708b22c422dbc59f03f6140c8e5844f0b6e14e429d850b08a226f22dbc5390a7a14ec59484591659113e282853b0a7e16dc22787748b6f14444e0459f8a0607cc0fd81d303aa1c0c37d86e108361c0c37d813905fa1ae45a2834c8b2f054c3a3458980b2016c00245838c7212d22c0c4690c561a6c36f439d873a14e439586a1025d15fe64e815104ae352c585457b940227341b789ce89db17b42f784ec8aeb194432484b4855f0abc26784d113cd0abe4f284d3151d087e42e821f055d155e290819d0aad15ce4fa89f9098e2b3a233c72321c1069e0d386ab238e119c1b242a5816a1794152456985ce009a2abc221211d152e07780268a0f114467c4447a41a0f3a00ec6930a0e2044401801c825f16dc53d4025825e009200bc017088d056e00b815a814f005c0534545802e45ba26fc01709bd13f600b86a28343005c0d044fb802e33ca065c017019513e600b914089df005c32644ed802e197a0a4c017029113ae00b8a0885db005c17644e5802e))) (q (q (ReplayFast.packedGroup 6 0xc52316c6a31b0518965d482948047008c31643e9a13e189485982b082b30fa45e081588d473c9c73981e71e09131e26380d68d331a644fc433586e20cd234cc9f113fa0ae44e5464d9cda3a1c7428e6b024639c2138c64d158101a603482708d2f16ac088832901c2090c17280268cf736a41428e9684b713a4296845f04b507e633b8c6f0cf506760fc89f0833706740cd46958d422e22349c5a50ba50dce51e837315bd1a3e1b68ab88c9b353c56e4495946e0dcc56941f993fa0dcc4e5419b83f212540cd864c8d17054c10b88dd027e1b9c63944cf899e29d2341c9fb027e28f20d1c4f90345047e003811e8d0338f47448fb1173a3e2a1b4c3230f260da233dcadd13f22b6c4048a3a8cef2b0456189f112ea2b122c4c3d907b61622171c2e306c115d6340857486bb168432a42f186ba04c41784671862a46641784641819e210c320457584ba15d2335c5130a2228aa2abc557071d19a63a086648bab2ecc5f441a383460e3a2b6c56d0af21952059c0b303421022051c5d5014610b490f8bca8ccf178c06b465f8af6275a32ec37b171117860a89219236505660ac85e08a3b14741c74651810a441a065c2f3060604da062c0c50195193612e86ac8b6f17bc2f685b68aaf155c356464980d209b2141c39b074e035c1bd82828c7318e414a46418442074231ec0570e6a035a31ccba907d51816363860481db2de40f78e410aee06f203bc77b00ee03b2235c01908d518c617983288c5f1454081420d842208344bb462989be301a313c48f056118961588493213d188609b80268a3b0bcc1b4446b801e11aa263c51d0cd212d203cc07909a2131c5824195981e041407e819488c31184274461b85c20faa177c2ef06d21aa425a4427a0f2109a17fc57d05fd181e27a8ba48c0b1b4406b44eb826e13aa2fbca4909d117ce37484228bcb41e421245e183f604da2ecca630a22297a2e8c489091612147b245b78cd6199c25a458989fa068427f4565895e42f22b1c4d3027514fe39785588a7b1a0434380d68a7718a415e45398bba12d228dcdd91b6a12446e9450d826e0d2a0c9c95d134a064c4d1450b855603c41d086cf0bda17bc0fd84b489e72b1c61344c38d8a1b3c06b44ad8d061a2c06b4203873a1dea0f8c1f10406044a252c3eb09620fba251c4ad0cdd12864218c2a890f121c6e242a18152057415040e981d2461224fc3af07623c02243c10101fa35fa238c1f703de05240e7446f8b4a150a236c5bd0d49094e39486dc82cf08f4129816688d7006c27d445b83ee07bc0e9444f882a1e744258339018e03341f583ef00de42f401384ab05ce04da053c3a10b42029c2f881f38d9207ca223c32d1751101e08f8274825304a401343fb900e200c3fa87fb0946129437581df09e50fd625c86da872313f41c843e983e2080c08843b3a42e091a0ddc101006a06ec01a8784875b031c01343918bc210221afc35f054d0df67d28ee91d963c5c0918f8a86eb13f427f436782222f0409b84e48347068c1a6c19f004d057e0af813686230d9c56542ffa1321774211406d8b46005a034c06d00d201ea17ec44d12a10ac615882fd1c9a123471242fd88ea11dc71742b197623962058c0b100f50a6e111819b06fa073a141d06b0e8900160029152825f0014097427b800a1f0212ec0050bb108e6002825c82b700140ad417b800a05ea11bc00508b5081e002851a814300140504205800a2f8a100c00511d507ee002862e83e700146cf41bd800a39ea0acc0050c61050600291a0827b00148974063800a018a092c0050379047e002908282370014428410d800a049206bc0050e2101ee002820680f3281c2618a04807b00f42688c6a807b278426189e48017158c1fd4005944200f4680800b000a33f45ac8b491a32124c5e24005800a01e41588d1880f311ec005405986e6046a01ec00b077a08142378b5919f9002e06b8407021a105c0fd810d000a0f8406b84070832102c0ac803d199a34cc5c98ce7001610b460183910fb21f3c02c85d1187101660a08004807b01e42388159007a01646a9407982b2043406b84070816106400283e1007a01e466e8d53174633dc69483af085a02745a48b4107222f7463f811f0fbe00cc11d807b001a017c09e407980f22d242458b6880f3056408680d7080e102c20c80051a4a33945c8837517fe01e40a08c3282b304340fd803d1a3234040f9815919f907ee08683e5000907ce01e84711a3105660028b4907ca2f142458d0082ab114c542410d8e7e01ea02cc60d00f500f601e8005056232a41858b35177100f606b840716b200141f283e10832105c205807b07ea0a6c11b803d05fa00cc03c8059199a34cc6738d0100be173c2c6809d085a0eca03cc00500e62e146728cfd1a4a2f2c21684a10fa1016606b84070832105c03d803d08e60bf201ec079173d002e6998ce717260dd46804005821a002c0028bed00f6111c39e4005800a04340058b7700b200f4344856505f900f6086800b00b22dc40f98ba6801700f40ac803d005e0164005807b16d20a6c14481830402422a005c00500b200f400584471706328407f807b0b260552005c00b173e01ec03cc60d171d002e0058cbb07be01ec66c81fb1a25002e01785390a7a432c3c387630eb608e40d480030182002c0a1816900f213a4338807b0536) (ReplayFast.packedGroup 6 0x161c8ee4089807a010c04283e508361064201808911e5027e07882c91169021604f803d0086041c0848085007e0c0c11e80a7069e0e6c05140a7813e0c0c11e803d0086041c0848085007e0e7c051c10d0759027e04f803d008600541f381070212021401f80a3047a029c1a7839b017d029e02b803d0086041c084839f06561f2463c832521ba12cc5d6807b033e0a9c2b7904d0825028e04f83010825027e01e80b9212a027c021801507ce041c0848085007e028c11e80a7069e02fe83283a90dee031c0138141026213a2053c23d00ae0cac3e48c7902b2307413580a6814700f405c9095013e179c0838109007e0c140d1834f0b0e466c1bd83a7070e47740e580c71a82009c0518141017d068e19581a30f9104c60b184bb07c612fa096c12d0261068e1cf823f064a11b403d81a10346015c35983830c0a107c83c86e5198643e42bb83e8808700f435686a9007e010a1f4c41f0892019a158c3e90562124431340d980ae12b406c86e486cf168412e86c10be1056e30e8e8881a733ac069815a86bf015c86e8c78864713d4232431b9cc6266475342ff9e9e266474842fd82e6085c18d42978e0e0b1414b429b85fa2532140c5e30bbe14f20acc5770dde43e206cc5e306bd034e6758b95091e3f72044c8f105a60aba040cf191bca06b471f40798c46464a030cf4508ee3d3a022c5770ade0bfa021c05709f625ea01ec03d07ca0054021834100c2011418182f7011101160308043007a1a241a0833100ae31e461283a121ba186425690b91a12178c70a86a3054d00f60218341050200540308079060a30940ac86a5008a020401e88f280f3010c1a080610d4a036402280d3002a0a0418e8081050500f603c82d300790a0e2b988f28103198c04088b30b561aa212dc6ff0dea1a320acd06504b5010e02183e5008a018402b84a308d602542c380e5069e2d1c2ea88f28087018402183070825022602b8c79184a464c211829b21b9010e141823d00c20224195906502b242e402182f5095225ec8308bc10b5608b461584c306cd022602b8015069e31e43e48c2523264374191842301122f0419a80b502be13ea261c5f3085112a62c386a90d5a0d2c34b9112853741e42008ba485070a6c030828309470f9463c855b08bf0c8447942e992fa114c555429b80c20a6c0728587069e005417483e517662d1c5f488f285d3005414d8587010a01848c982e8866b108c303842885d303945a383a10f92015c23690dd084610a483c8ba50c0a1cd481c429b8d521ab4141804500ae13ea141c30102b3018420940d38d521ab427d80d282231a1c2ba40e18ae217c2030c06100ae0cc41a08c2518f21864843877b0c9e1ca4032846d210e16fc8ee811b0d1a464c350869f0d860f94210844120f2198435440a3855e0ba2030cc9700c1018e53b89d914ea299c3db8a2280c30a6c02b801500c208b408885ab23361dec0e585870656477404484e50146018c39990650952135c181828302b219ba031c0610536161c19591dd002a466c0e5877b00ae0224051822d02221394070839b1782018c2d5833507521bdc3148b4b09d2290418a42e985d2288a19ac5ab1782466c3bd832b06060e9c22f82830196056425140a38b0e08b408880e123162f048cd855b07ce168c206841706420dd4051867f0b3e29ca174ca7314ee0cd4534429b992e018414d869482ab340c283815485371aa432e90650bba0cac356918b1712015c35b829b1a2a1ae418a82db05d2130c3bd855689871aa432e872d098619b22abcc7b043e01cc84384b50bde1aec2ab82d50c791aee4c6894712fa1afc4c446b98b420be41bf85f083c71374160405f80be078a35bc04105ee1a5e27d86f90e02302234ac061065625ec02b80770dca0e2439691448c7b114c539455797de3192261c72d0d521a5408d4061992e018212dcb4701ca31e20adcf6909223d82030c015069e0e7c61280610f9231e402b828100ca0c9c19283e50dde039413590dd014e2d1c2618c1d00822f040ad825b179a1ae2261c0570606130c2a1863d0ae2155a12dc25b084202d4314425b84b6052a22fc0cb08be13a224bc701092d16d62da84e88cc3477c03291dd01ca0afa030c661069e1adc1178b47200e155403080e50dee105c04483e719861a5a35bc6610d4a011420b80950aa6019403086f90582034a356c013211919861a7839f0d5a08f43308b4b0b6e1b24360805701ad198664b86ad047a0d3c1cf8c250cc216dc02b82390d6e2f041688bcd18f2437435cc85f171119861a787350cc20d3c1cf825d0be2168c35246b7983a1f22356c34f060630943e483270d6e015c35646b78e6a0e7c12e85f10ae2015c31e8c790aae4372359c0570985155e1ac85568bab0f842ea46ad873e130c330c3270f9118d60f681ce80db143c03645978996165a266c7150d99005e28780168567082c26640ed856603b21a9c72106a515168eb85448993143c26442f18c6a0bc2287cc11043d101604580870122087c013411f84ae047a018c031080904661cb8118899b054c330418f8a1e063a03ec4cd00f91aae3ce8cc2872310441c8849681473b547bf8ebd1f5a028c7cd46a98022417a1b9c3731585125624a8abc8ba31aa42e887048d533d6c7af84911c4d189e23c86271eb104c6098807a8d4b00541f346a386b6)) (q (ReplayFast.packedGroup 6 0x13a4260821f01e246440eb813907d60f6c1e9829509f2095c104856681e30cb410f852b0ef60fac1ed84ab09620a5413a8bdf08e206fc1a340a3814646440eb814501e20f94148840508420ece05a859f181903c605181d7028a04e48c8832d04ee13a424d81a90982087c07883df052a095c606826309f2009c10480970c2e33440e08de71bb60f446ae41c1806a0eca078c1c107d203c2051c27709d2087c20b852b03ca11c405182910d09028e0d483eb0956028a2b3c2e91362185c2f0829b88a60a6a1e8c3d10acd0bae17584b4824b0e8410f81490249185e4a3897d0bc2262a303c77b01c2005a2c0d09101c21cb42c044f989f20752302c855082a1dec054918f230a1e7483344fd85221702272ceb708910f5e27e8ac0854b41e405a82a5238e347c01383d723250b3e4ac84531475074e0eb80d103a613e41ed83ea81ab0b3c516408181aa0202252c10502023582133c25704ce09942ab4005800a12940df44c394660b5c4ac44bb88ea130c25d84e4842725a453a89d914ce084c2f0460180ae14ec60645f398ce17cc26982d713e117ce4c584d3128d17668d186708bab0a441f74207840e035a2e4c2e70a8916f64c482d715810ade15b8e408b0b0d2c26e86e48af31bdc236457196fe256c4cf836d12cd14f66c080ff1b8d100678c8f1f08ee3c52188ca4b06220c521eac3d50c02110a05bc199016d06ee78c81bb0af10d8e2c28dce8577021424884771c7506ee78b8f1b0cea3c7a0d9ce731b923cac787859d037503560d980d482ef02147d3847f1c7d02167228fab08f23ee203ec5bd00fa1004042862d0162145c4b2407d852a095c03e81771b1202c415d417786c605dc2f0853c80fb04142b8807d1e5e3c2c2978e7680fb0d8c30a807c8ae30aec31f83630bc215c22dec29504ae079c2de8da31b3a11dc6cc41e7810a079a2dec5bd06c617842b8863f12b603f46f545bd81620aec78f447b9f5a3ecc23b8fa4874f266430a8e7482ef0d8c04283a715c6185c30a817702ea04fc52143a786c60214571871d15d50d6e7418c351e610d1e30a835a80bf0c6c17f847b014e163c5df8e791e62374401a805e84930d141a3421d843a09243bf81150cca37040dd8ede834306841d345b983de401a048c091011e00522dac72b21a915fe41c88330ed61e9c0b889ef1a7914f631f8570857718fc29e899b0afe26a2044c9bf13722594044895280fb2dfc4ad807d1375077615d81dd057916b608281011aae26646ad40a38382266405141c19b1639e46e88f4f0b3a03f40e041b3836206cc6db45ab837a0a52264c4c917c2167e1a582ba8af72a4c5478515145115e62ec85130a2e2cc2199c3330c4915d66f280fd1b3901ae03582c08ae718c41a74401961a0b5c4e3404385ee1002018c04307d5002600480308ae32bb4577836d148915be14a833b1751111e2238cc28ad7384c70b8e1b1aca0ab47024557932a25242b58c27131d152e25590bc8a1b0aec0fb81fd0a19073e0fb81ef039d14f64aa82d71415141e1a586e489fb113422989a083cf3c6c6bf8e7103ce3c0a14dc29b08a2284227dc5f9102903ae075854a80431be401041c78dee071a0e2c44d12bd06fe0e281bf00f513be05b816288f73d2c7d4847b1f79087610e859d0b263da2262ce7713323bfa23ac4c508ea13ba25dc2890975130e6c784c50512130a272cd0f09c913be7048e8089cb3d5423b8f68898b3a7c6ff8e7c89873f747b0847b1f8912ee61f8d8d08ee364a254c6f7095112ce2da834e85e3003c2d6426f84de192413685b90b7a0bc42bc819b001e006c5f3406181e2029c03044a98dfe1c1c2634441884210ec22042f184de1924178811e88eb123423a8e94868f0d1c00a44a39d3630d47af448792c61144529446d8dfe1c1c38584c688d70cbc00a4311862247ca1f4cc35091a3a421d6cacb0fd611a21b7cacd15760dbc559435b990e42c4725847b1c55081e2f1835b098a081a1d3c4fd0a010e9628b8a268163121c08081051ab102b605680b08027004c62e438792f225bc1b7896c851f27e44fd89cb051e27da1b8d1fd0cce2d8a1b1c57b0cbe282c1b68a02810b291c042404d809a31c219bc337021d0d3682b8c78827b426409e9078866f08bc2aa841907dd0c965e68a68856746dc4fc42839b363a247d88be51d65072e06683ac83470344013415f8bda12d20acc6ab217905060728e40825b0bb4221412386c60d9414e834c810b021457a83711619046e04e8ec881c315f407041099e4a3c8c3068f1681e33d2461a8e8a81b3172422684531365001602081c5037e001205fc4ef01ad029e61a80a39d0e11ec74840959f4e3b347c681231dd502165238a4c80cb07d431a40438f3a42f201fc41d0561005604283410086005401ec7b918f10056042803d007e019404a8109002a1cc419b83a90236112c3304015807a00fc0328095020e04240428c7900ae12cc00a803d007e019404a8109020e477c0968141021a31e402b86e5175a1a2406c84ad02be385485c8314802b00f401f8065012a31e402b801507ce106c0838109096602148ef8141074a0c74141408988b20aca042c0a3010a0f94044803d0086041c1f08073014e156c028805708922ac4190867e814f0cac04440a3810a0f94044855b007a010c1f080a317662fa420d88f28147) (ReplayFast.packedGroup 6 0x87c2f780050e56149436f84b9038e00848e080290026017e1ef85c104ca3032014c3e309f9004e1f585bf0529003e007800520ca3092007c00520ca135c070800f0b4a11bc12887450be2176c0148d31002500a6007825108de0384002906509ae1464009c463060e0bd4146850d1819003e002906509ae087c19680a300be3034007808701160f941f18291232603a421085db0166004c5d281a720f1004e188859f057a007c24b400f800a135c83280a3181a1dec007841b0c0a186a007c00509ae419410f80a300be3034070877b065a09dc26080130b460f7c1e1840d00da150c3a285f1025a07dc1888d312246003c09c807d15c625144f8400f801e01ec0d98067020215c2009c00509ae419410f805f181a03843bd832d04ee150426084210bb617c42c5829507d6095c13182e1217a41e405a842b16e6004c231813905ee018404286f5024600a423a824b0b5a1152042c559041216b430b405f814603843bd800509ae0cb4337827720ca1304208854f0aa2146420b841d08c6303415583a104ba021414a8073010e022c1f180a5016e0c5409c885f02962e2408b835100be319c06484c5074e087473740c9833a12540b986590ece1dac3f888392376158c22c8ad8816f0e841038701056e1c3c26c40a580ae0af2051c21f000a03843bd84d7044a149c8449191032e1be483f80a30a8a0d2c283829100da0a9401840a3800a4194606408596d600c203dc07b12fe25f44c2898d0356261a03dc0a308a20dba009c31500a615a2007c08103ce021431f8a3e800b004c1cd80050b4a0294396833d04aa0ea419582f5001e00440f7837f17120afc03d40a5800a1694009846f067a1dec12a800f065609cc03dc1dd12f501e6096844517c203aa01acd3b13121144564400580260cac03c80a5002a001426080b702aa01ec4d880350b8e1c74174820b018605442bf40b798f634542738a6714e6276410680b680f30294009832b00f225ea05bc71f0301029619e801280cb37444cc8dbc80933d244cc8e8a8027004c612401783ea07f42774013802e107400280130b4a1eac02480af014a01363728c0c8027005c20a841b083a001400980dd062a0ac41d6832d01a1005e00284e9009a16941288065082e0f941ef840d002e292c1968095015e110c4d8807b0e3a355408280c9006902be01084f0802f09442d2821f05ea0a3400b846f0992303204ac081098501ee2438453016d019602684e9012a019402685a50842176c2f881c70042094427480050466087c0b280d907b60f6425880b309720e4436f80af0dfa01ea06cc5a50842176c2f881c704a212fc0b0814b0561019602684e900ca02562558094819325f4090898880cb0014026841104a21694274821f01920f6c1ec84af034214b417a80648193013404ac29307d5013627480050982013406485a307ca0f7c1e1840d065a025452583151596034687391f2812b0a5412b832d11da190c04a82cf006a04fc2b34095852a095c003832d0466087c261855704ce020442f82f7029610040b1812704f60bbc04a85131569032627480d107d612ac06440d1843e00140268421065a021c04580c914960c4418a80b5026a009a064c00509d2013419688ed098201846068d2d13621c7401a82e90c2a05d205bc1c5090d028e29e847706c5019e6dd8df308fe37b2026c005082213a4119821f00ce0bc442f82f7009a022c1f18291080a137c0b18131024e190c37f87070e1601ec1b2853b01e501360338139009a0cb420b84e909820fac14a83d30431019e026832d000a105c18a806701160a4402b8c0d0b9214ea033c4e909820fac14a83d304ae06fc261813f006901361968005082e13a424d82770982087c17f81e518ce18fc15583a101360fac14a806707b212ac257825702720bdc032804c813709dc1f1829106b61e4418d406780ae0fac25584af032a08e44c640658bda17bc3618582809b23b430b869918ce178416b8aa2802f17b42f78021038e170425c8582800b01940028017067a425200bc0050b4a028c02681d7039e14ac3bd80e1002e25ea01ac29b128d0016032822309d2087c0518005083a106c06880c9032e009c1ed801507d50016051806504460e6c27481a90982087c19580050b46105c1f283df0786103413e907b03ae3fac7f6819709f201c42c0813905ee439400c8257097e2e2432b86f7038e09bc23682ab0b96084c01a918d01b2159c09d81db05d100d632680351aba0a246f34035806a026c08d4035806a03043a9875b20021e1c14c824f1d9d001603284e901460cac111839b043e00148c8827d03ae3fac7f68421032e13e40ea85810bb60f6c2728066800b087c29580e10bb200140a4897a81470cf4032cc2509d2087c032841d08360344064816301460c1c17a829303a60fac0f583db095613aa051c0c9083a028c1488405028a065c18a81ef05ce444c60640a38836107410f80d10192058c14a83eb088e12ac09282b080cb13a405185a5060e0bd414981d7039e019420884170a560fac070873508de13c41ed84ab095e066c05b84ea8147028c07883e50522022c1a381d7084205141d98404868f14841a3814500ae15146064347862a2b2c1a340f181460cb426080f1082e0f7c20681d71fd6111414a81390433095c0dfc56704320f5a078c0a3065a)))) (q (q (q (ReplayFast.packedGroup 6 0x8e1e0802280fb0aec0bb406580ca034c196810f00fa106431c407d80ca034c18a8641052a111c19e8345006203f461e807d0b6a1e8404d810a80fb0a5419e8c3d01fa0dac1a2832d006201f4190867700d608a463789f280fb212c11790d502261bd4051851c80cb0d14018850f021e212c19c905700ca106406380cd024101960698315021e0a54621850f067a0194095807d071d01960698315021e049c14a826304ca0ce4425850f06d60cf41a280c7019a009c06581350d5e1b6c1c180570e26437483c84ff083e415c018806507be117a032c0f5022e04a430980648253337c2488ae4822f0a54131850f021e03340638027022e02e407281130412415c6218277006203d402f8321188a265c66f860f051e00bc3418175025104d6087812720ae310c425850f071e147439a829f056a07ec66784b48263337c13f849315c904b600f82e7171104ae1c180570bd64372094c24718761dfc77282df1f45049e380844b21b9049634c837304e2309c5178c4f1545048e2268052823f0f343bd837481a7043c08f830105ea0a3402b833d019e106c30c884b02ba463c20e80f501fa30f4069813f0ad603cc30a85af1531047e087830105ea212c09182a1023d048e14680e50c320b7438081e0823f0cf4087828d019e047a090c3eb07de13a42fb83db0c41047e624811b81fa042c61e410580620aca080d21b158903f60188cae81e70b34516836d152d03c61d7805b0e7503be42585aa81db3dec6d28fc50a5e3a4a047ce4102f208da018c08f067e089c1a1803080d701ac2898511147d026e12b8007047e1acc2f685ef0951022e11f806f004d01ae56e8517147501966d68e9d1f0614bc7ed405f9eea3684747852f1f75014e55d8a3506da2aca024c579097d00fe21f803f1ed216547b3403f8b1a163c7b54031a07e31e2014ca770a2a29ca00ccde91c8606b478e400f801e015c00c80290526022c1488093067a0d146068601057a15140cf82e713a6150c2d0805e801f003c26b8029093600641498291067a3034155916d006a026a007c019068a006401482910062003c1f1855b00ae3034300820300d5003e014803107c60064149829101262fa413b833d001d00c600c80290522024c1f384e900622d2c36a86c90da641942ac81eb16960be436a90810c0100c600c802901260f9c2748291000a00c436c91c1007d00c600c802901260f9c0028293052209dc19e832d06061dec070866f000a13a402b8c0d0c0200c415e83810a9e181402980490202019206ec303004100fe1c186008063015c606803f00ae30341d080d6805300c401480dd0032192c36086c90b42087c2f684b5023e0a52032c51b13321fa46df402980320cf406e803106860d1401483030db2303402b80130a160ac2018c019068a03841ae83ef00320cb406e8343068a00a40328031060609dc024861501a500c626b803080cb0fbc00c8343068a13a4014830301ba0cf40328277181a0124696803480cb00641a1834509d2130419e802901ba09dc2f38503083a03b41c0806481db10445e8852d1492302a018c4110c7200c414a40dd80320d141a18309060200a2041caa313e22b0c2668ac480cb020c2d680dd00c9020e4c689811312020c4bf40b38c7e2aba00cc01906823092024c2ff009212342488e228033006407686d5016603bc00a40b3803202cc07686d501df430461240b387d6006407686c90d821b4c1f785a1043e0be4325815f0b7e16ec097839b016503b65a58018807f14ec1ac82bc8033015c00c80ab002900660558019043e008436783890d8a0d3c1cf85b701ad006605583eb07de03843bd8019095641fc23184e900362dcc1ee401980420c0c01f80210eee0c043bd834f003225ea075ca2d058e288a074c1870029014e4ac897d131a262c3db894680330c0c1bd832b00a614ec139801900362e2428340dd81fa33444cc8d8a81b319ac1d28a9081a30a4422383ec819312942ba40b7850e0a2c6b140b3869e096425940af824e04aa052c0ef2299028e0fb80ec812b0cb42354087848604a2042c2410a7101f620d844e80db0da4136401d8a660072030c4cb0d1500860028021002a1bcc0108005002a01f42d18417081a014405780850ab601841908b9712d226244ac85130cf501861cd81d71fd609f4111838b021a400c03680e108d20bdc1908060810b0084612407d800a008403dc01507dd01b683d81d503322e22010c33d005200841e1828d00f500a619e802880c300d41be402980420014030402180520014042841b0786103403e833d004217ec2aa877b01c207bc0368c0c804300845258321181a1e7401a847a80430254010803480fb0214206841b0b4600a413b800503522e6c7f580af20060c8401a8f8b1d1201f46f14085867a00a400280850aa6155437c81ef0baa1202042c277000a1754190800f801e45b4606407d813a0702014c005082e01f4014406180c2094403d407d85260fba03dc057181a0b0415e85450a7607dc8ca846e80c3424c1f74029867a105c00280290a4a017e2f984a30f02319a014c417082209dc0028321001e00863ce8c0c801f00d40ad4005800a003c29291c1184a003c10f85ef000a1cac29286df09721a6c01090f703de071c8e0802900c2017c10f83eb0b7e078c606406187c6424c2e04029801e) (ReplayFast.packedGroup 6 0xa7401c802700e2098c6124039a1ee07ac01c40a38a52463c05488d910aa1e7405183ea811b17ec0a64039803e04b44e98b88805302440aa8029018e043a014c0290072150c04680d3223a01942ee81410062462c5c48587015e07ac089408d82aa150c1c1808c82ab00a472d414d9cb6150a0a2c09120ad00a60148091028a0e8401c80311096043c82080570bd61a8403284ad015d00a601c81450742024403280288297107402041498bd6324a0a2d18f008100e604885a10a8601fc1208039021e463c2f5884b0bfa137201cc5a10a86193c36486c1222a447401885dd048207cc06b84c7010a16ec3d0402f805e00e46b4411f96c641e408f842480131644004413b84ee0142004c0090f8904d61498015026300c4055412b8b0a1514132808482533b8c7b48c211c55002e3e6873900b610b400583ce8237046c1d0839b1819049620d800e81b3102c06c411b812207c2086c20b041e27c2081c96d12de0e1c1b6852912ad03ce2fa8ffc81d70a4400a40cf9dee1854777407785260192034d19b005300a44bd80690eee01da034c0e10ef602142d1800f00531dec07085e700ae00c406780150086043c05c84150836425420e82c500521774042918f16c6168430c904121ce01a453b8a6b031e29c2034c3ef07d6152c25d402980620054087909503e2212c3bd835f00d22ce4014406980ae0d7c86e822d00d1033e01880cf01e500a601889d9002a015c86e822d01ea1dec2f380cf082a106c20e804319ae0b148e08029041629b453981c3102e3ad47a48ecd055a3672046c5dd01190366221900307c20f7c87e40d598b6135421c40af979a0d3a04dd1f5226a2be2023c0470205021e12b916c8087010c4e5809b0746010c4e580310686021a04dc33f1465010e021895901b20b5c06a404381b20cf402180eb01b202bc0b48057187a186412b8261013503ae1a280d99446036468a8437045a02fe0728106808702fc0578a3b00ae113451a804301ce3fc48d840d985a628ca06ac33d146502fe05f84c3024a316405fc0af1476134402b80d5233628cc1698a23017e30f430c825704c2046a05fc0af1476085c391854d14660b4c5118729100e1ea402b8895187a0e8407286190676095c5178151233a3ac405f8a3681ab28ec02b844d146a010c07385051fe228e2057c0af187a419418280af01b203544ac40d981b202bc5168c3d05920e6c51180910025036608680af145a0b2c0758349146502be05780d90b0e256206cc6f1147a036451b880d024b0cf4511410d863a2562081c4d707a611742dc844881b3135c2ad80af946630f416b82d312b2036c511404787a61be438384d70ee1010e51d804307fe28e4391845312b200c47d785a913960f1451b82170996152422c83fa808728ec162845312b10106018910101e500760578041045a00c4181832b0682161c092804723360ea483287130dee1be400e8a7f13ca289c54787b7152100760188139098200742bd89e715022a4c0818d79151611342d48a86803b14c42608307061600c406c89db13ba27244f483990bf2196c108888b003a200c4f191db0086277a06cc0311496130409c80f501b2289454185150c5e0bf40918a7d029a053c25f897307be11d206cc13902a203640914107806200540894047865600c40578341045a0e6c0208125029604341788307008e161c136803104620abc07a810707de466c20d80d90506184c7e84125860602bc06782d0815f02bc0e48046815f0c0c83280ae8247135410b82d8815f01041818031149602bc116801523360ea429686f50fca140208bc03101e7005408740478062005481e4041808e010408740b38c7e10e461440a786860d1401040438606010a04dc9cb147628bc6138a3c810f175c5114083889a2aea032c345002744040098065060e106c20a80cf008e04e40188afd065a18e419e832d052a095c42590570f3a015c04390dd13a617aa032d101067a020c0328012811f048c55a4065860e0a5412b82f706060cb40678047027200c452580650c720cb414a825700ca00c4190884b019e23cc2748d2d010e274c05381051a6e026c55a408780620c844768125022e1a641388373089a1784552406580620c8406788ed077a019408b869904e20dcc03587230bc202cc24c40838026011c063822f0226038c04383391096415c88a80cf02720cb4181808f06c200c461e80fd0416020c0798d36824f035c1938406824b0c840928116824308bc87f40d3847a2d4c12d84ed04a5028e1ce80a281973ae46d0817d1d1d019620d84190dc5004e08780cb00ca0bcc06980c7019a048420d85ed0bde019406983eb04860a5400982eb01150486371851f08322b2c09880a7814e09fa08dc031147a28bc4e584f31475032e03282f3019603be06784a08197043c0698345067a03bc19b82770062046c0658121083a106c25e89990ba104861f784190062032c035852282370d1403282f301de0cdc37983ef08323cb40dd411780d607e2077c06505e60cf41a2832d01a6043c07781170c72106c08d41178e6a043c06680c7052a095c1218263004e0b9c8b481170aca015c10390dc822f043c26083eb083600c434c8d3704e2026c09240ef81a60cf4196822f20ae03bc3bd811a81970dcc269819c8147135c1ee409b889a2acc55d8ea91469)) (q (ReplayFast.packedGroup 6 0x14370869d0d422d8c2f240058a4a1cac00283e50aa5022688a852521d21cac2ac808583de013602b804c8103020439585250ab207bc2a990e9222a015c60686e507ca0012040c72b0a4a15640f783c1222a087c87486e30db60fd41c1869d010a02046064085854e112c05a84248103180c37240138236004a032c11b00c901fe08d8126804f046c013407d82360a0203bc11b098d01c608d811080cf046c256405d8236192202cc11b0401014608d81bc808b046c06b403f96c6109a01dc11b015a0aa2016c0430d1e0402005cd3d06a60b6c31d800a804b145402c400389aa222c40388350bf2202c40185150a621c7435f865b02a213cc06191db1fea000c09185b30b8a1a44253401f832235ba00cc2770032005419f87c88033000459c400b80020c52003c09107c2003a001c39909f50006003804509260114003849100060004028800b0832183c30a8fb680070004001800b80a209fa001c05108323f6c3098fb4800301441808001000634dc0038051035a1bb2001c0010c1e011409a8051000e0c04183806700063bf46e68d87081600cc00c8f1301fe027401f80bc8007001c02881ad00b9000600f800300a20094376813500a2001c17a8033005a36c47dd8fdb1dea03fc205811d00023e840b7809d1faa02ec1ef875300163e1a016c007085e011417a803b005a01f403b87530eb21d7408a8825104603cc2ca86b50c3e1914038839509160d5460c865b0c22312a03ecef108163b92016cf8f08163ed2012c003005a183c01240718bfe3082012c007008a04d402882f500e235f46d08dad0816365c04e80770ea61ce408a87cd18423064012848b07be36aa012cda107da365426085b1085a0f2c01283f880ef1ac4003407180a2001c019804505ea18547768fb7047604742058f91076202742458fb107be3dd402d87370ea607fa016c051005a017630a8de8805b00b4205860d1bc900b602280030d6a163c00382f50c1a370c6ee823b0c3e0ec42e7848b1bc60f7c3aa8dda8007014418080031b9a372c3068dc48007011409a8051000e0c040168f291b0e102c78e8f1301fe000c04e803f89161d4c0058f2507be3c22016c301005a102c793860d1e3100b60038033026a0c0417a802d1e363b746c28f1101fe047404e8001017605bc3a98f2300160f7c783402d808a16540038033026a0c0417a802d00ba0f7c24f860d1afe3b6c7868f030476047430f803e80bb01441808108805b01142458006803f007c016403f8b9e02742d8800d0ef900b61808efb00a23bf43068ef8803f014400f8dd51bae18346e8401f800e04d40228051005a3d8c21183ef07d6017423f8f5709ea12ac3198463064615f400f8133081210f421d820502f612b42a885f6805b001c09a8309008a0bd4183802d196a36447a5848b00e100ee2e7809d1ffa44d40ff402d80a20c2401f8007026a00ec02286b5013611fc02e82f508460fbc1f58429005a36346bd833509ea12ac21e843b040a18cc2318323030a15442568460808b014418480451fbe18547df4045808a01441848ae4808b0c243078fbc805b108c016858f0d6a10cc04d860d19363b84763811d0c3e011403b87a30f3e04543b1875b0f6220b40a1800301820ddc1bc864502d605b407b809906aa1c94304867303d101de05a87b3184101c6771861f0d6a32c42ca878d0ea61d643ae8115104a208c0948c190c8a3ff41aa865b0e3a19f42e680fa80cf019c0d881ad1be1019e6e681af1e5100363b2875d0286003403a80ba807700cc016803b1ab5014621a806700a20c04183841b082e075c6aa804280cf0c2403885a50ba6003a028c07700ce045c028800e80cf0144039830900ce003a03bc05100e60c2484a8071801e07c403b405180a201cc1808309068a0d0c20d802100cf412403b4007800e0d14038909500a20d1408b800e800f0c1c66f807d00ce0c24183807f001e03d403b8029000e01745d58bd3055a2cf203fc07d00ce0c2403f80770836412203fc07d06860c04184802080fb1a4c028800e80cf0a4c028829301d2019c1848307086a157c7164071860e337a033c3070bce337a017c44d18b500ae0178df9005a35d2000c02b02861d843a5813b0001014e05f8cd6807302441f7402784420312008c9d9006225a2002c72b011a447401484e1215a004437f83670d8a0012008d0f703d60824292872b215a023426b84e10bde14a42ee8241004e047c0a483df00ce01fc5c4801f08ca14a442f90790bba0a8c3ce85eb23821cac014807100a600442288081008500462948b89003e00442ee82a3048200e4169864b020613740954071854602c431d84c1048200e432584b50142195c0e6808880cf2e2400f846510be025c2f586df05e60c046d9807100fa021403380ff050a08d405180af08ee1244718852f1c9502be1f880cf08f204740788f7c814703b40518f850a5e3f72051c59d08fe2eec02d8e3280cf019c05183f108f237ba051c477092236e2042d06d1ada0fc423b8d6a80e3304c0388e0308f23a52038c477092237ea01cc1931295009e87b81eb0e5617bc88e8027081a0fac0978085007218dc4e940398bde44743958027081a0fac0978415016a43dc0f58525034a11041c1813c804f14948e08029181a02342928029014610841ef83c321ee07bc0f691c10482) (ReplayFast.packedGroup 6 0x4e00890650e6629d40148a770026276431f8305007a0c0c1f8403d802200de09f8743008500a6874801080470cac54a4013a2ce004601b803d05a6004401484db14de054c3928c2500460114018801518f2310c009403d984a31e40188015007a415c560403d94d6011c6128031002a31e46218043006e020c8c98d2d078a018455e4029806e31e4011804500521c8c6348615007a020c8c98d2d078a055c55e403d984a008c0228037007a095c63484f30062005463c80291886212c1698a67038609e43cd4029806e00a401180110982011c6288a6b184a008c018801518f2310c42580430f360db41924047984a00c400a800109cd00de6128031192100a66128023008a00f412b8c69184e323a011cc25006200541a64011984a31e4018801520ae309401488f3184a011407a803100460d3c00884d518d1008e6128031002a043c612835f006200540118b6300fa178c63c8029188600dc20c8d5f071e00b469b4023984a00c400a803d18f2015c5d6835f053e00dc207804b07da01bc0ac808b052e008a01bcc25006201ea014c02906bd007e05b801e806700a486e401b811a00cc01b801b011a049201bc03700361b543698054801b003408c403f801a1de2015c00d1021006e196803700e60e34295808d071601e4185845b01020e3429580370616116c1c58079005601cc023808d043e006c02680a923ce098c0d1401b80360e3401b830b08b602341c58087007e0132043c38d006e0c2c22d857704ea452c372408185ba303203cc03705f232e2015c001006e193c039808d0a560e341c583430a520c84207804704ee1abc17c830b1972116c80180350d0213a41f283df093600ac0268b630b9601e46d08e8f1f760f447ba40798102183c74640738a560e3401b80558616075a023c38d061900de2958ea1011a00dc1c680a6806f0234019c38b1849002e38f8947042e05440058cf1131a0e2c009c8dd0085002e0a884d5042e260400580130ed220d40b8849106a5004e4c084d5100e004c22b400b82a213546378eab02460dac40381390f5220d400540138a82303401a808709e50026004801306560cb4612401380120cac009813f041605a400481a9065a0cc419080450eda144c2a381df100e20143b4876f02e606dc01983730f360b4c14580b3158900ce0098009065a01143b681df0416144c09f816906620c842a388050ede06dc1b58c79007a09ac193835f005200cc01b86e2808b29cc1698ac0806f140c004801302d20cc41908095027e082c3b6854703be20143b7901d036900ce63c809f027e06a402b863b0616192c32984b509720a7c022909d156a1b2c06a85130c1e395a009c00900260cac008c03100ae27c407e82d30aba0042009c32f128d00260048033002600dc0558946806f00c466282d30b0e27c2009c009006605a400a801313120b4c1648ac10b0e2a6a009c13f04161db428984d103be05442a3897d100a1dbc0da82d3059202e455181d91529002600980370a261db40a8897d0e46082c09f84d10a8e201c3b4817300e6019431d849903be20143b781b504ee0d14556800901a900de09f820b02d2015c4c48aab067a0d1453c8321006e2b6a009c013131200c44fc4013868627b4289894708ce201c41a8057067a0d144f880fd064227ec30c835301d618ec00940378c32095c2f04033802229cc6318a66801b00cc1c9800d006e0f7c219400d801a011c1e3824d085d0036218800d070a00cc1f18392808f0c2404d4037870a003601b8489086600dc0068419090a0ff201bc0ad00a900ce0198433085e164461887390f862bec1df8098806700342178c310836103c3e883b901460eda006c00d006630d41e34033813600cc18980548067003403c800d006612241c24033808e0ee421780370726026c01983b5001a18ac1de84ab225a108a01bc3bb001a00dc0504047885e00340238079891e0ff2023c00d0b220eec20887d7076d00ce23e800d815a0eec2198055001a00cc1fe81af0136169c29b85330a6a14c41e1804714a622ac52d8a5907fe162475f404787fa026c2d38d23000a482c23c83b48067102c1db84f70fbe1e2420b83b90136015429b85310066011c52981ad21960b0c18783c6808f102c04d85a7008e43941e980e70886190c10f862b05d9011e20580a507aa0f0c04d85a700aa14cc29a85311642296449881a1027e18ac50b82ed01b100ce04d85330a6a1464019804719aa295c1da813f08e6285427183848067026c29b853314a206b418282c2801b003404d85a70a6e14cc29a85310816148429383c3126e2c5c59087e700f100360d483bb00aa00cc04d83fd03ae0c3c17d8381078e0fcc11a811d016202bc20687df076e0ec404e800d090a10c41f2838481630eec1dc8425219641e43c3921d079102b6185809a81471f6c1fb409b81360ee4307842e8143028c82d409b8756028405684330b360eec3eb83b70822026a056c0a1015a0f7c1dd842f072630c43e887db015f103427b83b6815b0eac1c2841709060ff2051d021186102861d5841d083610cc04dc48d07f902661e3830700a9025e20b800e811b02444e14027804e306a044c09100c9021607381068103166418c4005a1d24454002808521ed001604080050daa44542948525070641e41e1900908490016292872b0112))) (q (q (ReplayFast.packedGroup 5 0xc885801d0032005c00180570c32095c019809100ca0c1431d81451886007c32d91b30e3a1e9c419867909aa2b041388c9c803f010c56f8ac315b60dcc7968024803b02442c380190062043c05c801713f6196c02b861904ae310c4f889fd0086067408685e90f761ef43d48773063e077c28b81b8802f015c001855d002e2ab400cc3450005005e2c3809100ae000c2ae803113da2a8c38e861904c6039428780db002e2a9c0138043003a006200bc0570006157406d8aab006227b455182150e3a005c00f861518861f4c00e8042803f1c742cb8b8708fe158200ec031027e27b200cc0570006157455580570006157400b82b9155e186413290dd006603d40488019029e469c6968aa5089a32dc5fe836b06da308c550829f0122212c0b38c4480331d1c091844d0a12212c5528bd91551005e26a80db1555004e4198562800f001c009817f03060fb2009c0070022003c2d1874509e20c0c185802100ce09241f640078022003c1ef800d000e0c1c2d185430ef613c43a2801305c2000c14a83330ade01bc39a807e8027004400981470015004e008800f07be103410f85a30a86013c009801701c2162484886a716960372009c12500230244001830b00c90036664800d0022154c395800a8023025c006c14b0805002e0078417001a4704005400d801e105c0358269001e106c007840d0f3a010c00680c9006a0022006c00300ae003c2d1809301d6150c15e400b801e105c2d18d2304562d2c60685430e8a008430381f70a39000e008834100220cac001800b12d2004c53980190c8e201c41a87a9101e200c229821b18f61c744bd82ab14ce0e5c32d813113b2062c7fa91a5236634f40a8860b0b8601d407c825f0e8e00ac006803f0f1e0d5c33440198026002c2678a728017000c63d801300220b544c482d5065625f419f800a800700442c38011003e41840188015002633140118019116e29d4539801d14ca29dc1958a67000603bc021402380623314008801304ae00a412b8031198a00440098022803f00c400980110b0e331400f8257005e008e1648a9b153a13cc011402f8022161c00f825700623314009802994ea29cc2798d50803f00c40088587198a004c00c8a7514ca0044116808514e629b40e1802f10061f8406f83c5100e20d426a8031002a03d40088301003e183c034805e803f062c6a840138022007c0148587003e004c16a80110e6642b44a3402992f600c4662401f8052004c16a801120ca007c63d863f0712263200fc169002a004c01b801120ca0c0c08b801f212a337a014c01120ca00dc182802907e100de0088733006d00a6008830320c9) (ReplayFast.packedGroup 4 0x8f40188295069e0ca417281ca801f006c86a86f50dee08bc29f809100620004087833920ae044c02c80e3001e0a542b9400f8122003c048884b00da0e3a015c00f0005006e00d8091021e106401584d707dd00ae1178651063a00ac0448002805702442b69066805302441f54027811e005a011cb630bbe0dc2010c1f701ca017200dc0910241002e2d3920b16a2002a00bc017000e00046224017802e16641228007012203d400d8009132e183c223818900b63dca00dc0910041005e003809101ea091402f8fbb0b26005c0048446802f03d4065400f860a0192006c4c100060cf41a283430642007426980170f8e319a005c04909d1001e011800700060cf400c40078046003c00284172382168c2a1841b000e00341f2800b044a006c0e8400b801e0014005400f8046003a012c2e30059008e048802300ca000a011c0910e92008c36985b50d121b5411e86c10d9216842f6803100ae01dc27440238b420c1411e877b01c201c432a4021852a000a00fc3430005007663e800901f9006600c8c0c803707dc421804c802f319c56180171929006600480031a8600242de800306860cb40008c7d031a13cc18b82571a95002602b80030c32051401880eb00ca005c00d804304ca437401980f50616194c325909900120b140858104802f)) (q (ReplayFast.packedGroup 3 0x245bd400f80120132005cc67001302340048091005500260088003067a002c048800300020a5400480d08017010400d840f0122000c4258339047a0194007800700621a241ef82f909d212dc0059081002e34da00dc04100020244001829510960ce406380cd00ca00a4045801b05f204da00dc0910006019401c8689001e00c42fb4017804e003e88a8091045e003c0898001067a0c74018832b00422ce4031400f8122043c007801b21aa1bd437b822f0a7e024442590570226038c000802d002e0194196856d00a1005e048811301c6001c4258339002e00c41a78053093a15dc1b2803b004a3cb2016c0910672) (ReplayFast.packedGroup 2 0x2001c6228003001a091414a8257065a0d1419e80190016005c00491b30cb600143d38013002100360038015001a23ca002c007000a149420f842921ee07bc874800f0e5641e41c1801a802b061c00a83e50526001c209401ba26e44cc0114019803e0072004c0090031005e004818c8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28208 : (runProg 6 (evenMask 217) (s28208,get4 s28208 0) p28208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h56 h86 h88 h90 h92 h100 h102 h104 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z753 79),Z4991,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1900 102),Z6214,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2849 127),(R Z7050 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z166 u36 36),Z4072,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z977 24),Z5245,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u42 Z2147 42),Z6494,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u92 Z3101 92),Z7256,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u24 Z369 24),Z4368,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5727,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2347,(R Z6636 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7697,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z606,(R (R Z4788 u22 22) u86 86),Z606,Z606⟩,⟨(R u90 Z1532 90),Z6062,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2536 113),Z6833,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z7790,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),Z5053,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6252,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2927 49),Z7129,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1070 u86 86),(R (R Z5340 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2204,(R Z6544 u104 104),Z2204,Z2204⟩,⟨(R u127 Z3154 127),(R Z7290 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4538,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1367,Z5853,Z1367,Z1367⟩,⟨(R u102 Z2383 102),(R Z6663 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3271 63),Z7722,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4851,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6098,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6867 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3559,(R Z7815 u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5090,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2022,(R Z6283 u116 116),Z2022,Z2022⟩,⟨(R u42 Z2979 42),(R (R Z7155 u104 104) u116 116),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4232,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5369 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2242,Z6570,Z2242,Z2242⟩,⟨Z3208,Z7391,Z3208,Z3208⟩⟩,⟨⟨(R u42 Z474 42),Z4718,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5962,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2454,Z6698,Z2454,Z2454⟩,⟨Z3324,Z7744,Z3324,Z3324⟩⟩,⟨⟨Z705,Z4897,Z705,Z705⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6142 u104 104),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R Z2645 u116 116),Z6961,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3620,Z7833,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3988 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z948,Z5189,Z948,Z948⟩,⟨Z2125,Z6334,Z2125,Z2125⟩,⟨(R u127 Z3049 127),Z7178,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4290 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1260 u26 26),Z5432,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u100 Z2285 100),(R Z6603 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3227,(R Z7590 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z551 79),Z4763,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,Z6012,Z1494,Z1494⟩,⟨(R u49 Z2511 49),Z6727,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,(R Z7763 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z732 15),Z4931,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1848 100),Z6172,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2743 113),(R Z7016 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z758,Z5010,Z758,Z758⟩,⟨Z1923,(R Z6222 u116 116),Z1923,Z1923⟩,⟨(R u56 Z2860 56),(R Z7061 u104 104),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u100 Z180 100),Z4098,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z986,Z5299,Z986,Z986⟩,⟨(R u42 Z2151 42),(R Z6507 u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u92 Z3113 92),(R Z7273 u104 104),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨Z390,Z4440,Z390,Z390⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5746,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2352,(R (R Z6642 u104 104) u116 116),Z2352,Z2352⟩,⟨(R u127 Z3258 127),Z7703,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z613,(R (R Z4795 u22 22) u86 86),Z613,Z613⟩,⟨(R u90 Z1539 90),Z6070,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2540 113),Z6838,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,(R Z7797 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R u79 Z790 79),Z5071,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6260,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2943 113),Z7133,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4172,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1075,(R (R Z5347 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2214,Z6552,Z2214,Z2214⟩,⟨(R u127 Z3165 127),Z7356,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4634,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z5859,Z1393,Z1393⟩,⟨Z2390,Z6672,Z2390,Z2390⟩,⟨(R u127 Z3291 127),Z7728,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,Z4858,Z671,Z671⟩,⟨(R Z1656 u88 88),Z6106,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2576 113),Z6874,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3575,(R (R Z7820 u104 104) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z5137,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2028 u104 104),Z6290,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u90 Z2995 90),Z7159,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 Z282 102),Z4248,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u56 (R u24 Z1189 24) 56),(R (R Z5393 u22 22) u86 86),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨Z2248,(R Z6576 u104 104),Z2248,Z2248⟩,⟨Z3214,(R Z7461 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u90 Z502 90),Z4736,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 Z1438 92),Z5970,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2477,(R Z6704 u116 116),Z2477,Z2477⟩,⟨Z3351,(R Z7750 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z715,Z4904,Z715,Z715⟩,⟨Z1785,Z6151,Z1785,Z1785⟩,⟨(R Z2671 u36 36),Z6988,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3639,(R Z7840 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,(R (R Z5196 u22 22) u86 86),Z960,Z960⟩,⟨(R Z2134 u106 106),Z6344,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),Z7187,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4298 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1268 90),Z5499,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2291 u106 106),Z6616,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3235 63),(R Z7613 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z565,(R (R Z4768 u22 22) u86 86),Z565,Z565⟩,⟨Z1499,(R Z6020 u116 116),Z1499,Z1499⟩,⟨(R u49 Z2517 49),(R Z6741 u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3434,(R Z7767 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z741 15),Z4936,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6190,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u56 Z2755 56),(R Z7020 u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z5032,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1958 102),Z6228,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u56 Z2873 56),Z7067,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u100 Z186 100),Z4120,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u92 Z1004 92),Z5309,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u42 Z2155 42),(R Z6524 u116 116),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3126 63),(R Z7277 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4468,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1333 90),Z5824,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u42 Z2360 42),(R Z6647 u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3263 127),(R Z7709 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4802,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,Z6080,Z1553,Z1553⟩,⟨(R u49 Z2544 49),(R Z6845 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,(R Z7801 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z794 79),(R (R Z5076 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1983,Z6270,Z1983,Z1983⟩,⟨(R u113 Z2953 113),Z7139,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4188,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,(R (R Z5352 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2224,(R Z6557 u116 116),Z2224,Z2224⟩,⟨Z3184,(R Z7363 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z449 65),Z4678,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5871,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6680 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7734 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z690,Z4881,Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6881 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3601,(R Z7825 u104 104),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z904 90),Z5167,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u56 Z2040 56),Z6308,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u90 Z3006 90),(R Z7164 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4262 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1199 24),(R (R Z5406 u22 22) u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u42 Z2255 42),(R Z6590 u116 116),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3219,(R Z7472 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z518 15),Z4747,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,Z5994,Z1447,Z1447⟩,⟨Z2493,Z6710,Z2493,Z2493⟩,⟨Z3359,Z7754,Z3359,Z3359⟩⟩,⟨⟨Z719,Z4913,Z719,Z719⟩,⟨(R Z1789 u36 36),Z6156,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),(R Z6994 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3645,Z7844,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,Z4034,Z139,Z139⟩,⟨Z966,(R (R Z5203 u22 22) u86 86),Z966,Z966⟩,⟨(R u42 Z2139 42),Z6416,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3071,(R Z7241 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4307 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,Z5638,Z1287,Z1287⟩,⟨Z2315,Z6622,Z2315,Z2315⟩,⟨(R u63 Z3243 63),(R Z7627 u116 116),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R Z588 u28 28),Z4776,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1510,Z6030,Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z6747,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,(R Z7776 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4941 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z6200,Z1871,Z1871⟩,⟨(R (R Z2801 u86 86) u120 120),Z7032,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z5045,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1968 102),Z6236,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u56 Z2880 56),(R Z7121 u104 104),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u1 Z199 1),Z4132,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1046 u22 22),(R (R Z5316 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2162 42),Z6540,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u63 Z3140 63),(R Z7284 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4496,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z5830,Z1355,Z1355⟩,⟨(R u102 Z2376 102),(R Z6652 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3267 63),(R Z7714 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4827,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6091 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6863 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3545,Z7807,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5083 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2002,Z6276,Z2002,Z2002⟩,⟨Z2961,Z7151,Z2961,Z2961⟩⟩,⟨⟨Z247,(R (R Z4192 u22 22) u86 86),Z247,Z247⟩,⟨Z1174,(R (R Z5362 u22 22) u86 86),Z1174,Z1174⟩,⟨Z2237,Z6562,Z2237,Z2237⟩,⟨Z3197,(R Z7381 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z459,Z4696,Z459,Z459⟩,⟨(R u92 Z1428 92),Z5954,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6691 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,Z7740,Z3318,Z3318⟩⟩,⟨⟨Z695,Z4892,Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6132,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6895,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R Z7829 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3976,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,Z5179,Z922,Z922⟩,⟨(R u42 Z2084 42),Z6316,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3024 63),Z7169,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4269 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z5411 u22 22) u86 86),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2275,Z6596,Z2275,Z2275⟩,⟨Z3223,(R Z7486 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4752 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1482,(R Z6002 u104 104),Z1482,Z1482⟩,⟨(R Z2504 u104 104),Z6720,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3376,Z7758,Z3376,Z3376⟩⟩,⟨⟨Z723,(R (R Z4921 u22 22) u86 86),Z723,Z723⟩,⟨(R u100 Z1799 100),Z6164,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2731 113),Z7000,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3663,Z7848,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,⟨(R u24 Z971 24),Z5210,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u42 Z2143 42),Z6434,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3094 u28 28),(R Z7250 u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u24 Z359 24),Z4320,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5701,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2342,(R Z6630 u104 104),Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R Z7690 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z593,Z4783,Z593,Z593⟩,⟨(R (R Z1526 u22 22) u26 26),Z6038,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),(R Z6776 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3463,Z7782,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4948 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1893 u38 38),(R Z6207 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z7046 u104 104),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z5001,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1901 102),Z6216,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2850 127),Z7052,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z167 u36 36),Z4076,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z980,Z5246,Z980,Z980⟩,⟨(R u42 Z2148 42),Z6496,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u92 Z3107 92),(R Z7258 u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z371,Z4422,Z371,Z371⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5738,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2348,(R Z6638 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R Z7698 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4791 u22 22) u86 86),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u90 Z1533 90),Z6064,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2537 113),Z6835,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,Z7792,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z787 79),(R (R Z5057 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6254,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2930 49),(R Z7130 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R (R Z5341 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2210,Z6547,Z2210,Z2210⟩,⟨(R u127 Z3162 127),(R Z7291 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4546,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 Z1369 92),Z5855,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2384,(R Z6664 u116 116),Z2384,Z2384⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7724 u116 116),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4853,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z6100,Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R Z6868 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3560,(R Z7816 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5121,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),(R Z6284 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u42 Z2982 42),(R Z7156 u104 104),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4236,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1181,(R (R Z5371 u22 22) u86 86),Z1181,Z1181⟩,⟨(R u42 Z2243 42),Z6572,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3211,(R Z7395 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z480 u26 26),Z4720,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5964,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2465,Z6700,Z2465,Z2465⟩,⟨Z3325,Z7747,Z3325,Z3325⟩⟩,⟨⟨Z708,Z4899,Z708,Z708⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6143 u104 104),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u56 Z2652 56),(R Z6964 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3632,Z7836,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z949,Z5192,Z949,Z949⟩,⟨(R Z2130 u106 106),Z6336,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R Z7181 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4292 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1262 90),Z5458,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u100 Z2286 100),(R Z6604 u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3228,(R Z7594 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z555 79),Z4764,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,Z6016,Z1495,Z1495⟩,⟨(R u49 Z2514 49),Z6731,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,Z7764,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z734 15),Z4932,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1853 100),Z6174,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2744 113),(R Z7017 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z5011,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1955 102),(R Z6223 u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u56 (R u24 Z2866 24) 56),Z7062,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R u100 Z183 100),Z4100,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u24 Z989 24),Z5301,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u42 Z2152 42),(R Z6508 u104 104),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u92 Z3116 92),(R Z7274 u104 104),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R Z400 u88 88),Z4448,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5748,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u42 Z2354 42),(R (R Z6643 u104 104) u116 116),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3259 127),Z7704,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z618,(R (R Z4797 u22 22) u86 86),Z618,Z618⟩,⟨Z1542,(R Z6074 u104 104),Z1542,Z1542⟩,⟨Z2541,(R Z6841 u104 104),Z2541,Z2541⟩,⟨Z3498,(R Z7798 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z791 79),Z5072,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1977,Z6262,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z7134 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4174,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,(R (R Z5348 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2217,Z6554,Z2217,Z2217⟩,⟨(R u127 Z3166 127),Z7357,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4636,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5864,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u102 Z2394 102),Z6675,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3293 127),Z7729,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z683,Z4877,Z683,Z683⟩,⟨Z1659,Z6110,Z1659,Z1659⟩,⟨(R u113 Z2577 113),Z6876,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3578,(R Z7822 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z887 u22 22),Z5144,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2029,Z6292,Z2029,Z2029⟩,⟨(R u90 Z2998 90),(R Z7160 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z284,(R (R Z4254 u22 22) u86 86),Z284,Z284⟩,⟨(R u24 Z1190 24),(R (R Z5395 u22 22) u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2249,Z6580,Z2249,Z2249⟩,⟨Z3215,(R Z7469 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R Z507 u106 106),Z4740,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u92 Z1439 92),Z5978,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2478,(R Z6706 u116 116),Z2478,Z2478⟩,⟨Z3352,(R (R Z7751 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z716,(R (R Z4905 u22 22) u86 86),Z716,Z716⟩,⟨(R Z1786 u36 36),Z6152,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2700,(R Z6989 u116 116),Z2700,Z2700⟩,⟨Z3641,(R Z7841 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z961,(R (R Z5197 u22 22) u86 86),Z961,Z961⟩,⟨Z2135,Z6346,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z7195 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4300 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1271 90),Z5505,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2300,(R Z6618 u116 116),Z2300,Z2300⟩,⟨(R u63 Z3237 63),(R Z7614 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z567,Z4769,Z567,Z567⟩,⟨Z1500,Z6022,Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6742,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,Z7768,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4937 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6194,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7021 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z5035,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1959 102),Z6230,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7071,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R u100 Z187 100),Z4124,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u92 Z1010 92),Z5312,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨(R u42 Z2156 42),Z6534,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3127 63),Z7279,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4484,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1334 90),Z5826,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u42 Z2361 42),(R Z6648 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3264,Z7710,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),Z4807,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6084,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z6847,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,(R Z7802 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z810,(R (R Z5077 u22 22) u86 86),Z810,Z810⟩,⟨Z1989,Z6272,Z1989,Z1989⟩,⟨(R u113 Z2955 113),Z7141,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4189 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,(R (R Z5355 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2229,(R Z6558 u116 116),Z2229,Z2229⟩,⟨Z3194,(R Z7378 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),Z4680,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1425 92),Z5915,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6684,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),Z7735,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z691,Z4882,Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6126,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6884,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3602,(R Z7826 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨(R u90 Z905 90),Z5168,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u56 Z2050 56),Z6310,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u90 Z3009 90),Z7165,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4263 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R Z5407 u22 22) u86 86),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u42 Z2258 42),(R Z6591 u116 116),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3220,Z7475,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z519 15),Z4749,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,Z5996,Z1452,Z1452⟩,⟨(R Z2501 u104 104),Z6712,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3372,Z7755,Z3372,Z3372⟩⟩,⟨⟨Z720,Z4916,Z720,Z720⟩,⟨(R u100 Z1796 100),(R Z6158 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2717 49),Z6997,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3649,Z7845,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,⟨Z967,(R (R Z5204 u22 22) u86 86),Z967,Z967⟩,⟨(R u42 Z2140 42),(R Z6422 u104 104),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3073,Z7244,Z3073,Z3073⟩⟩,⟨⟨Z349,(R (R Z4308 u22 22) u86 86),Z349,Z349⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5643,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2318,Z6624,Z2318,Z2318⟩,⟨(R u63 Z3247 63),Z7629,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z589 u28 28),Z4778,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1516,Z6032,Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6748,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R (R Z7779 u104 104) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4944 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,Z6202,Z1885,Z1885⟩,⟨Z2806,Z7033,Z2806,Z2806⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z5047,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1969 102),Z6242,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2912,(R Z7125 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z200 1),Z4138,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),(R (R Z5323 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,(R Z6541 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3151 127),Z7286,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4500,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1362 u28 28),Z5831,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2377,Z6655,Z2377,Z2377⟩,⟨(R u63 Z3268 63),(R (R Z7715 u104 104) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4837,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6092 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6864 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3553,Z7808,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5084 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,Z6278,Z2015,Z2015⟩,⟨Z2965,(R Z7152 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z269 u38 38),Z4202,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z5365 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2238,Z6564,Z2238,Z2238⟩,⟨Z3198,Z7387,Z3198,Z3198⟩⟩,⟨⟨Z460,Z4708,Z460,Z460⟩,⟨(R u92 Z1429 92),Z5956,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6692 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z7741 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z697,Z4893,Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6136,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6897,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R (R Z7830 u104 104) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3980,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,Z5183,Z926,Z926⟩,⟨(R u42 Z2093 42),Z6320,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u63 Z3025 63),(R Z7170 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4270 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,(R (R Z5413 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u100 Z2276 100),Z6597,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3224,(R Z7581 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z543 79),Z4756,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1491,(R Z6003 u104 104),Z1491,Z1491⟩,⟨(R Z2505 u104 104),Z6721,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3378,Z7759,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z727 15),Z4922,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1800 100),Z6166,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2732 113),(R Z7002 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3665,(R Z7849 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4058 u22 22) u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z973,Z5211,Z973,Z973⟩,⟨(R u42 Z2144 42),(R Z6440 u116 116),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3095 u28 28),Z7251,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z360,Z4340,Z360,Z360⟩,⟨(R u90 Z1321 90),Z5704,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2343,(R Z6631 u104 104),Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R Z7694 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u92 Z601 92),(R (R Z4784 u22 22) u86 86),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u90 Z1527 90),Z6040,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2532 113),Z6783,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z7783,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4950 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),(R Z6208 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),Z7047,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z5006,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1906 102),Z6218,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),Z7057,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z174 100),Z4078,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u24 Z982 24),Z5288,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u42 Z2149 42),Z6500,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3109,(R Z7265 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u24 Z372 24),Z4424,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5739,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u42 Z2349 42),(R Z6639 u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3256 127),Z7701,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u92 Z610 92),(R (R Z4793 u22 22) u86 86),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1536,Z6066,Z1536,Z1536⟩,⟨(R u113 Z2538 113),(R Z6836 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,Z7793,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z788 79),Z5060,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6256,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2932 49),Z7131,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4168,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R (R Z5344 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2211,Z6548,Z2211,Z2211⟩,⟨(R u127 Z3163 127),(R Z7346 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4628,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1375 92),Z5856,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u102 Z2388 102),Z6668,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 (R u56 Z3273 56) 63),Z7725,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4854,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1629 u28 28),Z6102,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2574 113),Z6870,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3561,(R Z7818 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,Z5126,Z864,Z864⟩,⟨(R Z2025 u104 104),Z6286,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2987 u26 26),(R Z7157 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z275,Z4238,Z275,Z275⟩,⟨(R u24 Z1187 24),(R (R Z5372 u22 22) u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u42 Z2245 42),(R Z6574 u104 104),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3212,(R Z7396 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u90 Z491 90),Z4733,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5966,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2475,(R Z6702 u116 116),Z2475,Z2475⟩,⟨Z3326,(R Z7748 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z710,Z4900,Z710,Z710⟩,⟨Z1765,(R Z6144 u104 104),Z1765,Z1765⟩,⟨(R u56 Z2658 56),(R Z6985 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3633,(R Z7837 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4000,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z950,(R (R Z5193 u22 22) u86 86),Z950,Z950⟩,⟨(R Z2131 u106 106),(R Z6338 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),Z7183,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4294 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1264 90),Z5460,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2287,Z6608,Z2287,Z2287⟩,⟨Z3229,(R Z7609 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z556 79),Z4766,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R Z6018 u116 116),Z1496,Z1496⟩,⟨(R u49 Z2515 49),Z6737,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z7765,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z735 15),Z4933,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1859 100),Z6176,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2745 113),(R Z7018 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z5030,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1956 102),(R Z6224 u116 116),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2871 56),Z7063,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z184,Z4104,Z184,Z184⟩,⟨(R u92 Z998 92),Z5303,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R u42 Z2153 42),Z6512,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R Z3118 u116 116),(R (R Z7275 u104 104) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z401 u104 104),Z4452,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1331 90),Z5752,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u42 Z2355 42),(R (R Z6644 u104 104) u116 116),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3260 127),(R Z7705 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4798 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1545 90),(R Z6075 u104 104),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2542 49),Z6842,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,(R Z7799 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R (R Z5073 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1978,Z6264,Z1978,Z1978⟩,⟨(R u113 Z2947 113),Z7135,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4176,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1130 24),(R (R Z5350 u22 22) u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2218,Z6555,Z2218,Z2218⟩,⟨Z3175,(R Z7359 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),Z4648,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5865,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R Z2397 u106 106),Z6676,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3294 127),(R Z7730 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z688,Z4878,Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6112,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u116 116),Z6879,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3579,(R Z7823 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z888 u26 26),Z5146,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u56 Z2038 56),Z6300,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3002,Z7162,Z3002,Z3002⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4255 u22 22) u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R (R Z5396 u22 22) u86 86),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2252,Z6584,Z2252,Z2252⟩,⟨Z3217,(R Z7470 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z512,Z4743,Z512,Z512⟩,⟨(R u92 Z1440 92),Z5990,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2479,(R Z6707 u116 116),Z2479,Z2479⟩,⟨Z3353,(R Z7752 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z717,Z4909,Z717,Z717⟩,⟨(R Z1787 u36 36),Z6154,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2701 49),Z6990,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3642,Z7842,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z964,(R (R Z5200 u22 22) u86 86),Z964,Z964⟩,⟨(R u42 Z2137 42),Z6410,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3063 127),(R Z7220 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4305 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,Z5597,Z1274,Z1274⟩,⟨Z2312,(R Z6619 u116 116),Z2312,Z2312⟩,⟨(R u63 Z3239 63),(R Z7616 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z576,Z4772,Z576,Z576⟩,⟨Z1503,Z6024,Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z6744,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,Z7770,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4939 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6196,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u102 Z2787 102),Z7023,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z5042,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1960 102),Z6232,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u56 (R u24 Z2878 24) 56),(R Z7075 u104 104),(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨Z188,(R (R Z4126 u22 22) u86 86),Z188,Z188⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5314 u22 22) u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u42 Z2157 42),Z6536,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u63 Z3128 63),Z7282,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4492,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1339 90),Z5827,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2364,(R Z6650 u104 104),Z2364,Z2364⟩,⟨(R u63 Z3265 63),(R Z7712 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4809,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6088,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6854,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3519,Z7803,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5080 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1998,Z6274,Z1998,Z1998⟩,⟨(R u113 Z2956 113),Z7144,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4190 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R (R Z5359 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2230,(R Z6559 u116 116),Z2230,Z2230⟩,⟨Z3195,(R Z7379 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),Z4692,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1426 92),(R Z5942 u116 116),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6688,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3316 u120 120),Z7736,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z693,Z4889,Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6128,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6891,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R (R Z7827 u104 104) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z88,Z88⟩,⟨(R Z913 u86 86),Z5170,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6312,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z3012 u106 106),(R Z7167 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z300,(R (R Z4264 u22 22) u86 86),Z300,Z300⟩,⟨(R u56 (R u24 Z1201 24) 56),(R (R Z5408 u22 22) u86 86),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨Z2261,(R Z6592 u116 116),Z2261,Z2261⟩,⟨Z3221,Z7479,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z525 15),Z4750,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1454,Z5998,Z1454,Z1454⟩,⟨(R Z2502 u104 104),Z6713,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3373,(R Z7756 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z721,Z4917,Z721,Z721⟩,⟨(R u100 Z1797 100),(R Z6159 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2719 49),(R Z6998 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3651,(R Z7846 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z146,Z4048,Z146,Z146⟩,⟨Z969,(R (R Z5206 u22 22) u86 86),Z969,Z969⟩,⟨(R u42 Z2141 42),(R Z6423 u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3085,(R Z7245 u116 116),Z3085,Z3085⟩⟩,⟨⟨Z353,(R (R Z4310 u22 22) u86 86),Z353,Z353⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5661,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2326,Z6625,Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7630 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z590 u28 28),Z4779,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6034,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2529 113),(R Z6757 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z7780 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4946 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1887,Z6204,Z1887,Z1887⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z7034 u116 116),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z768 15),Z5050,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1970 102),Z6244,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2917 49),Z7127,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4140,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,(R (R Z5325 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2191,(R Z6542 u104 104),Z2191,Z2191⟩,⟨(R u127 Z3152 127),Z7288,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4510,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1364 u28 28),Z5833,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2378,Z6656,Z2378,Z2378⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7716 u104 104),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4838,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6094,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6865 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3555,Z7811,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5086 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2016,Z6280,Z2016,Z2016⟩,⟨(R u42 Z2968 42),(R Z7153 u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4204,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z5367 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2240,Z6566,Z2240,Z2240⟩,⟨Z3200,Z7388,Z3200,Z3200⟩⟩,⟨⟨(R u42 Z463 42),Z4714,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5958,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6694,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z7742,Z3320,Z3320⟩⟩,⟨⟨Z702,Z4894,Z702,Z702⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u113 Z2635 113),(R Z6910 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,(R (R Z7831 u104 104) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3986 u22 22) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z939,Z5186,Z939,Z939⟩,⟨Z2121,(R Z6322 u104 104),Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R Z7171 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4271 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1256 u26 26),(R (R Z5414 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u100 Z2277 100),Z6600,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3225,(R Z7585 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z545 79),Z4757,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1492,(R Z6004 u104 104),Z1492,Z1492⟩,⟨(R u49 Z2509 49),(R Z6724 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,(R Z7760 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z730 15),Z4924,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,Z6168,Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R Z7009 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3668,(R Z7850 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4060 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z974,Z5241,Z974,Z974⟩,⟨(R u42 Z2145 42),Z6446,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3096 u28 28),Z7253,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u24 Z365 24),Z4348,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1322 90),Z5707,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2344,(R Z6632 u104 104),Z2344,Z2344⟩,⟨(R u127 Z3252 127),Z7695,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z602,(R (R Z4786 u22 22) u86 86),Z602,Z602⟩,⟨Z1529,Z6042,Z1529,Z1529⟩,⟨(R u113 Z2534 113),Z6816,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7786,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4951 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),Z6210,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),Z7048,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z757 79),Z5008,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1917,Z6220,Z1917,Z1917⟩,⟨(R Z2855 u120 120),Z7058,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u100 Z177 100),Z4092,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u24 Z983 24),Z5290,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u42 Z2150 42),Z6502,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u92 Z3110 92),(R Z7272 u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨Z380,Z4426,Z380,Z380⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5743,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2351,(R Z6640 u104 104),Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z7702 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4794 u22 22) u86 86),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u90 Z1538 90),Z6068,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2539 113),Z6837,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3495,(R Z7794 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z789 79),Z5069,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1975 102),Z6258,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2940 113),Z7132,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4170,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R Z5346 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2212,Z6551,Z2212,Z2212⟩,⟨(R u127 Z3164 127),(R Z7355 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4632,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1376 92),Z5858,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u102 Z2389 102),Z6669,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3274 63),(R Z7727 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4855,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u92 Z1645 92),Z6104,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2575 113),Z6873,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R Z7819 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z5136,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2027 u104 104),Z6288,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,Z7158,Z2992,Z2992⟩⟩,⟨⟨(R u102 Z277 102),Z4240,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1188 24),(R (R Z5391 u22 22) u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u42 Z2246 42),(R Z6575 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3213,(R Z7446 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4735 u22 22) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5968,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2476,(R Z6703 u116 116),Z2476,Z2476⟩,⟨Z3327,(R Z7749 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z714,Z4903,Z714,Z714⟩,⟨Z1782,Z6148,Z1782,Z1782⟩,⟨(R u56 Z2665 56),Z6986,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3635,Z7839,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z952,(R (R Z5195 u22 22) u86 86),Z952,Z952⟩,⟨(R Z2133 u106 106),(R Z6340 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),(R Z7185 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4296 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1267 90),Z5495,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u100 Z2288 100),Z6612,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3233 63),(R Z7612 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4767,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,(R Z6019 u116 116),Z1497,Z1497⟩,⟨(R u49 Z2516 49),Z6738,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3432,(R Z7766 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z737 15),Z4935,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6182,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2753,(R (R Z7019 u104 104) u116 116),Z2753,Z2753⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z5031,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1957 102),Z6226,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 (R u24 Z2872 24) 56),(R Z7065 u116 116),(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R u100 Z185 100),Z4108,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z999,Z5308,Z999,Z999⟩,⟨(R u42 Z2154 42),Z6518,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3124,(R Z7276 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4456,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1332 90),Z5823,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2358,(R Z6646 u104 104),Z2358,Z2358⟩,⟨(R u127 Z3261 127),Z7708,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4800,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1550 u86 86),(R Z6076 u104 104),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2543 49),Z6844,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3503,(R (R Z7800 u104 104) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z793 79),(R (R Z5075 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1980,(R Z6266 u104 104),Z1980,Z1980⟩,⟨(R u113 Z2952 113),Z7136,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4186,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,(R (R Z5351 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2223,Z6556,Z2223,Z2223⟩,⟨Z3177,Z7361,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),Z4676,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5868,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2401,(R Z6679 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3296 127),(R Z7731 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,Z4879,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6118,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z6880,Z2594,Z2594⟩,⟨Z3598,(R (R Z7824 u104 104) u116 116),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z5166,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2039,Z6306,Z2039,Z2039⟩,⟨(R u90 Z3004 90),Z7163,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4261 u22 22) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u56 (R u24 Z1192 24) 56),(R (R Z5404 u22 22) u86 86),(R u56 (R u24 Z1192 24) 56),(R u56 (R u24 Z1192 24) 56)⟩,⟨(R u42 Z2254 42),Z6588,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3218,(R (R Z7471 u104 104) u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z517 15),Z4745,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u92 Z1445 92),Z5992,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2492,(R Z6708 u116 116),Z2492,Z2492⟩,⟨Z3357,(R Z7753 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z718,Z4910,Z718,Z718⟩,⟨(R Z1788 u36 36),Z6155,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),Z6991,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,(R Z7843 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z965,(R (R Z5202 u22 22) u86 86),Z965,Z965⟩,⟨(R u42 Z2138 42),Z6412,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3068,Z7238,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4306 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,Z5607,Z1280,Z1280⟩,⟨Z2313,(R Z6620 u116 116),Z2313,Z2313⟩,⟨(R u63 Z3242 63),(R Z7617 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z580,Z4773,Z580,Z580⟩,⟨Z1504,Z6028,Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R Z6745 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z7775,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4940 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6198,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u102 Z2796 102),Z7026,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),Z5043,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1967 102),Z6234,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7118,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨Z194,(R (R Z4128 u22 22) u86 86),Z194,Z194⟩,⟨(R Z1045 u22 22),(R (R Z5315 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2159 42),Z6538,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u63 Z3136 63),Z7283,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z406,Z4494,Z406,Z406⟩,⟨Z1341,Z5828,Z1341,Z1341⟩,⟨(R u42 Z2367 42),(R Z6651 u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 (R u56 Z3266 56) 63),(R Z7713 u104 104),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4811,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6090 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z6861,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,Z7804,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5082 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2001,Z6275,Z2001,Z2001⟩,⟨(R u113 Z2958 113),Z7146,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R (R Z4191 u22 22) u86 86),Z244,Z244⟩,⟨Z1171,(R (R Z5361 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2236,(R Z6560 u116 116),Z2236,Z2236⟩,⟨Z3196,(R (R Z7380 u104 104) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z455,Z4694,Z455,Z455⟩,⟨(R u92 Z1427 92),(R Z5943 u116 116),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6690 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7737,Z3317,Z3317⟩⟩,⟨⟨Z694,Z4890,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6130,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6894 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R Z7828 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3926,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z917,Z5178,Z917,Z917⟩,⟨Z2083,Z6314,Z2083,Z2083⟩,⟨Z3018,Z7168,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4266 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u56 (R u24 Z1202 24) 56),(R (R Z5410 u22 22) u86 86),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u100 Z2273 100),Z6594,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3222,Z7485,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z531 15),Z4751,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1466,Z6000,Z1466,Z1466⟩,⟨Z2503,Z6714,Z2503,Z2503⟩,⟨Z3375,Z7757,Z3375,Z3375⟩⟩,⟨⟨Z722,Z4920,Z722,Z722⟩,⟨(R u100 Z1798 100),(R Z6160 u116 116),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2727 113),Z6999,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,(R Z7847 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z152,Z4052,Z152,Z152⟩,⟨Z970,(R (R Z5207 u22 22) u86 86),Z970,Z970⟩,⟨(R u42 Z2142 42),Z6428,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3092,Z7247,Z3092,Z3092⟩⟩,⟨⟨Z354,(R (R Z4312 u22 22) u86 86),Z354,Z354⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5693,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2328,Z6628,Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R Z7631 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z591 u28 28),Z4780,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6036,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),(R Z6761 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7781 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4947 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),(R Z6206 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 (R u56 Z2814 56) 63),Z7037,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),Z5052,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6250,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2921 49),Z7128,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1064,(R (R Z5326 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2203,(R Z6543 u104 104),Z2203,Z2203⟩,⟨(R u127 Z3153 127),Z7289,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4512,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1366 u28 28),Z5834,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u102 Z2382 102),Z6660,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3270 63),(R Z7717 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4848,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6096,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6866 u104 104) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3557,Z7814,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5087 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2019,(R Z6282 u116 116),Z2019,Z2019⟩,⟨(R u42 Z2977 42),(R Z7154 u104 104),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4224,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5368 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,Z6568,Z2241,Z2241⟩,⟨Z3201,(R Z7389 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u42 Z472 42),Z4716,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5960,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6696,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,Z7743,Z3321,Z3321⟩⟩,⟨⟨Z704,Z4896,Z704,Z704⟩,⟨(R (R Z1735 u36 36) u38 38),Z6140,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z6916,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,(R Z7832 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3987 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z940,Z5188,Z940,Z940⟩,⟨Z2122,(R Z6323 u104 104),Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z7172,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4272 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R (R Z5417 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2278,(R Z6602 u104 104),Z2278,Z2278⟩,⟨Z3226,Z7589,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z550 79),Z4760,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,Z6008,Z1493,Z1493⟩,⟨(R u49 Z2510 49),Z6726,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,Z7762,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),Z4925,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1846 100),Z6170,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2739 113),Z7010,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,(R Z7852 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4064,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z976 24),Z5243,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u42 Z2146 42),Z6448,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3097 u28 28),(R Z7254 u116 116),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z366,Z4356,Z366,Z366⟩,⟨(R u90 Z1323 90),Z5726,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2345,(R Z6635 u104 104),Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z7696,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4787 u22 22) u86 86),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1530,Z6058,Z1530,Z1530⟩,⟨(R u113 Z2535 113),(R Z6832 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,Z7787,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z752 79),Z4955,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1899 102),Z6212,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),Z7049,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28208 ok28208)
