import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s31395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 882786895388770324) (lf 57349)) (node (lf 88255274378863047984037892) (lf 702640711002193936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1843407) (lf 1135009369000771642) (lf 1843407) (lf 1843407)) (node (lf 68727060930667) (lf 972882534281707562) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033271307) (lf 3441021) (lf 882803388063301668) (lf 5033271307)) (node (lf 59927477723149) (lf 8855446040869469945872) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510599237781) (lf 1135024762164019286) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443547861) (lf 1098986069003329604) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161191059) (lf 117653515862051) (lf 9003056034351061729318) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 94562295316520) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725987057755) (lf 882782499154460684) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 122610311331932) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569869) (lf 123158389325878) (lf 8560235113882099269700) (lf 51131384569869)) (node (lf 1026937276495052932) (lf 8855220876281263800364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 122606955348004) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 7969876220142187741192) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204359) (lf 3440987) (lf 7231970434992514236436) (lf 1204359)) (node (lf 126455045701766) (lf 1080943082922639376) (lf 126455045701766) (lf 126455045701766)) (node (lf 102157552558725185994768402) (lf 1135023662652096576) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7449731119) (lf 972882534818578482) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997285959254020) (lf 783715955024183312) (lf 972885277557686308) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 1134992876326158364) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 666607518017028104) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543863466164312) (lf 122608834936902) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10537312403) (lf 783720904101576748) (lf 9002920932959310135346) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 95665565057064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 1044957718492545036) (lf 14832853205) (lf 14832853205)) (node (lf 9445859000902036996286) (lf 6936606350433440595976) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 117660831105088) (lf 8117540278809540624454) (lf 8117288054694580748428)) (node (lf 5973270597) (lf 8855364991469339918380) (lf 5973270597) (lf 5973270597)) (node (lf 7315693605) (lf 118760074313764) (lf 7315693605) (lf 7315693605)) (node (lf 3211569) (lf 972852293551194120) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 8560181044298291658772) (lf 4630618117)) (node (lf 90068884532267570048622626) (lf 8264925050528321617936) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51133264076883) (lf 8855392031758801862734) (lf 51133264076883) (lf 51133264076883)) (node (lf 17248952553) (lf 1004421476776607804) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301739535) (lf 107212048367632) (lf 115455969345572) (lf 5301739535)) (node (lf 3020234769) (lf 837755300651417628) (lf 3020234769) (lf 3020234769)) (node (lf 6510288983) (lf 909801897895477256) (lf 6510288983) (lf 6510288983)) (node (lf 9298289549712696230074) (lf 122609103372362) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237129) (lf 1080971124496269356) (lf 9002893916859104002108) (lf 1237129)) (node (lf 12685107357) (lf 119852807749672) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 1004400583371014164) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 9002677715489687502856) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 1135020368882270286) (lf 8117540285406610391122) (lf 1564833)) (node (lf 58829979607051) (lf 9298239971626505338924) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577798375) (lf 860285396503117862) (lf 16577798375) (lf 16577798375)) (node (lf 3277117) (lf 846753699786424332) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10134560903) (lf 3277173) (lf 1098959680724369428) (lf 10134560903)) (node (lf 3020251149) (lf 1134986279256588304) (lf 3020251149) (lf 3020251149)) (node (lf 64327672045637) (lf 8265123246295321624660) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 945863680263340100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 1080971123422527516) (lf 846767996659007526) (lf 88520417976457)) (node (lf 16308986035) (lf 8043744272225569259548) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 1098953083654496264) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224522429) (lf 990910671653404760) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107389979) (lf 1008913530592428078) (lf 990895279363031100) (lf 6107389979)) (node (lf 1564847) (lf 1080981565829988392) (lf 1564847) (lf 1564847)) (node (lf 15101272225) (lf 972882532805312532) (lf 15101272225) (lf 15101272225)) (node (lf 3326221) (lf 765686710691774472) (lf 3326221) (lf 3326221))) (node (node (lf 6509830161) (lf 1008926176385433690) (lf 6509830161) (lf 6509830161)) (node (lf 1810629) (lf 8265105211006091182126) (lf 1810629) (lf 1810629)) (node (lf 108807751488355205487820840) (lf 1004423674323501094) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260743) (lf 7305793435686459179020) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548869) (lf 3227987) (lf 990873288056274964) (lf 548869)) (node (lf 30239724216359) (lf 8855139796094808195088) (lf 30239724216359) (lf 30239724216359)) (node (lf 16174932113) (lf 9298167921729048674362) (lf 16174932113) (lf 16174932113)) (node (lf 110016824881924623630630956) (lf 1044940128319766570) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403029131) (lf 3359103) (lf 1098976173398310948) (lf 10403029131)) (node (lf 11611226252) (lf 9298239956233342550032) (lf 11611226252) (lf 11611226252)) (node (lf 134705007206597) (lf 9298239996915272777818) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147495) (lf 1004413780866187334) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 119859854393384) (lf 891806191956049962) (lf 14161240211)) (node (lf 33539064487963) (lf 981879282806915112) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605853) (lf 909832137485139980) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 1099000919389798492) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 927843788759089210) (lf 972885278900027460) (lf 85837127663781805736280076)) (node (lf 5302181895) (lf 7822257251347178405932) (lf 5302181895) (lf 5302181895)) (node (lf 1925283) (lf 107764957872164) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 9002893888271801679880) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3277149) (lf 8117414150532183326740) (lf 1335435)) (node (lf 2751782921) (lf 774698304369164304) (lf 2751782921) (lf 2751782921)) (node (lf 120410953392339) (lf 1135024762163740736) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194287) (lf 1004423675128807474) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246859) (lf 878304191582781456) (lf 1098986069003108388) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 8043555121041219354652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 122604673597448) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 1004418179181199434) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220741) (lf 878304193461829676) (lf 8560262125584258891826) (lf 1220741)) (node (lf 35738222026797) (lf 123151745204264) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832853149) (lf 1098983321835044876) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 8559919828922833928200) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615890572) (lf 131954482479168) (lf 8560280150977884684358) (lf 8117414157133615890572)) (node (lf 5973270537) (lf 954857687056285740) (lf 5973270537) (lf 5973270537)) (node (lf 16443580645) (lf 120952655151140) (lf 16443580645) (lf 16443580645)) (node (lf 3227955) (lf 9003001974662858768392) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9002920916466635718676) (lf 9463472261)) (node (lf 96218878664843) (lf 79169132609552) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995625029) (lf 8855401038958056620110) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 105015977803836) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 783715955829489692) (lf 118754504278052) (lf 11745239183)) (node (lf 7583670289) (lf 981870486714056732) (lf 7583670289) (lf 7583670289)) (node (lf 66526963769429) (lf 972852292678778888) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926889558109) (lf 972892981051457618) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1220745) (lf 107214061092910) (lf 891816087560699964) (lf 1220745)) (node (lf 139100906021021) (lf 138546787123240) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827035) (lf 882810540257738772) (lf 1827035) (lf 1827035)) (node (lf 3252619) (lf 882780298319003656) (lf 3252619) (lf 3252619))) (node (node (lf 1564827) (lf 1080980471888609364) (lf 9003002015344788996178) (lf 1564827)) (node (lf 12175328519691862294538) (lf 7822257252446690033710) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911015) (lf 882796792805621798) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 990868890009763852) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 909818389160312868) (lf 13355835527)) (node (lf 59926403964965) (lf 8265069165716397735952) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510599237843) (lf 1008922872817385556) (lf 121510599237843) (lf 121510599237843)) (node (lf 68727597867109) (lf 1004421477313478724) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 720655664502898824) (lf 95660598951971) (lf 882796793678037030) (lf 720655664502898824)) (node (lf 2007219) (lf 8855419025868775440412) (lf 2007219) (lf 2007219)) (node (lf 121510733439131) (lf 1004384090159480844) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 118760074477656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698127515) (lf 1135002774548742190) (lf 7453376426261984362564) (lf 14698127515)) (node (lf 581699) (lf 119854821228584) (lf 581699) (lf 581699)) (node (lf 942181) (lf 990873288258060308) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 9002812823478508863496) (lf 3277077) (lf 3277077))) (node (node (lf 15100813469) (lf 1135026965952036954) (lf 15100813469) (lf 15100813469)) (node (lf 120959836651660) (lf 9298167915131978907694) (lf 120959836651660) (lf 120959836651660)) (node (lf 15638249700) (lf 91266713640998) (lf 15638249700) (lf 15638249700)) (node (lf 3424585) (lf 882782500026875916) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 6936723450620822208532) (lf 286731)) (node (lf 56628540203047) (lf 79168461406224) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079569) (lf 963883575726948416) (lf 16175079569) (lf 16175079569)) (node (lf 13429788193594314358828) (lf 1098983323848310826) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476885643) (lf 3539327) (lf 945859281344233508) (lf 11476885643)) (node (lf 3154468903) (lf 85765531172892) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 1135030259722158176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986798647) (lf 1004421477447696454) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243008891726479364) (lf 131952334995496) (lf 9003001993354556440618) (lf 1243008891726479364)) (node (lf 94905178124557991190806554) (lf 1135001672419213352) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718556701) (lf 1004418175020449804) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 1099005860212703295) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230797) (lf 981891933633462330) (lf 9003002007648207601732) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 954857684640202796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 108858027065380) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 891787500258377736) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7748515297854340235284) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 8043555114444149587984) (lf 7046766629) (lf 7046766629)) (node (lf 133605361377491) (lf 123153356161088) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 1099000916571226162) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279629) (lf 927848735286345744) (lf 108858899480612) (lf 10537279629)) (node (lf 7583686701) (lf 6862972507520915324956) (lf 7583686701) (lf 7583686701)) (node (lf 8191327264458147414166) (lf 846751503112175624) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599019) (lf 990902981514461258) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 954857689941966892) (lf 9003056040948131495986) (lf 5838659603)) (node (lf 68723570860061) (lf 954865381221548072) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980386013) (lf 81370236092436) (lf 16980386013) (lf 16980386013)) (node (lf 8658034753) (lf 6936642379230459625480) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 954876381639639118) (lf 9003056051943247773766) (lf 221207)) (node (lf 7046995977) (lf 963864886311043116) (lf 7046995977) (lf 7046995977)) (node (lf 1892455) (lf 127558314950692) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 6936642381429482881036) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 9002956945263654748180) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 9297996761853464100880) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 9298140911126400680014) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 1099000917242314812) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 878304192388087836) (lf 127550597431332) (lf 13892706439)) (node (lf 7583834129) (lf 1134992876326354972) (lf 7583834129) (lf 7583834129)) (node (lf 14564384981) (lf 1004423672310235144) (lf 14564384981) (lf 14564384981)) (node (lf 68726792364093) (lf 1044950569250971730) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14563942537) (lf 95668450885678) (lf 8117513251714218213436) (lf 14563942537)) (node (lf 139100905906333) (lf 1080977167783411752) (lf 139100905906333) (lf 139100905906333)) (node (lf 12987084341976450695256) (lf 891794096455729172) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3318163) (lf 1044909887320260616) (lf 3318163) (lf 3318163))) (node (node (lf 1826967) (lf 981902379597906006) (lf 9003002018643323879512) (lf 1826967)) (node (lf 14698504331) (lf 954858784151830574) (lf 14698504331) (lf 14698504331)) (node (lf 9076870068535266164902) (lf 1004413778718703654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 8560036924712169029644) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3473785) (lf 91266713174052) (lf 1122313)) (node (lf 3020201997) (lf 8855391997673941401616) (lf 3020201997) (lf 3020201997)) (node (lf 121510330785989) (lf 8265123247394833252438) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724918087124272316500) (lf 1004423676336767044) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570207763) (lf 13086670888) (lf 8560199068592405823526) (lf 5570207763)) (node (lf 1548437) (lf 1008892086491807772) (lf 1548437) (lf 1548437)) (node (lf 138003407855771) (lf 860278797688422412) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056891) (lf 1098997069152944216) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 13086752822) (lf 891820485607211076) (lf 14698111115)) (node (lf 1630403) (lf 1135030259721961512) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 105013293449236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 7748479262460251439112) (lf 3391773) (lf 3391773))) (node (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 61028197556239) (lf 131948912050230) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742795) (lf 1099000915765919782) (lf 7315742795) (lf 7315742795)) (node (lf 3195211) (lf 8560262104693537964044) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8560036929110215540756) (lf 1138821)) (node (lf 127005338427527) (lf 954842291477217296) (lf 127005338427527) (lf 127005338427527)) (node (lf 63228026200147) (lf 963886874261880896) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584210991) (lf 1004410480989077554) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944059559941) (lf 878287698908119056) (lf 103361341259812) (lf 15944059559941)) (node (lf 91277957943849737030778894) (lf 981870486713860124) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9003002017000365523092) (lf 122610042732607) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259798) (lf 1044943972181205062) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10182981046450943836164) (lf 10939727912) (lf 7969876243231931924530) (lf 10182981046450943836164)) (node (lf 102816351084699) (lf 954858784151683112) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890978005) (lf 990868890211549196) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023615) (lf 134148204101727) (lf 2023615) (lf 2023615))) (node (node (lf 103914386137229) (lf 1135014320964337722) (lf 7969903275824812474438) (lf 103914386137229)) (node (lf 963883583311200390) (lf 1080958476085624876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258181) (lf 122609103093796) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 8560235080896750436360) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 882786898073387028) (lf 2483101701)) (node (lf 32438747504683) (lf 9297933711458680799248) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929188018558074372242) (lf 138546787582016) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 891816086688284732) (lf 7584211049) (lf 7584211049))) (node (node (lf 11611119757) (lf 981891930814890000) (lf 111057922768932) (lf 11611119757)) (node (lf 4362461201) (lf 837755296893321244) (lf 4362461201) (lf 4362461201)) (node (lf 1777753) (lf 891817738707189768) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 1044946171204460618) (lf 16846315707) (lf 16846315707))) (node (node (lf 1761431) (lf 981891932693938220) (lf 7969876248729490063420) (lf 1761431)) (node (lf 68723570745373) (lf 1135009369000722472) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353181) (lf 1004393986301149204) (lf 16980353181) (lf 16980353181)) (node (lf 17249050865) (lf 7969660047360073564168) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 981897981551394894) (lf 8560280153176907939914) (lf 86441664369572614215221262)) (node (lf 1477237858288304136) (lf 8855446056262632734764) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 7047274535) (lf 134153237332004) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 9002677717688710758412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 9002983966861419020308) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 981863889644290064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076821) (lf 8043744303011894837332) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880243) (lf 909834889686761540) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 954870333855924252) (lf 8560090982201348735014) (lf 10035172900632860393480)) (node (lf 11289668611578869858322) (lf 8043735265026314502172) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1794139) (lf 105012488142856) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 1098993770618060882) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 954858784151855150) (lf 8560262131081817030716) (lf 1269787)) (node (lf 516155) (lf 116556286296104) (lf 516155) (lf 516155)) (node (lf 12987084341976450662432) (lf 1004413777510744084) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765))) (node (node (lf 2214830097) (lf 1080981571400237142) (lf 1044956067077619804) (lf 2214830097)) (node (lf 1663117) (lf 1135002771931004974) (lf 1663117) (lf 1663117)) (node (lf 8121098345) (lf 972868785353195558) (lf 8121098345) (lf 8121098345)) (node (lf 3342661) (lf 9002812825677532119052) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9731907717) (lf 3219847) (lf 972870983906312228) (lf 9731907717)) (node (lf 7315234829) (lf 8855401004873196158992) (lf 7315234829) (lf 7315234829)) (node (lf 117112149942421) (lf 1008923972329013334) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 107764958199876) (lf 16443662549) (lf 16443662549))) (node (node (lf 5570453523) (lf 13086752808) (lf 8560262118987189125158) (lf 5570453523)) (node (lf 134153036513428) (lf 1134992876326813724) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956933029609626) (lf 860285394758287372) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 1044956066809110620) (lf 1007735) (lf 1007735))) (node (node (lf 33537319477269) (lf 116561319460918) (lf 909834884116725828) (lf 33537319477269)) (node (lf 6778691653) (lf 6862972516317008347180) (lf 6778691653) (lf 6778691653)) (node (lf 1876163) (lf 1099000914557960212) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 846751503984590856) (lf 3408159) (lf 3408159))) (node (node (lf 1400995) (lf 702640709391581200) (lf 1400995) (lf 1400995)) (node (lf 13893198023) (lf 954865381221597242) (lf 13893198023) (lf 13893198023)) (node (lf 16040943787) (lf 882798991828877354) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 9003001976861882023948) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 891794094777729044) (lf 90117)) (node (lf 10773348921001831055364) (lf 7822122127965194256400) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1974479) (lf 8265096210403906191418) (lf 1974479) (lf 1974479)) (node (lf 68727060930661) (lf 1004421475568648234) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885902347) (lf 3473789) (lf 891810587452260388) (lf 2885902347)) (node (lf 103915460059277) (lf 1008885489422041104) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704738771141) (lf 8855446081551400173658) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041812513980628) (lf 1099000917779185732) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013723795) (lf 117658683621416) (lf 9002812842170206535722) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 927836086473162792) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332555816989) (lf 1004410478438940684) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 1098999263142838335) (lf 2105595) (lf 2105595))) (node (node (lf 85835946946058649289785356) (lf 131954482479158) (lf 9002956971651933814852) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 94562295398444) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 105015306240036) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 8117450172732132589576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3490139) (lf 7305757411287486660628) (lf 1335431)) (node (lf 2751782949) (lf 79172890591248) (lf 2751782949) (lf 2751782949)) (node (lf 102158438002440724053245970) (lf 1008923970718318656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194347) (lf 1004421476105519154) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997286160605188) (lf 878297594512916496) (lf 990899676335603748) (lf 9887652997286160605188)) (node (lf 1071961176664260774) (lf 6862963500321660567580) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 1004384089891045384) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259417176) (lf 1098987168514957382) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10537312389) (lf 783720897659125804) (lf 8560235103986494619698) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 1135002771930857512) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766869) (lf 105012756578316) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105473) (lf 7231754255613330292744) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939732) (lf 119859854393408) (lf 8560262136579375169606) (lf 8117414157133615939732)) (node (lf 7047012421) (lf 8043735273822407524396) (lf 7047012421) (lf 7047012421)) (node (lf 7852564549) (lf 118753631862820) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 9002983960264349253640) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 891794097328144404) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 8855220860888101011472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972369477) (lf 9298113889528636407886) (lf 48933972369477) (lf 48933972369477)) (node (lf 140753663541480) (lf 990896933999181884) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301985295) (lf 1135014318145765392) (lf 1098993765584617508) (lf 5301985295)) (node (lf 7583670313) (lf 9297996768450533867548) (lf 7583670313) (lf 7583670313)) (node (lf 66526963769431) (lf 1004413776705437704) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 1098989372571549770) (lf 2072701) (lf 2072701))) (node (node (lf 14563860617) (lf 94568939716652) (lf 7969885255928744820796) (lf 14563860617)) (node (lf 16980091067) (lf 123151745286184) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 860290892853379092) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 747672307484622856) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 963886881576763476) (lf 8560262143176444936274) (lf 1826977)) (node (lf 12175328519692063694914) (lf 1135001672419835948) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257863) (lf 1004400584578973734) (lf 15638257863) (lf 15638257863)) (node (lf 3350935) (lf 882782497342259212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3309941) (lf 846767993437601828) (lf 11208302727)) (node (lf 7315234859) (lf 7822347307946563190800) (lf 7315234859) (lf 7315234859)) (node (lf 51132995510293) (lf 981901275053113428) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 1004418178778546244) (lf 2007157) (lf 2007157))) (node (node (lf 9731940489) (lf 107212853674012) (lf 7748515307749944885286) (lf 9731940489)) (node (lf 1089973376418857106) (lf 8265105201110486532124) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 1099000913752653832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139104664395965) (lf 1004423677678944344) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361555) (lf 1080959579020197934) (lf 9003002003250161090620) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 117655797940264) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9445746397716005191840) (lf 972858889748545556) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457297) (lf 7231925392399170682888) (lf 3457297) (lf 3457297))) (node (node (lf 6510092321) (lf 1080983770423492698) (lf 6510092321) (lf 6510092321)) (node (lf 1613965) (lf 963865985822670894) (lf 1613965) (lf 1613965)) (node (lf 131957033582820) (lf 1044940128051331110) (lf 131957033582820) (lf 131957033582820)) (node (lf 3293511) (lf 7748515293456293724172) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 90119) (lf 3277139) (lf 1044916484390027284) (lf 90119)) (node (lf 30239321546759) (lf 9297861653864642740240) (lf 30239321546759) (lf 30239321546759)) (node (lf 1974497) (lf 9298239979323086733370) (lf 1974497) (lf 1974497)) (node (lf 13429734148749317144620) (lf 1044957720505810986) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476770955) (lf 3383707) (lf 882808885621522468) (lf 11476770955)) (node (lf 103365704237196) (lf 1134986279257047056) (lf 103365704237196) (lf 103365704237196)) (node (lf 121510330671253) (lf 1135026961187274842) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 945864779774967878) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 123151745310760) (lf 8117540263416377835562) (lf 14161436819)) (node (lf 32439015923739) (lf 1008900880973791272) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057749) (lf 909804096918732812) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 127556167499880) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 927848738104918074) (lf 9002983993249698086980) (lf 85837127663781805736230924)) (node (lf 6912925767) (lf 8855274919476792344620) (lf 6912925767) (lf 6912925767)) (node (lf 1990851) (lf 107758515421220) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 7969885227341442498568) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3293533) (lf 8560136008302017871892) (lf 1597579)) (node (lf 7046766631) (lf 774698305040252944) (lf 7046766631) (lf 7046766631)) (node (lf 133605092925651) (lf 1080983764853276736) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943823) (lf 1044957721042681906) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 89619861864464) (lf 972886377069330468) (lf 86321394720901)) (node (lf 3154485289) (lf 8264916049926136627228) (lf 3154485289) (lf 3154485289)) (node (lf 135804250415315) (lf 860278797419986952) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 972888583004946506) (lf 8389615675) (lf 8389615675))) (node (node (lf 1745045) (lf 94568939257900) (lf 9002983983354093436978) (lf 1745045)) (node (lf 35738222026781) (lf 131948911968296) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305045) (lf 1098955282677751820) (lf 15101305045) (lf 15101305045)) (node (lf 8658067521) (lf 630578721870413832) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 8053588003) (lf 990900776921169990) (lf 270359)) (node (lf 7047012361) (lf 9298113870836938735660) (lf 7047012361) (lf 7047012361)) (node (lf 15638241477) (lf 122610311200804) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 1044909887589253128) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 7969939277134040809492) (lf 10000343173)) (node (lf 129204361732267) (lf 79172890705936) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045651) (lf 9298122896727891165262) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 103361341546556) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892722831) (lf 878297595318222876) (lf 1098997064119549988) (lf 13892722831)) (node (lf 4362412049) (lf 1008892084880932892) (lf 4362412049) (lf 4362412049)) (node (lf 8120901717) (lf 1004421473286946824) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366109) (lf 1004421478253002834) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14563844233) (lf 837765199141748782) (lf 7969903270327254335548) (lf 14563844233)) (node (lf 12684992669) (lf 963883575726948392) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 882786897200971796) (lf 1827031) (lf 1827031)) (node (lf 3260675) (lf 891787497707962376) (lf 3260675) (lf 3260675))) (node (node (lf 1826971) (lf 116556286296099) (lf 9003056058540317540434) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 837765196256067630) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 1004410480183771174) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 1044912086343516172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 972868784883023908) (lf 11208417415)) (node (lf 59927477723179) (lf 927820696129224720) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311307530437) (lf 9298167936022699835476) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867093) (lf 990899676335603775) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 95668450738216) (lf 9002893904764476096550) (lf 1204243)) (node (lf 12685041813) (lf 981870488727535644) (lf 12685041813) (lf 12685041813)) (node (lf 138003542139035) (lf 105012755988492) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606779068) (lf 118754504335448) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550627475) (lf 1135014320159031342) (lf 7969885260326791331908) (lf 12550627475)) (node (lf 614467) (lf 1135026961187029032) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1004423673115541524) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 7231970428395444469768) (lf 3293461) (lf 3293461))) (node (node (lf 1319057) (lf 1080987068958376032) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 1080959576134516782) (lf 1695823) (lf 1695823)) (node (lf 16108036326) (lf 122606687453222) (lf 16108036326) (lf 16108036326)) (node (lf 3457353) (lf 7969885229540465754124) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286739) (lf 3408215) (lf 7231871355800711905300) (lf 286739)) (node (lf 56628540137479) (lf 837748699420753936) (lf 56628540137479) (lf 56628540137479)) (node (lf 131956429406352) (lf 1008919572671742016) (lf 131956429406352) (lf 131956429406352)) (node (lf 1957999) (lf 1099000916034355242) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 13086752803) (lf 972880879511109668) (lf 13624369291)) (node (lf 7449468971) (lf 837755296490520604) (lf 7449468971) (lf 7449468971)) (node (lf 8117540287063797563540) (lf 1135039055815180400) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986667575) (lf 990900776048754758) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 131948912074792) (lf 1044928579286925354) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 95661135872040) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492374438441861204) (lf 972882532268441612) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056383) (lf 1099005860212703327) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730843) (lf 1008913531397734458) (lf 1044942872938086468) (lf 121508719730843)) (node (lf 127008023109831) (lf 963864884029161516) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 122608834625572) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 9002902895471056437256) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3408225) (lf 7969876226739257507860) (lf 1089541)) (node (lf 57727112224777) (lf 8264916043329066860560) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 1135030259721961536) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040714415) (lf 882810542942093372) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611021453) (lf 954870333050617872) (lf 1098987168514752548) (lf 11611021453)) (node (lf 4362461225) (lf 783712101364776988) (lf 4362461225) (lf 4362461225)) (node (lf 9076798002144061571222) (lf 882810539452432392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599003) (lf 990902975072010314) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 954870334929666092) (lf 1098976173398786098) (lf 5838921751)) (node (lf 35738221912093) (lf 1008908577555300392) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101304989) (lf 122605478903828) (lf 15101304989) (lf 15101304989)) (node (lf 8657969249) (lf 7231790284410349322248) (lf 8657969249) (lf 8657969249))) (node (node (lf 221199) (lf 954876383787122766) (lf 1098987168515063878) (lf 221199)) (node (lf 7047159817) (lf 8265123224305089069100) (lf 7047159817) (lf 7047159817)) (node (lf 7449944167) (lf 12818677796) (lf 7449944167) (lf 7449944167)) (node (lf 3473719) (lf 7231790286609372577804) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 8117540251321749930004) (lf 13221666949)) (node (lf 8633913991695816810658) (lf 927820693310537744) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158293) (lf 1008919574282502222) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846332147) (lf 891820491177246788) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 107212853215260) (lf 1099005860212703268) (lf 13892968591)) (node (lf 11216124825265393434640) (lf 8043708243428550230044) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 15101272279) (lf 1044940126038065160) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672658419804) (lf 1044957723190165586) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1777825) (lf 95662008434734) (lf 8560235109484052758588) (lf 1777825)) (node (lf 1135011022429847708) (lf 963886874261880872) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 12986944728738600517664) (lf 1004411578487455764) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326211) (lf 74774038741000) (lf 3326211) (lf 3326211))) (node (node (lf 1564815) (lf 1008923975214694486) (lf 1044953868054364248) (lf 1564815)) (node (lf 8634058124478159274122) (lf 1008901980485582894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 945860936248999974) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 747674511205515276) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2751602697) (lf 3506553) (lf 1098969576328445988) (lf 2751602697)) (node (lf 7315234853) (lf 954842293893496848) (lf 7315234853) (lf 7315234853)) (node (lf 134705007206611) (lf 981902374564741206) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936101522781798484) (lf 1044942878508122180) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570224147) (lf 4295295011) (lf 8560235097389424853030) (lf 5570224147)) (node (lf 2007229) (lf 9298167905236374257692) (lf 2007229) (lf 2007229)) (node (lf 9224371956933029675210) (lf 1004393985764278284) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 1098997064119607384) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 113260637044790) (lf 9002902928456405270596) (lf 14698373275)) (node (lf 1663171) (lf 131949449314344) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 81371108990996) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 7969840191345168711688) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 131954482544752) (lf 352291) (lf 352291)) (node (lf 12322848423038629232654) (lf 138546787123254) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7315742763) (lf 860285396771553322) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 972854492574449676) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 9002758786880050085908) (lf 1204357)) (node (lf 95668720124038) (lf 963849490866176016) (lf 95668720124038) (lf 95668720124038)) (node (lf 63228026216531) (lf 1008922871206674496) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449960527) (lf 891810589130145842) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740957921293) (lf 89619861667856) (lf 891820483057057828) (lf 24740957921293)) (node (lf 96218744414351) (lf 1008892084880736284) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834291348) (lf 860264503768612872) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 66528306077785) (lf 1044957722384859206) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1243039678521843716) (lf 8053612584) (lf 9002893911361545863218) (lf 1243039678521843716)) (node (lf 138001260109995) (lf 963865983540641832) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305051) (lf 1004423672578670604) (lf 15101305051) (lf 15101305051)) (node (lf 1958111) (lf 134155384815724) (lf 1958111) (lf 1958111))) (node (node (lf 121506572181645) (lf 113262784528448) (lf 7969939304621831503942) (lf 121506572181645)) (node (lf 1035941177349128326) (lf 94566053576748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258149) (lf 115461539381284) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 9002956938666584981512) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 9002893894868871446548) (lf 4630585349)) (node (lf 32438613270539) (lf 783705503623921680) (lf 32438613270539) (lf 32438613270539)) (node (lf 8929206032956583854226) (lf 7896161339924160348238) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584194665) (lf 909832140706365500) (lf 7584194665) (lf 7584194665))) (node (node (lf 6346382602072256233604) (lf 1008913528579162128) (lf 972892974139195428) (lf 6346382602072256233604)) (node (lf 7583834159) (lf 7822257242551085383708) (lf 7583834159) (lf 7583834159)) (node (lf 53332287348821) (lf 891787499385962504) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846250203) (lf 1044957722653294666) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 1008900885470511148) (lf 8117450201319434911804) (lf 14429642899)) (node (lf 11658900736126696767532) (lf 113254932676648) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 9298167940976811344028) (lf 860280997248581652) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050849) (lf 8117233999950018412552) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 9003002010946742485066) (lf 1319067)) (node (lf 1663051) (lf 1008900882584829996) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 134148203995172) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 747674506507878412) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 8560280123490093989908) (lf 4764803079)) (node (lf 1417261) (lf 1008885487811166224) (lf 1417261) (lf 1417261)) (node (lf 64327403610181) (lf 8265105231896812109908) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 909834883244310596) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 963877533110681628) (lf 9002812839971183280166) (lf 79724190736521)) (node (lf 11289920815357227327522) (lf 8265096193911231774748) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398278219) (lf 74774039224328) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 1098993765584724050) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1946378251) (lf 954870335063883822) (lf 972880880853516348) (lf 1946378251)) (node (lf 516151) (lf 1135023662652096552) (lf 516151) (lf 516151)) (node (lf 15101305049) (lf 945860935041040404) (lf 15101305049) (lf 15101305049)) (node (lf 3244301) (lf 8117315064743311228936) (lf 3244301) (lf 3244301))) (node (node (lf 4362346525) (lf 117658683899990) (lf 9003056064037875679324) (lf 4362346525)) (node (lf 14832722117) (lf 8265096203806836424750) (lf 14832722117) (lf 14832722117)) (node (lf 66528037642281) (lf 1004421475300212774) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 7969840193544191967244) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79174032212100) (lf 3375485) (lf 990885382684229668) (lf 79174032212100)) (node (lf 33538124849165) (lf 963849493148254224) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470319253) (lf 9298167937122211463254) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664461525) (lf 107759388057668) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659219) (lf 113262784528424) (lf 9002983976757023670310) (lf 10134659219)) (node (lf 30239992635415) (lf 783720896249823272) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 860290892316508172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 1044957723861254236) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 117660831105078) (lf 9002920942854914785348) (lf 33537050976269)) (node (lf 11953940565910645915652) (lf 783720897457799212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876131) (lf 105014500835364) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 9002857859474782650376) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 6346382602065745772560) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 1008908577555349562) (lf 16040714439) (lf 16040714439)) (node (lf 16846250155) (lf 1004410480452206634) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 1044912086612508684) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 945837291111481364) (lf 155653)) (node (lf 10773348923200854310916) (lf 8043483056850111528976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1695889) (lf 9298113878533520130106) (lf 1695889) (lf 1695889)) (node (lf 68727060930605) (lf 990896932791222314) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 3506557) (lf 972875381952888868) (lf 5033517067)) (node (lf 103365704237196) (lf 9298167898639304491024) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311307415701) (lf 1008926171352268890) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 909835989198389318) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 117653516083240) (lf 846770195682263082) (lf 14161207443)) (node (lf 1531963) (lf 954857684640038952) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 891789698409218060) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 1098999268176199772) (lf 2105591) (lf 2105591))) (node (node (lf 85837127537679366701088780) (lf 138551552344118) (lf 8117540277710028996676) (lf 85837127537679366701088780)) (node (lf 5839118407) (lf 1080958476085542956) (lf 5839118407) (lf 5839118407)) (node (lf 1990891) (lf 122607492284452) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 8560172030501967134728) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3178845) (lf 7453331363877431509012) (lf 1597575)) (node (lf 22542605918217) (lf 1134986279256391696) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020455122562727954) (lf 1080981565829988416) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194343) (lf 990896933328093234) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720907) (lf 89619861782544) (lf 1044942872669356068) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 774704902110019612) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151126) (lf 105012487553032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710125199448) (lf 1099000917913403462) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1286293) (lf 94568939175980) (lf 9002956961756329164850) (lf 1286293)) (node (lf 9224227823600260169882) (lf 4295409704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 76973062479884) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067577) (lf 7305541231908302716936) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939724) (lf 123158389325888) (lf 972886378411655238) (lf 8117414157133615939724)) (node (lf 4765294601) (lf 8265096202707324796972) (lf 4765294601) (lf 4765294601)) (node (lf 7852564517) (lf 122610042732580) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 8560280116893024223240) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 9002902902068126203924) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 783705508053106704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327403610195) (lf 8043744299713359953998) (lf 64327403610195) (lf 64327403610195)) (node (lf 1990771) (lf 990895278490615868) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 107212853018652) (lf 990910671452045348) (lf 9731956875)) (node (lf 4362444817) (lf 954848888547180572) (lf 4362444817) (lf 4362444817)) (node (lf 8120901719) (lf 1004418174752014344) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 1098989367538212938) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1777815) (lf 107213927415852) (lf 8117459208518689669180) (lf 1777815)) (node (lf 103916399599773) (lf 131948912050216) (lf 103916399599773) (lf 103916399599773)) (node (lf 778319) (lf 846758100181942292) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 765686706262540296) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 981901280086278228) (lf 9002984000946279481426) (lf 1269911)) (node (lf 12175256455500754599946) (lf 954858784151748654) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257831) (lf 860290894061338662) (lf 15638257831) (lf 15638257831)) (node (lf 3375425) (lf 891789696731217932) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3342709) (lf 882796790993436708) (lf 13355786375)) (node (lf 33538124898341) (lf 7896134284241535614992) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045589) (lf 9298140914424935563348) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 972885284470063172) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805715085) (lf 1135014318951071772) (lf 7969876236634862157862) (lf 10805715085)) (node (lf 1548467) (lf 9298122869240100470812) (lf 1548467) (lf 1548467)) (node (lf 121510733439179) (lf 860268902083624972) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 1044953867785855064) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361547) (lf 1080971124630487086) (lf 1044938474891575356) (lf 10537361547)) (node (lf 1597507) (lf 1008926169741606952) (lf 1597507) (lf 1597507)) (node (lf 843877) (lf 1004421474092253204) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 7305712368694143107080) (lf 3178773) (lf 3178773))) (node (node (lf 1319069) (lf 119854821228579) (lf 1319069) (lf 1319069)) (node (lf 1810573) (lf 8855446057362144362542) (lf 1810573) (lf 1810573)) (node (lf 131957033582820) (lf 1044957720237375526) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342663) (lf 7969876222341210996748) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155655) (lf 3293523) (lf 81371108507668) (lf 155655)) (node (lf 56628540153895) (lf 774698303698042896) (lf 56628540153895) (lf 56628540153895)) (node (lf 1843345) (lf 1135009369001230394) (lf 1843345) (lf 1843345)) (node (lf 13429788193594314407980) (lf 105014769844266) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624254603) (lf 3441023) (lf 891816085010481188) (lf 13624254603)) (node (lf 12617883788) (lf 774704900767809564) (lf 12617883788) (lf 12617883788)) (node (lf 134705007206549) (lf 1080987063925211232) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147447) (lf 1004418178912763974) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 123158389325864) (lf 972870985248866346) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1080958476085461032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 1004413776973873164) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 127550597431391) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 954870335869190202) (lf 8560280149878373056580) (lf 86322065875085)) (node (lf 5839052807) (lf 9297996777246626889772) (lf 5839052807) (lf 5839052807)) (node (lf 1990819) (lf 122608700391460) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 8117459179931387346952) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3342685) (lf 846758101054357524) (lf 1335443)) (node (lf 57727112241161) (lf 7822194185559232315408) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211795902611) (lf 1135026961187029056) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943791) (lf 122607492759602) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940485) (lf 107212047908880) (lf 990900775847247908) (lf 9731940485)) (node (lf 4362461229) (lf 8855211860285916020764) (lf 4362461229) (lf 4362461229)) (node (lf 119311441649815) (lf 747672311309844488) (lf 119311441649815) (lf 119311441649815)) (node (lf 8255332443) (lf 972888576562495562) (lf 8255332443) (lf 8255332443))) (node (node (lf 14295474325) (lf 107213926957100) (lf 8560280139982768406578) (lf 14295474325)) (node (lf 68723839311931) (lf 138546787041320) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 1099000914021089292) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658034801) (lf 666607514057605128) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 13087211584) (lf 9003002008747719229510) (lf 270351)) (node (lf 7047159877) (lf 8265105209906579554348) (lf 7047159877) (lf 7047159877)) (node (lf 16443547845) (lf 127556167467044) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 9003056017858387312648) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221568645) (lf 3260781) (lf 8117513229723985657876) (lf 13221568645)) (node (lf 129205167038635) (lf 837748699823554576) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995624981) (lf 8265123242996786741326) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332403) (lf 122608163848252) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745222795) (lf 89620667088924) (lf 1044956066809085988) (lf 11745222795)) (node (lf 7583834153) (lf 1080949679992602652) (lf 7583834153) (lf 7583834153)) (node (lf 8120967257) (lf 990896930509520904) (lf 8120967257) (lf 8120967257)) (node (lf 68727329366077) (lf 990907373118521426) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1777813) (lf 878304193596047406) (lf 8560199080687033729084) (lf 1777813)) (node (lf 16980091053) (lf 981897974504865832) (lf 16980091053) (lf 16980091053)) (node (lf 1827023) (lf 1004410478975811604) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 972852292208590856) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 116561319755860) (lf 8560280160873489334360) (lf 1237135)) (node (lf 14698537163) (lf 9297996778346138517550) (lf 14698537163) (lf 14698537163)) (node (lf 16577781927) (lf 1004411579695415334) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 76973061996556) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 990883183660941348) (lf 13355901063)) (node (lf 59926403964941) (lf 7896161305839299887120) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704738771155) (lf 1080980466855444564) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528306045013) (lf 990899682979577924) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1543675923) (lf 95662008287272) (lf 8560181054193896308774) (lf 1543675923)) (node (lf 16443220147) (lf 9298140883638609985564) (lf 16443220147) (lf 16443220147)) (node (lf 138003407855819) (lf 76972189581324) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548161054572732) (lf 122610042896472) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698111123) (lf 107214866432054) (lf 8117459212916736180292) (lf 14698111123)) (node (lf 680003) (lf 1080987063388209192) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1044916484390510612) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 7305757404690416893960) (lf 3326229) (lf 3326229))) (node (node (lf 1843361) (lf 123156242038880) (lf 1843361) (lf 1843361)) (node (lf 61028197556295) (lf 102258876825654) (lf 61028197556295) (lf 61028197556295)) (node (lf 16108036324) (lf 1098983323579875366) (lf 16108036324) (lf 16108036324)) (node (lf 3490121) (lf 8560181039900245147660) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 7748380189865518874644) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 79169132494864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728595) (lf 1080977167783411776) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 1004406082942500914) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624500363) (lf 116561319460899) (lf 990895278289027108) (lf 13624500363)) (node (lf 25841409253391) (lf 85766202261532) (lf 25841409253391) (lf 25841409253391)) (node (lf 9003002018649834406036) (lf 105012756471820) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880279) (lf 1004423676470984774) (lf 16577880279) (lf 16577880279))) (node (node (lf 1243039678521843730) (lf 131954482479144) (lf 9002857882564526833714) (lf 1243039678521843730)) (node (lf 103916399583387) (lf 837765192095219752) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839366271999406669852) (lf 972854491702034444) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023663) (lf 1099005867393450088) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 1080971125435793466) (lf 9003056050843736145988) (lf 88521223348365)) (node (lf 118211393151111) (lf 981879282807078956) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315726437) (lf 111063492804644) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 8560199052099731406856) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3440993) (lf 8117450179329202356244) (lf 872488965)) (node (lf 7046766601) (lf 8855211853688846254096) (lf 7046766601) (lf 7046766601)) (node (lf 8929206034056162730178) (lf 131949449314368) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8855513644349823500462) (lf 882808887433527356) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246853) (lf 963859940119330832) (lf 972888576092618788) (lf 10537246853)) (node (lf 3154452497) (lf 7822203199355556839452) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061472918) (lf 882780300131205128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980598971) (lf 1004423676739420234) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237139) (lf 963864889196724268) (lf 7305793462074738245692) (lf 1237139)) (node (lf 68723839311917) (lf 1080966172666970152) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353237) (lf 860278798225293332) (lf 16980353237) (lf 16980353237)) (node (lf 8657969217) (lf 7305577260705321746440) (lf 8657969217) (lf 8657969217))) (node (node (lf 778267) (lf 963883583041880142) (lf 8560262138778398425162) (lf 778267)) (node (lf 1477237858288320580) (lf 8855419034664868462636) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 7986815079) (lf 7248535588) (lf 7986815079) (lf 7986815079)) (node (lf 3522871) (lf 7969660049559096819724) (lf 3522871) (lf 3522871)))) (node (node (node (lf 882786900221427845) (lf 3441009) (lf 8560262109091584475156) (lf 882786900221427845)) (node (lf 8633859947400709554314) (lf 954842291477413904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133264076869) (lf 9298167932724164952142) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662547) (lf 891820484734795844) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 927831143905607708) (lf 134148204101668) (lf 1187857)) (node (lf 1466419) (lf 8265069172313467502620) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 1044909887320743944) (lf 15101272277) (lf 15101272277)) (node (lf 114852675792889672658288700) (lf 115455969452114) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1777801) (lf 107214061174830) (lf 945859283089244220) (lf 1777801)) (node (lf 1564735) (lf 1008922871206674472) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537184) (lf 909832138022010900) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3211529) (lf 1098953083654012936) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 1008923977362178134) (lf 9003056061838852423768) (lf 1826959)) (node (lf 1663173) (lf 1080959575597252654) (lf 1663173) (lf 1663173)) (node (lf 8121032807) (lf 945847187588923430) (lf 8121032807) (lf 8121032807)) (node (lf 3260741) (lf 7969759128750899150860) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061023700435124228) (lf 3539321) (lf 846770192460890148) (lf 9740061023700435124228)) (node (lf 4094009357) (lf 9298113855443775946768) (lf 4094009357) (lf 4094009357)) (node (lf 121510330785941) (lf 9298140915524447191126) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250566740) (lf 1044942872669577284) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422773267) (lf 10939269160) (lf 9002956955159259398182) (lf 3422773267)) (node (lf 2007189) (lf 1080949680529866780) (lf 2007189) (lf 2007189)) (node (lf 8191345281055680184474) (lf 860280996711710732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 1099000919121363032) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 113262784528438) (lf 7969903274725300846660) (lf 8043618171440365453450)) (node (lf 1728707) (lf 1135039055815114792) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 122605479493652) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 8117414143935113560072) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 1135039060579942512) (lf 417827) (lf 417827)) (node (lf 12322920488879339945998) (lf 1008919572671742006) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449960523) (lf 860290894329774122) (lf 7449960523) (lf 7449960523)) (node (lf 3260747) (lf 9002983962463372509196) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 9002776801278559600660) (lf 1597573)) (node (lf 126455515504802) (lf 981863889644093456) (lf 126455515504802) (lf 126455515504802)) (node (lf 50033618214931) (lf 1080980466318344256) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449927759) (lf 1004411580500721714) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 107212047712272) (lf 909834881834975268) (lf 9887652990688889487364)) (node (lf 131403384971431) (lf 1080949679992406044) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 630578720997998600) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 108864469827654) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537312403) (lf 13087211560) (lf 7969885250431186681906) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 1008901980485435432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103322218715) (lf 1044940126306500620) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958079) (lf 5460866824533992112136) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730837) (lf 116561319460928) (lf 8117513257211776352326) (lf 121508719730837)) (node (lf 1035945575395639430) (lf 1135001672419377196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 115455096930340) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 8117540244724680163336) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 7969885233938512265236) (lf 1409392645)) (node (lf 58827831877675) (lf 783705504295010320) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929206034056095482002) (lf 8043735292514105196622) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 945860937725395004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 990907372917112868) (lf 1171471)) (node (lf 7583686673) (lf 8264979100320919928860) (lf 7583686673) (lf 7583686673)) (node (lf 5973401685) (lf 1004411577682149384) (lf 5973401685) (lf 5973401685)) (node (lf 16846250171) (lf 111063493083210) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 1008913530458210348) (lf 8560172059089269456956) (lf 14429642887)) (node (lf 11658900734477227884572) (lf 116553870213160) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1826911) (lf 1004396185324437524) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 8559955857719852957704) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 1080977173353726030) (lf 9003056054142271029322) (lf 1319063)) (node (lf 58829979639883) (lf 9298167914032467279916) (lf 58829979639883) (lf 58829979639883)) (node (lf 6912794663) (lf 134155384815652) (lf 6912794663) (lf 6912794663)) (node (lf 3522875) (lf 765688905285795852) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3178869) (lf 9003001981259928535060) (lf 4765048839)) (node (lf 3020251173) (lf 1080943082922835984) (lf 3020251173) (lf 3020251173)) (node (lf 48933972254741) (lf 8855401042256591503444) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 1004413780731969604) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956877) (lf 981891931620196380) (lf 8117414160427787976742) (lf 9731956877)) (node (lf 11289920813158002606098) (lf 954848890963263516) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626072694859) (lf 122604674187272) (lf 67626072694859) (lf 67626072694859)) (node (lf 141304224719069) (lf 1099000918718709842) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959660571) (lf 963877534318641198) (lf 9002983988851651575868) (lf 3959660571)) (node (lf 516143) (lf 981902372551442472) (lf 516143) (lf 516143)) (node (lf 17248821469) (lf 945837291984273428) (lf 17248821469) (lf 17248821469)) (node (lf 3260685) (lf 8560036922513145774088) (lf 3260685) (lf 3260685))) (node (node (lf 6509830173) (lf 117660831383638) (lf 1098999263142969436) (lf 6509830173)) (node (lf 13624713357) (lf 8855392014166615818286) (lf 13624713357) (lf 13624713357)) (node (lf 7584161833) (lf 990896932522786854) (lf 7584161833) (lf 7584161833)) (node (lf 3211591) (lf 8560136003903971360780) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 3391869) (lf 1044928579017981988) (lf 1138699)) (node (lf 59927477723173) (lf 8265123208911926280208) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510599237829) (lf 1080981566367072342) (lf 121510599237829) (lf 121510599237829)) (node (lf 16980549861) (lf 122608700719172) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 116553870016547) (lf 8560280133385698639910) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 94561624227880) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810525) (lf 846753702135431180) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 120959097733212) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 119857706909750) (lf 7969939303522319876164) (lf 51129237020685)) (node (lf 15369674949) (lf 7822203208151649861676) (lf 15369674949) (lf 15369674949)) (node (lf 1925351) (lf 122606686879780) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 7305793433487435923464) (lf 3490079) (lf 3490079))) (node (node (lf 10773096719422698307588) (lf 6420169578360718196752) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893165199) (lf 1080966172667019322) (lf 13893165199) (lf 13893165199)) (node (lf 15772246187) (lf 891817740988891178) (lf 15772246187) (lf 15772246187)) (node (lf 3408207) (lf 747678904554389524) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 286725) (lf 3195219) (lf 972858889278357524) (lf 286725)) (node (lf 1368103) (lf 8264843985735028801552) (lf 1368103) (lf 1368103)) (node (lf 16175079631) (lf 9298140900131284402234) (lf 16175079631) (lf 16175079631)) (node (lf 13429788193594314408036) (lf 1004423674591936554) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9597722763) (lf 3539325) (lf 1044932977064558628) (lf 9597722763)) (node (lf 12617883818) (lf 1080943083460100112) (lf 12617883818) (lf 12617883818)) (node (lf 134704738771093) (lf 9298167939321234718810) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147507) (lf 909835982755938374) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 117660831105064) (lf 882798992701292586) (lf 12013756563)) (node (lf 33539064487979) (lf 963864884028997672) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 1004411577950584844) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 1098999263142862940) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 107214866481210) (lf 8560262135479863541828) (lf 85837127663781805736280084)) (node (lf 6912860231) (lf 837764092986343468) (lf 6912860231) (lf 6912860231)) (node (lf 1925315) (lf 105015977410596) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 882780301003620360) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3244381) (lf 7969840197942238478356) (lf 1204363)) (node (lf 57727112241189) (lf 6420241635954756255760) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020456222074355730) (lf 117655797940288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194319) (lf 990889780932476978) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940491) (lf 107212047826960) (lf 107759387836452) (lf 9731940491)) (node (lf 1071961176664227982) (lf 7822194192156302082076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215052822) (lf 74773166325768) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 945866978798223434) (lf 2056315) (lf 2056315))) (node (node (lf 14295474325) (lf 107213926875180) (lf 8117540267814424346674) (lf 14295474325)) (node (lf 1548349) (lf 117653515976744) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 122604942622732) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 7969624018563054534664) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414155484147122316) (lf 131952334995520) (lf 9002983994349209714758) (lf 8117414155484147122316)) (node (lf 7047159879) (lf 8855392013067104190508) (lf 7047159879) (lf 7047159879)) (node (lf 6778560549) (lf 120959097602084) (lf 6778560549) (lf 6778560549)) (node (lf 3195187) (lf 990866692060708872) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 7969903248337021779988) (lf 4630814725)) (node (lf 102816082665643) (lf 9297942718657935556624) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933972369429) (lf 8265105228598277226574) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 1044957721713770556) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 878296495806578716) (lf 1044953867785797668) (lf 9731956871)) (node (lf 7583834157) (lf 963856087936139292) (lf 7583834157) (lf 7583834157)) (node (lf 6510288981) (lf 972882532000006152) (lf 6510288981) (lf 6510288981)) (node (lf 68727732019293) (lf 1099000918181838922) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14563942549) (lf 1135014320024813612) (lf 8560181066288524214332) (lf 14563942549)) (node (lf 139100906021037) (lf 8053588008) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843423) (lf 1004406080929234964) (lf 1843423) (lf 1843423)) (node (lf 3227907) (lf 846751500763168776) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 1008922877850550356) (lf 8560280157574954451026) (lf 1269903)) (node (lf 12175328513094792527882) (lf 837765192497971246) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911047) (lf 882810541465698342) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 972854491231846412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 891803990382395428) (lf 11208351879)) (node (lf 24741897609229) (lf 8043708236831480463376) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 8855446078252865290324) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 972885278027612228) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10805715081) (lf 94568939094056) (lf 8560172046994641551398) (lf 10805715081)) (node (lf 1466517) (lf 8265123215508996046876) (lf 1466517) (lf 1466517)) (node (lf 138003542139091) (lf 666609717040283660) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975676) (lf 1044957723592818776) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550643867) (lf 107214061633582) (lf 9003056046445689634876) (lf 12550643867)) (node (lf 565315) (lf 1080983764853276712) (lf 565315) (lf 565315)) (node (lf 876645) (lf 990896931314827284) (lf 876645) (lf 876645)) (node (lf 3227925) (lf 7969795155348894924808) (lf 3227925) (lf 3227925))) (node (node (lf 10805813393) (lf 119859854639194) (lf 10805813393) (lf 10805813393)) (node (lf 14832672909) (lf 1008901982096457774) (lf 14832672909) (lf 14832672909)) (node (lf 131957033582820) (lf 105014501408806) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375433) (lf 8560172032700990390284) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 155659) (lf 3342675) (lf 1098959680723779604) (lf 155659)) (node (lf 30239724199943) (lf 783705503087001616) (lf 30239724199943) (lf 30239724199943)) (node (lf 1974417) (lf 954876376337989696) (lf 1974417) (lf 1974417)) (node (lf 13429788191944845590572) (lf 122606955888682) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476787339) (lf 3506559) (lf 909830483788398628) (lf 11476787339)) (node (lf 1433647) (lf 783712100156768284) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 9298240000213807661152) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798679) (lf 972886377539240006) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 131948911853603) (lf 990885383758381098) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 94566053412904) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 945832893937762316) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 127558314983528) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 963877535123947578) (lf 990899677409542212) (lf 103914386186381)) (node (lf 56630687948871) (lf 927836086473326636) (lf 56630687948871) (lf 56630687948871)) (node (lf 1597603) (lf 108864469516324) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 8560181037701221892104) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7305793440084505690132) (lf 1597587)) (node (lf 2751766537) (lf 7895981161854204739600) (lf 2751766537) (lf 2751766537)) (node (lf 120410819158163) (lf 1080987063388209216) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911055) (lf 1098983324385181746) (lf 16040911055) (lf 16040911055))) (node (node (lf 95118293082253) (lf 927831143100301328) (lf 1044943972181000228) (lf 95118293082253)) (node (lf 3154485265) (lf 9297933718055750565916) (lf 3154485265) (lf 3154485265)) (node (lf 9076798002144061571270) (lf 1004393985495842824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 1004421477716131914) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 927836092177694764) (lf 9003001997752602951730) (lf 1237015)) (node (lf 33539064438813) (lf 102258876825640) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890928797) (lf 105013292859412) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658034785) (lf 6124985639985762959368) (lf 8658034785) (lf 8658034785))) (node (node (lf 778273) (lf 138551552344128) (lf 1044943972449714246) (lf 778273)) (node (lf 5973254153) (lf 8855401020266358947884) (lf 5973254153) (lf 5973254153)) (node (lf 134155989721284) (lf 127550328922148) (lf 134155989721284) (lf 134155989721284)) (node (lf 3359031) (lf 666609713080860684) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3309933) (lf 8560235087493820203028) (lf 10000375941)) (node (lf 102816082649227) (lf 8855274904083629555728) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158341) (lf 8855419053356566134862) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 1098983325056270396) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 107212853133340) (lf 120953527566372) (lf 11745222791)) (node (lf 7583637521) (lf 85769960554524) (lf 7583637521) (lf 7583637521)) (node (lf 123709622509781) (lf 990866691188293640) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329235005) (lf 1004423677276291154) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319049) (lf 95661806960675) (lf 7969939299124273365052) (lf 1319049)) (node (lf 16980091037) (lf 1008919572671741992) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 891817739512496148) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 990866690986508296) (lf 3293443) (lf 3293443))) (node (node (lf 1564823) (lf 1135023667417153620) (lf 990910672525819992) (lf 1564823)) (node (lf 15772377291) (lf 927837185984954414) (lf 15772377291) (lf 15772377291)) (node (lf 15503777959) (lf 909832139229970470) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 1098955282677268492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 1044926379994693668) (lf 13356032135)) (node (lf 4094009381) (lf 8265096187314162008080) (lf 4094009381) (lf 4094009381)) (node (lf 119311307530389) (lf 1135023662652391508) (lf 119311307530389) (lf 119311307530389)) (node (lf 112434676557187077582389332) (lf 990899676537126980) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3422724115) (lf 107214061027368) (lf 891803992932794406) (lf 3422724115)) (node (lf 16443138197) (lf 8855446047466539712540) (lf 16443138197) (lf 16443138197)) (node (lf 120410684874907) (lf 122604942032908) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 1098997064119550015) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12550627467) (lf 4295409699) (lf 8560181070686570725444) (lf 12550627467)) (node (lf 1614019) (lf 123153356161064) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 1044957719029415956) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 7453331357280361742344) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 123158389522528) (lf 303139) (lf 303139)) (node (lf 43435743043599) (lf 123151745286198) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925227) (lf 1098969576328912934) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 891789699281633292) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 7969741118750436147220) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 927820693310341136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033618231379) (lf 1135020364117164096) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 882810542271004722) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 138551552344099) (lf 1044938474622779428) (lf 1155085)) (node (lf 61026049810471) (lf 954848888546983964) (lf 61026049810471) (lf 61026049810471)) (node (lf 9002984002601856041108) (lf 107764958093380) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781975) (lf 1044943978019749958) (lf 16577781975) (lf 16577781975))) (node (node (lf 1243039678052057092) (lf 8053391395) (lf 7305793456577180106802) (lf 1243039678052057092)) (node (lf 138001394393259) (lf 95661806960680) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441861148) (lf 1004421473555382284) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023647) (lf 134153237332076) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638221) (lf 107214866939962) (lf 1098986069003436100) (lf 103914654638221)) (node (lf 1035945575865442498) (lf 1008900880973955116) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852597349) (lf 111057050353700) (lf 7852597349) (lf 7852597349)) (node (lf 3195179) (lf 8117513223126915891208) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 8560172037099036901396) (lf 1409359877)) (node (lf 1400875) (lf 774698308798349328) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 1135039055815114816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 1004410481660166204) (lf 1974385) (lf 1974385))) (node (node (lf 11610988677) (lf 963877532305375248) (lf 1044946171204288548) (lf 11610988677)) (node (lf 7583686697) (lf 85766202376220) (lf 7583686697) (lf 7583686697)) (node (lf 9076798001593970114710) (lf 1004410478170505224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 1044946177043005514) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237127) (lf 963877534184423468) (lf 7453367414664683094076) (lf 1237127)) (node (lf 68723839311901) (lf 102262634922024) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832803997) (lf 747678908379611156) (lf 14832803997) (lf 14832803997)) (node (lf 8657838145) (lf 7748299118475156291592) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 981897979403911246) (lf 9002983996548232970314) (lf 188431)) (node (lf 1477237858288320520) (lf 9298140892434703007788) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 7047274567) (lf 14966161444) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 8117234002149041668108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3457393) (lf 972858890620960788) (lf 1105927)) (node (lf 8633913990596238000266) (lf 963849490866372624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672078421) (lf 9298239990318203011150) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880275) (lf 1004411581708681284) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140957193) (lf 927848736091652124) (lf 7231925408891845099558) (lf 1140957193)) (node (lf 63225878470707) (lf 9298086840443081441308) (lf 63225878470707) (lf 63225878470707)) (node (lf 123159866687700) (lf 1044957718224109576) (lf 123159866687700) (lf 123159866687700)) (node (lf 114852675792889672121417788) (lf 122609640243282) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 972865490509791368) (lf 927848737299611694) (lf 8117540273311982485564) (lf 972865490509791368)) (node (lf 532543) (lf 1080980466318344232) (lf 532543) (lf 532543)) (node (lf 12987084341976450695200) (lf 909808494965243924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293449) (lf 6936723444023752441864) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627507527822) (lf 1080981569252753494) (lf 1098997064119713880) (lf 8191210140627507527822)) (node (lf 1810635) (lf 95665565204526) (lf 1810635) (lf 1810635)) (node (lf 8121032805) (lf 1004418176765280294) (lf 8121032805) (lf 8121032805)) (node (lf 3293509) (lf 765688909715030028) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9731907719) (lf 3187075) (lf 891806189405683748) (lf 9731907719)) (node (lf 7315365933) (lf 8265105194513416765456) (lf 7315365933) (lf 7315365933)) (node (lf 134704470319301) (lf 8855446079352376918102) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549875) (lf 1044957722250641476) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570256915) (lf 4496818216) (lf 8117540261217354580006) (lf 5570256915)) (node (lf 16443220117) (lf 9298239962830412316700) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956933029675162) (lf 1004396184787566604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 1044956072647655516) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 116559171977270) (lf 8117477227315245695044) (lf 1286173)) (node (lf 1613893) (lf 138546787581992) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1098983322371915796) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 8560136001704948105224) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 138551552344184) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 1008923970718318646) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7181262891) (lf 882810541734133802) (lf 7181262891) (lf 7181262891)) (node (lf 3293515) (lf 8560280119092047478796) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 9002812830075578630164) (lf 1138823)) (node (lf 1035923583015338118) (lf 1008885487810969616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020456222141603906) (lf 116556286296128) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449927727) (lf 1004418177570586674) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997286160605194) (lf 878296495001272336) (lf 945863679390810148) (lf 9887652997286160605194)) (node (lf 131403384938639) (lf 85769960357916) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587207) (lf 1004379691844468744) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259515480) (lf 108858899685446) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1220755) (lf 138551552344104) (lf 9002902918560800620594) (lf 1220755)) (node (lf 9224227824150620029098) (lf 1080959575597105192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977949) (lf 1044912086343999500) (lf 123709890977949) (lf 123709890977949)) (node (lf 1827007) (lf 630578717038575624) (lf 1827007) (lf 1827007))) (node (node (lf 6936696433977169445004) (lf 117658683621440) (lf 8560235114981610897478) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 8265069181109560524844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693637) (lf 122609640030244) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 8560262102494514708488) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 8117459186528457113620) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 7822203192758487072784) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 8265096221399022469198) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 972882535489667132) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 1080971122617221136) (lf 1044950569250865188) (lf 3154255887)) (node (lf 4362444841) (lf 8855274910680699322396) (lf 4362444841) (lf 4362444841)) (node (lf 66526426882133) (lf 909832137216704520) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846119099) (lf 111057922941002) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237141) (lf 1080958479508570156) (lf 882808888305942588) (lf 1237141)) (node (lf 12685107373) (lf 117653516058664) (lf 12685107373) (lf 12685107373)) (node (lf 794719) (lf 860285395295158292) (lf 794719) (lf 794719)) (node (lf 141304157569248) (lf 666607518889443336) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1319055) (lf 113262784872526) (lf 1098989367538319434) (lf 1319055)) (node (lf 50033081278475) (lf 1080958476622889004) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040927463) (lf 860280998456541222) (lf 16040927463) (lf 16040927463)) (node (lf 3244349) (lf 801717702841630732) (lf 3244349) (lf 3244349)))) (node (node (node (lf 9597689991) (lf 3228021) (lf 9003056024455457079316) (lf 9597689991)) (node (lf 4094009387) (lf 79172890787856) (lf 4094009387) (lf 4094009387)) (node (lf 64327403610133) (lf 963886876543598676) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 945863686705791044) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 1008913529384468508) (lf 8560136018197622521894) (lf 9731956873)) (node (lf 11289920815357025861650) (lf 9298113862040845713436) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961290) (lf 1098983321566609416) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304224719037) (lf 990910678095855704) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107144219) (lf 1008901984982138926) (lf 8560280145480326545468) (lf 6107144219)) (node (lf 1564859) (lf 1008923970718318632) (lf 1564859) (lf 1564859)) (node (lf 17248821465) (lf 1004418175557320724) (lf 17248821465) (lf 17248821465)) (node (lf 3293453) (lf 747672312182259720) (lf 3293453) (lf 3293453))) (node (node (lf 4362346513) (lf 1135024766928781398) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 9298113871936450363438) (lf 14832722061) (lf 14832722061)) (node (lf 8121032745) (lf 990883183862710310) (lf 8121032745) (lf 8121032745)) (node (lf 3227975) (lf 846753703007846412) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2885787659) (lf 3416479) (lf 93465736462372) (lf 2885787659)) (node (lf 59926403915789) (lf 9298140877041540218896) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007239381) (lf 9298239994716249522262) (lf 134705007239381) (lf 134705007239381)) (node (lf 16980549845) (lf 1098986074036666436) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013707411) (lf 116553870237736) (lf 1044926380263669798) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 837764092583575592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332555817045) (lf 882810539720867852) (lf 53332555817045) (lf 53332555817045)) (node (lf 909407) (lf 120953527591004) (lf 909407) (lf 909407))) (node (node (lf 51131384569877) (lf 119859854393398) (lf 8117513256112264724548) (lf 51131384569877)) (node (lf 14295801989) (lf 8264925065921484406828) (lf 14295801989) (lf 14295801989)) (node (lf 1990887) (lf 105014769303588) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 7748515291257270468616) (lf 3522847) (lf 3522847))) (node (node (lf 10773348923201055662114) (lf 6862891436130552741904) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8781650092016033906830) (lf 102262634971194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1126030764498567338) (lf 1004411579963850794) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3440975) (lf 846758097832935444) (lf 3440975) (lf 3440975)))))))
set_option maxRecDepth 524288 in
private def p31395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0e1b583c2884b0db421245558a7e15522a8c53f0aa1154e29f8552a59f078c967438186de0e02949c1f7252549e62a59278a54307e495050bd86be42f294cc375253149ce2fb9272a4ab197c92a521386ce484a90cc5a1243106a60f481a8a45f0194917520186c248028f5c5ab23d50a8e1b082a285530d8415443ff8a9a0ffa128c1f904a109560fc825484a707e412944f38a9213ca1e9c37307a510d61ba8434864b0d7c192431f86be0c7a18ec35f063908860fb8220843b07dc10e425783f2095a21ec375087910de1ba8436843707dc10d439d86e20e7225bc54b096d12d62a584b48967152c25942e383f60b8a12cc1f904b10e7e1b8839e87370dc41cd439786e20e5a1ccc371073110ee1ba843a895f152c25744b18a9612c22b1c5470ac513ee2a484fa89ef152427b44f58a9213d227cc54909f14a7e1b892d2a5230dd4948528383f24a0a2c7c58f253d18460fb8610854b086c11085c905491de63bc81b8a5b704e49518156903320ec40c47b190de1ec296cc6290c8543d60b3819ea02b405487a52d78ed6218a96ac721053e075a969c06f0b9e0e7a968c0cf019a00c2967c53f0e6e1552966c2c105862972871d0e3088a117c22d9030a1c7438c229844f2065438e825846722f910e61ba8438a02f438c8728467202d438e22f845b20254056966901508ce438a966c453089e404a965c36101924802964c1db06564b1e0ae8186a58b114c8bf52c388ce114c8c052c182e203140eb47758f9e1dd295fd2bf141a0b1c51052bf858a0b4458652bd82c21abc20b84e0a013402484f9001089a428a2acc53f0ab14aee26484bf16bd0e060268380a573152c2a384d6a56f17142f452b5a30e415423191cc8c4718943118590a56720d4436c86f10d94ac629f81dd0a1a1552957c0af034d4ab660e8c25082e30aa955d03b2316111c8c152a9a0ba464422891c8a54f1c1438686e48873197c21c52a58e721b9a951c54b23c24a4c34b84b4a1eb406c87a845121d510e60858438a5430dcc2fe8590a53f1604012822086430d7c190529d8be601fc2b88243108a1e763e1879ca53707940e281a2a533040421d52978b9a4a4a94ac2e30062093c0b78322a527018c11052918a92152c21a45cd8b9a1724390528f848e0c7a16ec1f505b94a361ba8101087142f635a8320a01342f48028449201142f62318451217914be39c852ea5170dd421c4757905e1d5a944c3710b860e6a943c1f70b8a0872191c35f06454a161af86b506454a0e2fe809504ad0a9e1b082a6a5030a8c93fc6310c5a164293ed27d230e0eac8b5527d87620e948d1527b8e4e1b5293cc139096547de1b585f723ee49ca93bc04124e149d60dd81c502ad49ce0f98085048949c62cf837a8faf20bc3eb526f81e2010c229920f24db482408b476b905e1daa922c36702fa484c922926b8fb21db63e1876c9f2f3e5c7d4844f1f051b062be857f0d8147862e791e0a4d313242aa52678e560d8a932c53f0e66155a91fc59d007248fa8fcc59d23f1498e2d085f303e601fc90c824323f61e02930c7a50ec9497e1b8854d0a960e7a92ec08504851e9643b87a4a4b70adc1668a3ca4b349642d285a1232d4966853859d2151495e117822920c94956085843c86030d6c180525386e201a4069839ea4a300c40b181d6a49f14fc2ab8185249b20cc3b8c87f0ee1087e0fb821ea3c307dc8f0524b82be138a924c7cb107320ec41c5247809e03ec018452f8c461c820d4c5470a5e158a0d3c1a7037606a2915c5712456183a922c46701de0462921c59b04051d563c188790ea94906071807aa47f07bc91ec27d040948ee35a8720a4731ce4372523790961e1291ac1ef0466080a919c233040148c6365860ea45f15e42b9839aa45b15c4915c84910ee20fa3a4c7490f0948a636584650ce548660f7803f2431489e2f8860aa44b07bc1328204831b02ec0c6819503ad488e18a81d6a4431e34424521f8fa6212e433884aa43b065c07080baa4371b34339474d8e9a2184339521984fe08123f7c7ef10ee1f423a4c7491096485e31d860aa42b1fbc43b8780a427168c022846706f5484622980f10231483e2d28204a41b07740dc85550eee222c418520b823248263c3876990a61da2903c0a1240b1fbc43b8758a40705f405152018c520a9a78fcf1f04e609c47954f1f9e3e09e47a951ff811602ea308c5c500d60882306c6110ace183207ec5f10c1d03ee07e80fb03ad47f61b082a48ddf153431983fe8ddb1bb438186ee8f4f002400187a6a3e3478c0eb47e3905e1f8a3cad1f10f291f6e43b87ee8e871d0c3ed51fb90ee1e528fcc6cd0c1d211e09c81d690171d3440547458e8a211a3eec7450fb91e9e2f883c68f1f1e3c43c87a6a3ef0f1c3a8879aa3eb183c8f9c7ef23e321dc42447f790f21e3a150c36105411d463a887f6a3df1e3c43c8796a3db4004178908aa3d712148f4478d90ee1e328f4c36f07011e664338798a3cf20dc3b1c8590ec5479609d813d0061478e09b81350061478603782209faf09cc138825d1fad29ce86482791f8d29b65398a6f098629b27c5c3a307620eb47c5420183de080245fc8bf135222b44b2c2bd12a922fe8f08965057222fa8f0c2bb05a2228a78ed1e11e3a00d401c8fae9e3b4784796803f1e39478601b803d00863c7a8efc1e306c5) (ReplayFast.packedGroup 6 0x3140638030a78705940b193c180f201dc018430d82ba1aac18653bf8a621cec1a386eaa77b1ca42808556a7771cdc9dcc1e10ab14cf63498133060508e619c823926794ede2878188a76b42641178f78a7673eac11790d0a763143c5ad531586624c52923c08b03f2491a9d7c5090a0e31aa9d6c27904e63f2a9d5d0d104e23fea9d4d14322720e8c8ac4aa995522edc2818aae955314042878aa8a74f17645bb53a5899a13046398501190129ce539827304e23fca9d1c3590d56185c42052978d524a5a9d0c68b0d3d0416084810503ad4e7e28483c8a73b059c1a0819ea7370d7c0b381d6a733059c191539789aa47a29cac12702ad4dee099937a8f731ee43e3528586924a122f6c6af09c517ae2f585730bd94e4e4058424a723012405d538f885212ca9bfc63326fd4e362fd8256a7171aa436b5389900220da9c3c0b9033d4e1609c84b4a52b155494a86d4a52f1ca494b5383a5a20a9a9c0c37506e613d29bfc0d3054d4df60b381a2a6f71a4c180532da65a1ffa9bcc16d03ad4dde26884b4a6eb4c4c0c4531582ba1aac98a8188a6e7013c05d5371849247f29b7c76b0f354db62e7806f07394b6e06992daa6d74a542aa50dd9eea43741129094a6d31dc40c45367891e47a29b2c81f10654d8e3b987caa6c31c3c98c535f827212da99dc15d26754d760b1816500614cee198933a8ffb207c3fe528582ce4a129adc7050e1a1baa9acc76110a14d5e34a87208cb319643905355a5a60fa29a9c7cb1072156299fc167267d4d4602080a0a69f17ec12c534d8d661474375534b8f0208129a4c15d065606229a3c1d9268a187e198861ea68b143c9a1c7290aad4d0629886eaa67f091c98c870f06454cf60ae933b8d560c3a99cc5ad23d1211e2a58846a66f21843e353358ba64b62999c7eb106d4cc6091811d00614cbe421932d902a129a97bc0bd03664bda995c2a1054e18b412b53298f161f62993c1ed0ac517fe12585fea64b030c1fb53238d7e13ea990c4c1263f0e14348c6930266129a30fc6ab02ba0d64287872903ba14fc41888330f6e1dc4430830f061a061c0c486d70daa499c03f85f30c9203bc305884923f61e9441f824305ba1a4430f8840a63b07ac074531b81924c6612391fca62f05cc27c53158dae4c4e3ba88869fab3f5413f910c89c70584271531184b20a22987c23705114c360df81cd02ad4c2e031821ea52f4a5c2ab53098c2e0fd2983c15f0a124c1635484e2a6071684980c27f24324bfe91b860ea5fb079409381a0a5f74bcc1fa52f982e61afc27c52f7861e08dc8fe52f5819247f2979c3bb07d14bc633d86e4a5df032496e52eda492155a975c5a90bd14ba635984f8a5cf185c1c283f6a5cb0e141db52e380c201ea970c15f0d52105c27052df8192091c96ec62923f94b6e31991fca5ab07b4966c4d50ac54b062e29292a57b16ac955c5c30bd14a8e40587d4a53b1aa427052978dae4a564308832a51f1f5c3be479d8f3a1dfa940c8411061018602f806103ad49c63a7877c837306e4422486f8d5221ba937c7290a1e1552934c6290545499e36a859d0dad498e0fd9294a4bb0d8496a418d809e063292dc1f32539483629f920c854b07dc152524f83ee4b6a925c361250149160fb9296a4870774927524183ee4a8a918d0e3255548a63979268a40700f490152258b3a48a290dc5a5243548762ce9230a41f0afc96651f78a924b028efc541257914be358852e912302148fb488f86c24a3a446c2cf24b5222e1ab9266911307bc937487f86ce49c243ec27f24c521e6022924490ef17dc92e486f8a82492a433c043241d21662d29224907707bc921482f80924872411c04924810b660fa82d883fb07bc0fe424183e60902122c1f30489090e0f9824287970dac1e545578a7e155a181c35b060508560f88214842f07c410b43c786d60f1a17fc35b05fd0bf61ad82fc85330d7414c420383de080a0ffc1ef03fd08fe0f9823e840b07bc10242df83ea0b7a16dc1f505b51f3e1ab91de86c70d5c1b1437b86ce0dea211c36d08450e461b48390883f0db420f442786da109a210c36d0841138e2a084e287eb15141fa44df8a82137a3bdc7cf0ef51f363e787cc8f7b1f3c3de47b58f9e1ed20dcc83b03711dce41d8772900720ec40147ed9076208a3e1c83b0fd900563e180148f171f0c3c547618f861d823d6c7c30f591d3e417874e905720bc415475f905e1d7a406c82f1019215e42c88569003216440047eb90b21faa3cfc8590f3d205643788148fd321bc3f4486190fe21f240fc87f103d1ee643f87b89083222c420475391161d4a40ec88b1039204644588108ff7222c3fd47b791161eda3d7c88b0f5d214e42988609053214c41447c190a61f02413c867104d1fce43387f28f7f219c3df47a390ce1e8a3adc8670eb51e8643c87a0907f21dc41f474190ee1d02402c87710091c064488700908b223c3804843911a1c02420c8890e0115c64208570907f20fc2b8477f908a15c23bec8430ae106e63be81b88ef71dfc0dc47778ef606e23a9c777037100563a980148e9f1d3c00a474b8e9600523a3c74700291d063a08014a5a70fe41e9523d83de167491e431186b20c42186c35906190c3e1ac830e89c3150427044a58a861292253c543094d0fce2a283f287ef15141fb43c586d60f121e4c36b0791)) (q (ReplayFast.packedGroup 6 0x8c410054219972334c2cd85e51a6a1e1442583a307b250ac90b541799a6179469a83a31d39505665c8cd30bca34d412d8cab282a09741d18dfca82b1794a0b8cb89e1732e41399436993717949ed8cb9007200fc0238cd3287a326a74bccb919a6166c73c92170be617c4a0a4cd38bca4f6c6694e0981de045a669d43119a63a5c1f194311c123c2a75bc0d7280e0802704d4311a3a32e466980390b4209fca108e091d6e0204a1f87810f121e143ed875f10960f24050860f0a123bdc1f08e979d2e39caa1fd21919713826a188cb91a3a09fc2d08cd30072374c704943f288308bc100543f80fe1e243af943981ae0272a10c5f30be238246e98eb6997350c46d68db3197217cc2f8942099731794a1f836100c6087c2bf9441287233ac01e8d2f01fe360c0208d890ae636cc0388cb90b2a00240039443109220fc3248381091e36e2a1ec5e51a6a0f8ca1e543fa862179469a943ea8835104a1cd43907c63622a22c2af058a2f52684ccf51ba63422a21c5950bca18ec305825b04c609e46558cf4a88350c438e870b06c236b46758db30b2a510c6bf85f304da0a24321863b17022e6430582b92882213aa21d4311b5a18eca1c8d89286236b42f28d351b1e32ac12d8dd31b2a17c41f08da701021654305884f0ebe02840be83ab074e34bc652814b1b4151063af8de6a87f36b46c783ab194950f6659943b8756394aa1cd4310bca34d46d683a31b1d3a5ea1885e51a6a0ec41d28e96a86f179412d8cab04ba3832a1ac655251550ce0788116a86317941b09286a7fb17c49fe542f8d9603f2a16c6d1282550ae2f88e84a84335fc6e98d94a833161412c541784b609746558df6a82b37dc6e98e58a8133c5c2308efca7fb18dc3054cab86be0d841298cab04a14fa657d82b9160103fe1af80ff05c537766ee85f31ba637f26f6c08b04b1379e03f809c9bbb34d41d18e84997334d41b085b10b6e087c0318cb88e9317c402387490409374e1af83611b9f17f404a82589b8f00e441d4dc590ba48926e0c78103fd36fe3b581188eab1d541004d7b81de482269ac36119e3173c037821e995715f400f821e8bcb35ec6f385a127fa37b42f287db109236fc30745e59b8a371c6bd93e9007e33c46f393fd0392179438983dd09f2373c01c8cab000637746e08d350792136c6e98479253215dc1c053e99bce37146e38d7b281233c41ee8dcf1bda504c6dfd3e904d236faa09c5a1040a48dc07e4ded8bca37746e08d350d9637b2a04d3fd1af616842f28ddd1b8234d413f92190f0a212c307921d1bdb1b446f653e781024e7c0504dc58bca37746e08d351b8a1184a094dc59af6011c2d38dc11a6a0dec3ec878b040a4f9c1788dc49bdb371417b8dec8bcb50242f28d7b07c20f941eb8dc71bce33c46e785a7008e4ff490c80810f121e143af884b013a0b44305541385ea37b29ffc08128313706a108dc11bda119423394171bb93706a0a8d7b00861794a0493ff0f021e243d2876b02220bcc1748dc51b820cac19b82df0ad2504aa14c4a9284f01941ce5425810a17dc1e4542381020282a10d4151af6010c93693ffa81235ec02193ff0409507e3eb837aa83b49b41025403887e045a6f1c1770d860d4a2f2cd7b0bca378c2cd94092806010c10287851096379c9fe9216a8331e243af80a0a80734d417a82f1280617946f182311af55026a048d7a8bcb35ec2f29409a8124fa612d8d7b27ee4fa22f2cd7b0bca4ffe2d08de68bcb17949ff94139af6010c10287851096379c9fe860ea7ff35ec2f28043040a1e243b594150d86045c2f294131bda50746e3843f0b5235ec02182050f121d7c1af83610d0647a42c2801900a20964678941927fe36faa0ec43f0b5211446e9941b8caa1a0aa0cccf10bca05ec1798dc4a82735ec2f28043040a1e243b59415283237742329412a83335ec2f28043040a1e243eb9213282f0f846e3541581e203bc6e9940f1b81504e6bd94118086045aa07c35f281b042c32f82e28bcb34d417885e4a817025c987540984ba36fa8f5c05323d517962f282e71b814ff62f993fd1b7d17966e293e702921792a03d3f901394f9e6bd827d1bcd17966bd8cab03a6070411785e519e203a406b8a148bcb37149f382871b8a35ec6558039045e07f43c2884b06be0d840458de704b216849fe857d0aea1794a038b2e8bcb182431b85e4a80f0cc43688a9503363772a01cde71b8a1c4c38594031bd94f9e1af8b8727ce4fde1af836127ed50163ae87690221500e37386cd169150062ca9216a7ff01fc05053fd86be0d842f785f104b202546e753fb860e0b7a9fcc75b0f094d9e0299366a7ef022c12853f58086482608b920910754fce02193f1822e482410153ef89524a329f6c5ad09060e029b3c5ad26cd4fae102867110a61e1a9f4cde704fe33c29f3c3071b7d4f9624793e380a647a29f0c5ad07014f7e2d58380a7bb195494c53db86c24f66031821aa7af0d643558840a70f06fc0e393868cbb07e40fb82a28cb3197432c53d58d561b5a9b8c03125a24dc29e9c04303f94f460f681390ac61c1425a53cf8d16131434e53cd8a6e2ae429a8c0106722e1c19393cb87ca0a329e4d2b30d494f1e09c8156902f1c1438a8642900302c40f381a48deb030440b8811100220c41fb86f527714f160b986bf09ed4a563949294818f) (ReplayFast.packedGroup 6 0x1e9407782df0c8a15bc16c91fb06ce32542f281f106be0d840418cf51a1203f430586c30d0615d42d482591a3a01f42ec8741041e2f2a120c0ef06ce0d841838cf51a120a5469180fd065a2acc1208ab6852b0c1c684833101fa348a120c2d70bca07c41af83610422083c3bf87410bde01f412c423f84fa348a0bcc19b01fe08fc6a480431c2e325c17c81791cf2168413e93e70f021e243c3878523f61e943b5884b0106510c6fb40838f8203bc2f283070be6020c16c824104122ae20bccd490d8605e473c424582fe0a4455841798086325c2d0827d27ce1e043c3878523f61e943e0884b010637dca148dfc810703bc2f28355060e17cc120824505be0cec19e82d90c120a5c14a80830c96193439a817905f606e211fc2f9047e34fc5c48891171a118c1f28e24971b08dc2f28361050e0a445be4891808e169c9f387890fae22441bd4b8984b609949fb8df2847f011c2d393e70f0a212c3c087a523f621d45c4823f04b609949fb8d3a847f08fc69d8dfd1ae217bc2ba8585158508fe18387a9048208fc2b7800f05bd2e2602385a727ce1e043d291fb0bca03bc4488265060e0b7c2b7829104812ae61af8111066e2cba448c463008e169c9f387851096224455c8dfd0bde15d42c28ac307ca3bf2561c60f0d861a0a55cc46307ca3812448c25b04fa4fdc70648758b4e486a3dfc25b0f57334c10247998be6183a3b3c7cd10e9066e07f8d8919d6512c0cd426b980e30242818ac28337361c6c1826b1a5e0bd46dc85a30c921d9c0cd8d7f27ee37f412d8db30bde1b34a1d42eb90a621320cdc2f51b721d9c32485a31b0e0c1c175800501f2366ca0f835f0d9e369c0cd847515760cdc5fc42eb860e192416f87a510ba0baa3b3c45b029a3682175c6730d9a36ca135cd871b0607040e4810f01de011417c879902ee068c08887650ece1e9413587ab087e11cc1758d9b1afe193c9fd42eba7ee096c175426b90961efc3618db3287e35fc183826b06791eae3d58db304b609ac9fb8d7e8f57511c02280ef06ce17940f883070f561a0c2b983df1b2a021493988910f360fac3a7805700ba0e6c6c747ad85be1eb43bf47ab808a03bc322865505be366c3d584511b7d1e666c3879908ba368455c8d7f1bfa15f42ba81550bd232941d88dac95730c1c6d085e506be0d843d48155162a2a8e1148ca48f530a442f247999b0e0d7c3cc93f71afe0c1c3d48aa30cfe2aec1998bf895470d7c5518ac3066a2ae2551c35f06660ce460047a986be2e245518b870cfe0cdc5c6479981de361c2f2835f06c2096c1758d7f060e1e643278d9b05222f24558847302fe369a3cccd8701de096c1758d7f060e011416f87ab0f521dac3cc811924e605fc6ca83df1b4d0bae6fe8db30bde167c175544b81fe36246c1944b05e20bcc69792111b71513608c87690faa0dea908c5a3008a48443ec837aa42303bc908541f8ce6507c431544b85e20bcca24cd2f08ce36e2a23cd7f288737f42ba85850d0550fe2cf93f71bfa096ca14c5ef0c1d508626d8424a79b170ca144e5f842a15b416e40ff9cbe03fc1748db885d701141af837b0fb21f4c3b6884b0232183c0bf83370662369c9e68bf881ff397c6c4942119d60bac07f8d2f008a0d7c17180eb281e366c2279430a87b1f64908c76d022d0bae6d985851bfa35fc2f9940f1b36113c32392111a5e0bac6c386cd04d650ee339885f109647e2908d40f1b36113c323921110c619cc36682e51b0d50de3c68216a863045c3b487d52425508672f8d890b3e36ca72fce5f0b4e505e2d08e78a82b0dec3ec878b008e4f9e74b8202a4373a5c76cc0471bb93af61bd921f0c15397e72f82e71d2e011c75e8ed904061e24908c7d724253b661748047281e3b642288f1704e63c2e66982009d7b503c6ad82e91aee191c22780471ae209cc100878710a6486c1728d429d2f088c2f24e5f85ce33fc6a480430bca088c74b825b04021e144258e5f1bee0a0c6fe8e331cf217bc74ec60f0da20f947364e5f8bca088c021940f1cbe3a5c12d82010f0e214c3c4876b0f0220148fd80f103e208dc14888771cb23a742298647242219cc212850907be39b274ece7f05da0a1a74bc5e504460d849fb8df704ba0a4457d4e858446080a6fec35f06c237b26eeccd3040534d6322867099b311441bd4cd3a83e1e22666c2911bed32fe13f8200997317cc90e4c9b8102136c1e44749a46e182a2f2c74907c63c2c64d8cb919a6166c2f28d3519b233341008cbf0f0a212ca2185f30be237f46e98e84999b334c1188cb8997f334c66c8f0b193632e42cd82010f0a212ca21863b0be617c43068d0907560e9c36187490bca0d841ea83e1197e3aac75880630d96087c76185730afe120c3414cbf8f0a212c3c4875f0f021f6c3a483e107aa3c2c64d8cb919a6166c6668cbf01fa17c49f34cd99a46179469a8f0b0e92326c65c8cd30b3650c438e81d30e160704321823104021e243af83d507c20ffc75e8efd0102027405080d501ae05f466c8d71029632ae2b184128e9332e42f294150e92096c6558ddd04ba33d26eec27119711d2664d8cb919a6166c10294151972334c2cd85e51a6a1e144258e9707463a74a2187491bb950562f29415282e4f6c6594e978f0a212c74b541799a6179469a943aa82b505464d8cb919a6166ca0b94212857))) (q (q (ReplayFast.packedGroup 6 0x2843ae87610ed22144089921d087e337c78a4d3f87be348401e854b0a920dcc0d28ed324aa38ac077854d06ce35fc1e980271a7e10da6bfc36707be348401e854b0a920dcc0d28ed324aa38ac0778585252234fe21f943d24ed0f7e2a5854906e6069476992551c5603bc78783df07ba3bec73b84630b3e0114557d43d06f506960d283d91a4121d62a3854915be31942818c6a834b35dc78780971b6209fc43a828b07ae391c78780970e221c240e181cb1df61bac0d286d103022aba43acd3f1ade049401f8f0f04fe16846bb8e0b00fe17cc43a87590ec21d7c8fd88510f12090c30582b7040135de2a4854d19f702542fe83d290eb00fc787827f1bce33ec1b685470a9221d421f8449089e3bec78a86e30a7521d603f85f3007e09fc2d092770fa21f648fd878b10ea090a69fcf0f1a7e33ec5a5c03d01e20db42288b4b24ed34fe3ad85470a9205dc0be817b1df6391c6bb8f150dc614ec23f8d3e9aef05f477d803d01e2114c6bb4d3f9a7e3b9a6bbc3db286239da251c0f109430114a1843ef894612841f783ed0371359e6728ed29ab7152c2a683af0732019466b4d4f8e82015c1cc4d4990da1a8a69fc49f1a7d350e2a58549199934fe74d8d3b8a9615242a68397073215f400f83d29a5f011c7854d298a961534773849f072e3a6a68ec11725ae19ca684cccd093133ee1ea8e7698ef152c2a485010a1e2b823adc9050eb52d2e9358112920b1c6c384864292071a9495985509203119c2288f1519be3b4a3adc1d50a8e152c0e18cfb0eb631dc612890114f202cc07481551dce133463e49018a960b2c5b0475b84b61c6c0ea854b038615242a68d1d1a120b3415d8b4b1436240c4838901120a2c6c05980e923fa0a9c124824b1a42052494f93c107a635bc74d80eb1d7600f41c48081013a1d1e3ad87469a13152c68e8d0903aa070c52b80b301d205547738d23899a309a68ec2cf05a22cfa684c5470a96308c1668b5e99f7152c67d8d09175d33ee67d8d099e1e09cc6d84cfb8a962e4c1668b0699f303542094cf58256055a675c101087933962a5854919a5325664a8d2099bf19549484cd3820210da666c37524a93296683929f19e5325e0328398992b152c2a683a31a0e0ec41cc8065193d301e56f8ad98a022b62600c6bf02e60c8a5efc5f11797167c75e4bc98a7e142c335922925661a7a5e2c34321792e3623b838097131ce491d4b7d81de192408b926105bd2ae602e8216956b17141104ab184fe219a3dfc56f084909ee13d87be92b31da43ae4923a4164862448c78b243121d615a82008fef1acc27947bf82f6482c10247ab85120a3419f82588f530fac304479181020272326c153028a075a325c16909f5182604085f1078d085610a820086ab49b490c433b8cfa1b9a16cc0810be247d41e3423d81f20b7c11e820485af085c16987a30f210a5e951837a8477088c10042158fee1e0a042c0470b4e0dea041c0850106066c2d38047087e5052106c73106c61d9c34f420b84e60812042c083033603fc6a48043010a505c9f340859c2e35240778043087e49b2041c19b01fe179404180851c2e33fc6a482fb008603bc6fb823b1cca082c10a8291041908f63d28780842b17941128155196508361068781040615a42b282dd0f1e0852106c78d0f4a397a105c19b041633fc07f8e17047a0b642f282fb1bee07c432484651cda083412d88670f0247ec43b83df1cb108362d285e503e20d8473c82690be6219c4918781107e083457d423d8bca33fc17d8ccc841733fc32680ff1c2e179467f835505f637dc077832703e20d7c1b08bc917a20bcc16b820a847733fc17d8df701fe385c6a480ef064e17940f883610c12192c1aa864d17a20bcc105ce7f0416096c1a5834d10ce39e455a8bdf0f02076c36587a5052d082e2d2836112b20d7c5e480430bca2df419d823d0476082a326c2fb0f5237da19dc0430b4a0cec101435585f637dc2f2836106a9192e6a4845f05b1182632482d985e639fa042c083033603fc0428ce505b221d2105c1f104160834938435585222f1216cc46705e634a2042c2d9010a34fc23382f31c5d021616c808508c61822185d2ff0405021616c830b0c96119c1aa846708ba03bc18585a7008e0d9c2f281f11d2e080c3c082f31de2055466f80590e8202141ef8ec28c9717946b382f31aee088c22d8d61089e356c2d380470bca080c32587810ad616c42de87db1a9e12a41cb839d07d6008421b84d909ca355404283ca8c97169c02383670bca07c432482030f0220fc2fb83df1aa9182623082f31aed0d561798f0486170bec69d846705e6384216cc2fb05b234ec17d8df301de169c02385e506160bcc70886491d0a0cee1af87890f0e1dac42981191bc619ca185c5a7008e1efa17dc28327ed0b662f2836104460a4458c429785be0c2c0c49363111505e607c8178852b169c0238204848309a411fc5a7041f011c3d541798c9e1092041c19b010638cc67d80470b4e4f9c3c487d71c9221fc72480470b4e350c9f38785109611442338e3d1c9e19540bc8df527ee37f412d85ef0aea2b0a0bccd431c92011c2d393e70f0247ec2f281f104d205e471d829110ed05e623183df1c85020e0cd80ff038207240bc8cff19f233940cf80470b4e08fc10287810f121e1c3c2878b0ed6212c17c82411a46) (ReplayFast.packedGroup 6 0x354a364c5970baa357c323844b1396354c2db86c89397152c2a683970b621b2600985f11ae917562a58549026311ac6d84101803647a200acad3002a040436485d5029a0f7c008813107be14f426d83b3074e20ee6628d871d1914f62a3854b0a9232142608c72826314f42a48c991dea3b2c26d89e51a6a04c22eac01515a6040436483df002220ec4e58cd70b2e1a6c7658647087e00442ea80131a6b17c47764cd78a8e152c2a48ef51dba136c62cc4cd098a31c24e5c5470a9615244e58ef51dba110462c49cb80221c4438485490d363b2c22584db0dca378c776483b8a8e152c24284d68d9300443648751829a3aba364c3b3074e1b166618d871d1116d62a5854d0b7216dc6e8929f1d1104060a681008027136c1b58c9b0fea1d44405877d002610922d9c54b0a9a16e42db8dcb253e395a098c44b09b6191c2cb836b19361fd43a8885310161df4337841f084a16cc2da85b70d8a1b24098932e8b0b0dac57080f90b0904060808149002239a41d98cb682032b4c00a80110b32010466b837b0fb21e2c4e581010d3634d46d28227107534d60088ceb02920eac6654ceb8a9615346ed929f1d21272e4e5801098b3136c63084c318b1335e23084551de92d2e2a5854d1be24a7c75241018202272e1d68ef4883b152c2a48cea820301042cc85470a9211841bd87d510a604042488c6318d2140433a410188c216642a58549020234d421e401595a6004400a841d1ce2272c76781a5075a3b8a4e5cad3002a107420a84910022335c738441d8022121477183b3074e33446c38e94802b005401f8daa802b3c246728ecf0c8e004469485971d6a02041b5854b0a923c042f8814d1dc6111434d8c5f18c6272c20e849f0efe2d2c00a4d298a9615342dc85b71a43378494f8e9499af052c1d88cd09697348474a4ad395a600445a58cd71201348602b854b0a9a0e6266bc5ad27c52d2e66f8d6b1ab2357c5a58d750b2a17c464d87db1092485a569c01115a635ac6ac8cd7010210fc69488051a66166c01f8d210f121d7c3eb80a106f606046a68d4708ee0bb46af8ae11a8134a63c08d331a43166c01f820499af2b4c5a5c2711a652b8626d817895a7123c480c09707d11dde34e886d10851d2e26d8ad3070a2b822c2c80b0e95120695986a2871f20543bb41a588de33920cec6490ce500460d28ebb1e1e17c41c78e7700223bec2408ed309b611242c2819d1e2a191c212800f000a0f243adc7ef10fd06762408ed300223bec0d28ebb09b60e3c73b84491e1e16140bc8e2b033a0bbc6b745858be2202440587f30faa0f24001887e833b0e3c73b80111df6120476984491e1e0114078819c8903004477d8f0f071e39dc2a5854906ea495471585851ade011423180ef033b50f443f4011833a004476984751a4235ba008c1a51d762d2c00889010fa20674787838f1cee167c2f8836b0eb6335c6b78481091a3c54323883f0b6234a266bcb4b001e000c48087d90eda500c0ce4b4b833a07440e18b4b1ade34847698d4f08fe3b9c66b81569a9f24043ec876d071e39dc5a58d6f008a067421f8d211b06125a690c38f1cee011448087d90eda067421f854b0a920dd492a8e091c55335e6dc875a9697069475d8f0f0be20e3c73b89010fa21f6c1e4819d0b3e0dac3ad847509023b4c773841d0836127c6a78e9b000e00ec41f8cd70b62019492f4901833a10fc787838f1cee21fc0228d5b1ade1204773419d9e1e069475d838f1cee17c43ad85470a920f9469080810082359c29d8177169624046b78ce5033a3b4c72384170502481c1e44b4b8a8e15246b3853b02ee0e3c73b83e51a4201040d28ebb01023c3c2a5887f0fb21db43b080a10502391c0ce8d6f1696044c76980eb086d359e1c78e7707ca348402081a51d763c3c2cf85f10d86363c3718f151ace21fc3e9884b04f2183a6b3c467089e359c6b74d8f8d860e3c73b8041034a3aec0408f0f0b3e17c43ad87110e12391c373828119be183c7698849109e1f6c3eb83c9082e21fa1c7c3e11b7e0e3c7698d8f1e2a3c3c0d28ebb0e221c242a48efb0dca112c26d8de38d9631926dfcd8f1e2a0e3c7698647034a3aec21f8dbf08fa12146f18efb1ade1fd426d80f1272536fe1c78ed31b1e3c5478781a51d761d6c38887090a8e15247738dbf09163bec37284db0d96322c2618c869bc70e3c76981a51d763c3c2f8847d1df6326c1f18d209b7f0e3c769875b03a2070c77381571b73127c6c38e9a8f4f17c426d83c2871f3c3c6c78f150b3a0dbc0d28ebb0be20dac3ad81d10a96070c2a4925507be38ac6b781f50c9203bc6dc843f08e211ac77d8157244a361c42e88631d361f6c41f876b071e1e9c08b4db98a9615246d8c4372522006c2bb91e89b1f363c7698dad88ee337a6c7cd8f1dce366e24192b89b1f16b43ad81d1038612e424f8e9b1b0e4f940ab4d878a96153464b4d7f8e9a1f526adcd5b1afd353e2a6854b0eb6127c74d929f1bca07c40d28ebb06d6353a6c1c46928663b4a3aec0a10eba1da408d4585825633921efc47919c906962a585490a9a069476983df1ade339423c810108de39dc21e8ee70afe16141e9801f24be35fe1d08e9a997309b465c4d3f8b0a10f21efcf0f07be348401e8d771c1601fc2a5854906e6069476992551c5603bc13685f31a7e39dc1ed8efb02fa)) (q (ReplayFast.packedGroup 6 0x22c04391fc9c23155c9c483f69c1f46d48e684db238538360f293949c1716042bc85e29c1314dc294843a9c0b171c1cd4dfd8e3a1c542a5813d096a37de03481d69beb1184233905a9be716e410b4755844a1d5403a4de38a9a032c0eb4dc78a061552652c4c3194936fe41388088c5718ac2c84db9818236c630b83f693cb18242f883eb13ca182a6cdc08b04ad363e383870f0dc9360e0f591f7278215249bc4d6f888e117c22e8e8319be398a6adc15f19e512ee25d91df26ca154a686c1dd030d33ce0ee818899d3076c9a44ca58e5e4e823a5cec71aee384a16ec64905b904062d981c30396174c0808ce91b5a33cc6528d171d96001c08783e10342174c0038ee302fa152c2a4854d07aa1d2c7574cf387c633a2675c0f1284133a608086c90b65335e5a984c316a932562a585490caa10f24e5c0432416080a21bc0f127e5040621b8d9b0b66335c6c6859b192a040402189cb1cc603c49f84c958ba617840a58c94980f301c56d4cd7886e366c1188d8c8bab16cc66b85d30baa001c1f18cf28bab16cc2ea8cd68f7f136c3df8c9a8bab17546eb8101194a376c0988ce9090611f46f88de10b2e191c1f18cf307aa37446f580138be2004a674cca52572376a2eacca51bb616cc2ea8cd78746372a652c3a70b6531762848ae2820304042d98c5d19330e8c64ac3ab196d31762d983a3087e317466f81011cc6111c0aa8e6898bb040421f85b3086e372c74184531cc64a442bf83ab252632da21bc3a30b650406080843f0aee4a442d683e1086d040621f8381087e16cc2a58549020210fc1d58cc5088e4ae46654437886e3c242298ece886f11942268edc8203040421b47e38fc61e22569c46508b23bd22d9c5b30a96153456945b398ba32542e985b30bc205341d98cea8b6716cc21f8ca5257233aa2d9cc5d192a08cc2d980392411272e2368cde8b6703c407789cb1932197c2d94ca5887e117c2238ce898bb361c6c985d3194a03540718c5d04e200243c4875f000e00f490187911d2a0f5c7444ca58a8e1534209871b0e122ed62e98642969708143c4876b0221272e2a5854901d603c421e8c988ed306649b945b38a96153465241318b6e16e42e9876919d6055464a89cb0b6e16e46868b4b0ed233ac66b85b30aca152c2a48037176a48d43c4876b1ab604c464c4d5b81e2114c08b4d2980420882686ccd70b6616dc2dc87691b3633aa674cb4b19be326266bc5b70b721da467583b102aa32524e5c14d0bc11da62db85b90ed22d2c34d85d319d2272c2f08bb5025605245ac82331929272e2db85b9097216c408781d1038634340ab47698b6e16e43b48c9919be11dc66b476999d216dc2dc85650b620bd45da89cb008603c408b87690f0e080c1198c951a1b361c9498dcc99ef0bd42494ce98b6e16e421f8cf71696337c6748c99088616ca67bc5b70b72174c222845708be32646948ce50bc133a621f85b70b72174c66f8c99088e11040038d2907ce317266bc3ad0b65329670e929f1b8532662a5854d1bae4a7c7464c958a96153465e929f195d32262a3854916122c2c2818a8c98e708cc6e34c5d8a9615346524bb58a96153466b484f811609523a8c49f18e51d1664a8d028bc300440038ce90bc20f8c6a646c9874e0e8c73445b599ee35dc68644739d82136c76b40158b6a2bda003c007002a34ca1edc47319bd001e3648015000e00446bb8d8107b636ac3a283d51b191d162f9826d00fe16541b380410e8a36f41d68da5034a367c22492770fa21f643e988050ec2212c17780a10c1e3614284817887b70f6c6c68751075a36923c1c6cb0cdd1d461d183b11a76052c65e474586ce118465c921f24ed1b2600880071aea34ec75083ab074e33740a58eec8bc332641d18d528b6b32242818c8e891709fc1338e0e802b00440048785109609c42cd80071aee122c69e80151ae9122e6bb809705121c6c3848643002200243c2884b0f121f5c3af8271007e166c1eb85b51e02383c6f380d719ba0f540a5848b1dda11541bd45b58a8e152431d92170c1a2ee45da85f30a02381a245ce7d1bf600562f99216800f004400a86c9000e00fc13880090f121d7c2458ec10102027406b8cdd07c2052c73e83ad1dd9122e00881ef0b3600fc13880090f061d14118863b091616d46ad8ec70bc21a6c3a8448b8be202046728d6f087e122c2468d8288371e2c004c03f0b3609c4a154007802a1b2442780110e361c24321804119ca36dc00383e11cc5001e1f085950082002400180070a9639742d985f10c7609e490b88490fb620fc1e4864708361064741848d18b9213e6db80110e361c243218d990be216542a3854d04f2485c427875f19f21e426c1c36b0f021e243eb837b1cc63a0c2d98647107d35be2a385490f121e143af884b0142183c6b3c1770d8614ea6adc48d0022339475487890fae356c661804b1ace4ce472e4d6786da49dc221814b1d5d356e1f083b11cb9353e2dc8059045a085a6a3c59b246534d62cd820099cb11d46724cd78b7216dc569cd7d253e364a364c0150d920f846a683a300211b26364801493cb18dc20946c98022354c6c38ca307c20ec46a6401580222b4c00a8d6b1ab21b246a689e51aa632666c383b1194527961d18d4c9397152c2a685b90b6e34e494f8d528d9335e400886c91aca0ecc1d38ca31b0e) (ReplayFast.packedGroup 6 0x1ac11054178762429a9f8d20f00c24ebc17985af081a0b1c161941716862a541f1837d07c23a6c59e863b0a1a433a9f7c2f30b5d483e9d7907da7e2483a83bc5731e160fec7a2cf4527de098c83e83ab20ed4fc616382c9058628527e6d07f04c23f3299fc0cd267d3d167a982631e893ef613c82631f794eae1b187670d4549de3468bc89f173e7c7c58f80a447071c9d582a09f273e4c7d683a31f1112b603684ad073937f6a228a5d055a290a1cfcdfd24460e7a929c2bf05562f52907d277241e28821cfc6330e3a1c6c1cf9253003e4fc26fec6331bf9488e319871d0e3612b4702801f019e488aa0fd0371bea417aa0bc1e7016218d29d7d3af283e505a835d0c7045641aaa0fcb0d17320b2c1598a35170217ac3198ba1161a1c545df814102aa01dc70285df096a42bc1c28baea82f4ebc5cc85eb00c20bcc9d78b0d059628d42d781eb07c618d2919d0d1246642c2a0ac22920e5500e0c780baa7f7487c43f53f180da488e9959223054137f67028397003e033c6fe932b062a0a828f7d1ef042d4f9e9f393f11e920e847a553f187520ebc84d526383c6498a1fdc3fb00de0e6a9f7d0d11dfa3d4a9f3cf4d21420e9485553dd870a4b9425388110fcd4f469c982cd171e0e145c95393a7262c0a9dfd2e526674ccc2ac53af80c217ac9d753b7806e3d229d7c2f3275e16ba438c7eb10e14ebe38e870f0e361c1c9358afb019207ac1f18635028239fc0eb925527570c54048932aa72b0c5412b5393870a2c1a0d4c4d503514de65c182cd15f94dc60f18de2a6a707746f15349839a478c99fc08b05414cbe1c284a695f74cbc15d82cd15f54cbe58082b716f54c5e0f184cd24c54c2e2ef8b0c8c6b18d4978c1cd01d14b861d583b122e14afe9679249a4921f3a931c73726a61f3a922cb9b059a2c3a905c6af25013c3e78782bd057628aa787cb7b05a2289a14fc1050879018614f80612489378e266848189021562030c0610b52425c13b8de3173216a484b8f0f0cfa2f02787c70f0d860cdc787920b155949863af87909bc7018493085a9212e09dc33e92708c6b15d42b9871d245203a46f180c90c6949862d490970da2433430086c304ee16a42d690a50aea15cc930926b07ca10341eb8405216e18d40649263245e42bc1d08155218d498e7e580811ea200ec3c887590ec203a43ed87d903ce0f246f284d9087e14ea030c70f0e0e1b9c03092be9a9320e42a840ab8d1a1a8a051c68d1a91027e0518003013d018613b92e117823c3c3668b99161a15e42bb871d0e1e1c6c19b82cb05662ab451a8b812732059c0f380c91e16075c190907302060b9c114819f1eaa02ac0309262a5c309dc93886cd0bd6434a96bc2e7033d4afe2f59096a51f4a3c909529780ca4a2293bc2c505822d12938cb11059a2e7284ac3e5212949ae9308a2b059a2832930c2cf05a22c0292fd2b30ab1496e0f380b101d1495606482a0a48b0a7c2f590d0a47720dc42b863ca46b2dcc1638b46a4670e8c8534aff96022c441968afea45306ec0e380e8a437079c0cf521780ca0e6a905c16705d20c82904c3fb1c093bf61d590b0853f0a7c77e8fc19f8209dc13a8fcc9f833f0413c90989be7353c6f98f7900ba452485ec3fb245d3c2e2ba85731e153bf62ba870f0e0e0f941ec86eb1dfa09dc12f907f0116095414e907104563b9c85e8b7506722a7285ec2c70f293bf638787070dd6425484c863b04c641d40458d9b04aa0a74831822b1dce2dd454e8509262e2d9a3cacb4906722a5214fc29f067608ac838863b1df90cee58685d9161d0a7e38787070f2a0cec2ba870f0e361c1c14f8235217a18ec5e08f0f0d9a0c7c73f82e91ea942f62b992931ea50a7e85e85750ae62c3431d8fcd24123d4c06b8a0d080a18d414f80e903ce480a904c5732525481e00780a0a3eb079c0744795a17a15cc84c8fc10c762c3411a8f4726160a3c14e90750be638ac3ca9400a17b1c3c38383e50dd642f48fa92070c762c345e0822b0da241b2903d07104563b9c901cb11151a0cdc58051f5a132418c31d822b161942f6387870707ca1bac1f185d30aea42f48fa831f05d216ba8facf0f0bba3b9c5888aff06622a3285ec70f0e0e1c6c84c863b161a08d473f8f469e2b0b2c5cc4f0f97822e2c1968b989e170a7410f801f04a90c7e387831f06420a7404882549e0b1c3c383833a9dfb177c5df4efb8aee15cc110802105c53b9e05892bf168a28541648b008eab00e43aa458583ea161211ec64f0479248e01f892286ab00fc1aa4ed38cba4dc275ec26d24b512ee27f84ba8f0716743c14cd9808a336213dc03f04f52f263928bc89d77140494b4d7b808635ea74dd3ad27553a160ee93b69cff4f6c9224dc783ba371a6adc5031ab532fe01f8cbe9cef010c1014ceb889a33aa5c4c35f17112ac60f78ab09cdb01041bd4e658b3e03f272fc503275d393e1a2933e9c9314d49784e478a0e4b82721c53f245138ae1368e2a9adf10fc6b74d478072351a5c6c5ad171938f626993d0861b0cc4186446f88de4fba71dc6b5277d38be0ee93449bcb0d9c93b487783e621da433c1ef10cd1f3e39b87ce88f711ec9ee45d58baa3792495c92b055a0acc473492b91ea0aac495420f8b4e118c1074e2b80fe17cc1214e258b524ada70bc5bf0b821c825e4c4c9179130061238c009c27)))) (q (q (q (ReplayFast.packedGroup 6 0x3d7611882231eb92aae19b8aaaa0df177c1dc4fd7846a08a4117906e9f7b3f5c7de4b7f972e0ae45bf47478e8e028291dc72f0ab1289e5bd82ad0557289c15f82ab1479289e51582b3144d0ab65bd8a0d141e0ab450a4b7ba4760b0416582b516f548ee9f482c5055e2c5a911c22f201547c609984a4a3cf4cfc99551a5a49a33ca883c7290a161552877c1bb09ed42f699683f69ff7143c19b92be9b1f1cb42ec84c50c7a363c9724fd3a11a0e8c8454fa1a14a08bc7c24f8b8e6e4bb43e74f5f8e661562773c5d91dcd3cae26a852d0ac52e060db83f695f749f47c546358c6a494c57d8b9905662e02787c3b10756426a030c57b00c13b9e2668ee69e17011c1bd4ddd808e10fc6ee4ee78e6648ec2ac487190e20ee2742c5bd072139260b9816b08751d5602c8754842b08543f54df38f1a1faa6f3d1fb1c553706a1b87809b1f1f0c42d4d5b9ff650847f44baf899619ac3524ba78a564b325d0cffb1e560eac7f74b958e5e2ae25c5cfab23260e948d74aff82664f7255cc1e1099a1564556d1e701b11fae2de8ab8873f1ebc18143899072200c2a8855909fa06b497d415b83b60cdc445406182b601841c48223286201841c4822f0462056c78a839f17320acc5c08633019210345dc87eb2639240e40f87c68fd71cdc0f18ba103d601dc7028903155a2eba1cfc22f04620b341cf8afb0c662e3c064840d172e1ccc30981eb00ee381448193d11726130497287e70fd61fec41b83f7035a15621cfc39f15f50e260ad8f1500c218d431980c9071209cc5868b030c764c74038840d16162c040f1873303d642f44818b07155b13049df49038af215dc38e871b0e2a04e46c184b5096e1344082843a8cf714dc97e4635a4a62bec586438982b63c54030863301920e247eb827124d63c2c9118635073e2d4438e90bd01ce3fbc1c2884716c118d69358fd71e1609c406482c7263a18cc59d922301921c7485e80e71fde0e144238b3e8b270f541f084f887132bfc78a815b00c20e241cf863301921c7438d81eb081a42f458585931e16488c0eb8847160e4e4c26081432349164e387871b0e0e39fc92a439f81924c721c4c633161a032414780d50b260e24556803f04021e043c4878d0ebe0274005931d12060e7c6f9821722ca16f494b9148871318cc581828f01aa164c0bb81e70c0218d433d90bd1e163fbc7e983890b7a085c3c68dc095ff3c54064815b0e1e1c6c383823724aa39fc98e4aad9fbe240e782920287f700fc1fd8de68cf71c3c9cc8fdf1e0a2bfa300c03f013e0fee9fc8200873f441478590e0863f057c9ba938a82b73c54206815a85fb0bf47d08f9107423e1a17ec2fd22e20ea48c442fd874a0ebc8d2415b80c23c540ad925303160bf412e827303d603242bc871d0e36029c056831f040e47c218fc0e30ae60f8c18f8f5f073e43a41d290ee863f15cc78583fb1ec2441c1d2910885fb0974139826f220a3c2c870822305fa2db454e83e50e1e1c1c37591610a1e2dd217ec2c716862a541f2870f0e0e1bac8b0850f1691056e78a840d02b5062e0588f1482b701846c78231012e3c540ad818b17322ee415981e30e6e2e0418f832705fa0d8c55687cb0ee61804674834317151806387870709fa1434372867b174d0c7e38787070dce1bac331867b09fa2e9c5df84c92792390a0c5c2cd15f62e5c0c5832705fa2a940ee8afb0e66032404b85790e3a1c3c38d8707014e02b47248b910a1a155c41981eb23c61dc40eb815919e5062e399870f0e0e1b9c37586630cf613f45c892450992240a0adc0611b1e088c78a815b17322ee45e082b303c61cdc5c0818b064e0d8c3e5883905fa38bc55642fd8ae63c3a0c5c73703c62f0404b870f01622ab419b850f06c61f243e587b10ee633a47428b8b0362056419082d505fa2e120adc22f044608c404b85930c260b3457d8b97173a18cc3998b8f01622a9471781dd106220cc41b87fb0ee2215c31e8601063e0c9c0c58e851ab6010c0d9815b040a0fd45c3d21507910c7e3098afb0c662e3c3998e2f106e215c31e850f172a0cc43668b8707ca15d477385a905d20c7c87e4ee781c63ea25cace2f10661dc441887fb012e1c3c3098e851ab606cc0ac8b9507ea0eec1f284f89b1f2c3457d8b010e6a3c542b98ee7064e0bcc7878a8d03b60d8c3e588391b1e10345854d8f8aae38bc27e8d8f16213c3e06481e7014a063c1a08f0f26553b9e7739249161537ce31d8df2a493103478a4ee7961a3c147739248a4e30b549bd5249951a2c049389203249238baa18c2731fae09c47858fd2a8430e8c7f7526b84de497613982711fbd3c3e387871b0e0e1c54a10925c8317143c717924d031537f6233823e946b37f47878b0d146a0ad45c04f15a0fa49ac5868f151469505e1cd80cf054147c691191f0a46b4344a0b8f529f9b48d415f82c318693ef67de8fcc80c317ac03054038112500aa15d20f214d4ebea158e9b074648cc907c2791f8501869d78061217a483c071942b1d3605541d38a72a8573f14a14c279216137f66fe82c905620b0c50740618bd601829f8cc3517e230bc9f7c68d26931cbc6f15253a4a60b1c15882c3162d41de0b9832480c34ebc9f89253241e03249d780610af21c7438d907724464fbc0f5863503ae01449a45253a4a62d141568b1e9e873d0c1158f50a843) (ReplayFast.packedGroup 6 0xb344a84f9b8b3e16648684f7f8b3616842d391929e6f3dfc7998f37089e3d027bfcf7f08ce11447cd4f7f9f12114c7bf50c388a2430aa3fc85321bf191c3394f57a1be3ddc7a382271ead437e86f9097045a418a86fc2250466437a84fd09f2002114c854547d81660182a3dc2f502ad51e661782b717a551de59a832b153951d65b682bb163951ce9af84d68cef19f433b4f058e1e1c1c3738f050cef19dc3114b6396c613142668b5e9fab09a47ea52ff84fe4bfaa38cfc3074a3f12a37c0431e6551b62cf9258a8d70ec489f54698cfa16ba826d04d089e40d2686c15f0a0634325fbc68b17ed0bfe34682fe87f7099c1fd4abda8d20cb419b8abca8d330241958af2a8cf091c1a38286a8cb1aa40af850909c1511e123833f050d497e1a6870f0e0e1b9ca23867724fd3036059828c9583303419683371581303657c832b18192e6621584d11731329639784c324be3292a31c9ff14c151861d28fe4a8bf4cec3dd88391c5d517630f8e2ea52b19ac264850b2529516e25b89a097db0d34146496f92de187c5f65459825a069a4ffc9ff14020cc4526543d8e6250f25f3cbe7150527fe196833713fd47768eb855b23b92f6e15e8bda86470cfc1914ac98a022b22a2bc1e30ab151560b383450641514e19386ea955b2ab42ab51098e1e4424a23862289031cbc34584c30901514628e86e4a89f0cdca25c68d26f14d063878707069a4d02a23c34d1e093a1602e8e84a88b07849a453718e624dc29f7c1e127dd510e1d291a697cf2f9c15c8c30a87f148421e84968533030c14c543d8e4a30ca9e4c03f27914b3628792cca5af059c96b8320a8770d2c1465333a6660eda9f8c047008640ca9d6c73106c52fee5658bfb066230ca9d5c67f0dd12fa615d8be8a7331cbc3988c2ea6f31cc49d552f1999a125292dd25b075a0ecc7b5525ba27a0ebc7bb51afa2b244e41d88f728bf317e412c51138b8e0e5a616c1bd25e12ff661b8acd06622ff2568cad10a0630b27ced1a1239a0eac7ce5109869a19dc9524fcd92864e627b0c1f90511309e6138fcd13dd309e2668f60983330642628c269f9b13044ee4f61898a27525fbc68d17ed39fe8c891db074646b26c7c5d91f4a31f68d483a523190226024807a810f022404381d680c301841818c7d0c5241f2034c069073531f65138061860601846c78c7d0c523f3418186290e620b1c15f863316a2184c73f8b61098a10345b681e30ab220d441888150ff62e0273fc0771c0a1c540aa938497031a2c1c28b81094d363e181806118fa18a47e6862906060afc163840d01922db492d8a9d06664c5a63ec40f0c690b0e2ef8b4480c310340308c7d0c6e18bc18182c31cfe4de431980c921f23f349fc8b3b168617646c780e32759363e03881eb0e3a184c7738d8f03ba2cfc54a93c3108d39fe63e863706060b0c0f59379019203a492d83e516863f3487c80610c6e18bc1818e7f058618dc309871527f22a5493f85d903ba10ac7738b3d04e614348664e7f8c6218cc03086370c5e0c0c1cb82c316762cfc2ec8385215e09cc8d74c7d881e3d8403b86350c66381438a8c2f18fa2d14030862f02aa39fa7b0c40f060618d45a28fcd185e03242ef925b159a07749f84f459e8a0974139911322120eac7b0543781d2032431a4b6396de13045b14c27897a307a60ccc270996306263ec4b9270a13342608c7ca75f130c09993aea41714fc9058dc6a75f140c0af920ca657007c067932a9ab74ebc1388d5aa863098c83a53f9a7f226a415f8914a7f30b0c16388f8a7130e149c48558a77f07b45d35389a7124c9273fd3bf046a39fa181d3f9060650862078a268cc3174c0554431886219829fcc3030c691d9e0ed833711161d9c5dc53e99c0a12da976c51125d94de631b8634a56714dc0d35251a5661a82922c5d90d4518be2df85e28c5718bc315442b89a210aa5e2c2e106412ee6392866b0d3d2e664a18590972740cc81e83a51e712e3e8f19250970b04cc997494582ce2f123c7c5d9015512be3c782de827b12cc257813d0735250e1ba8371095d197e0fd83750cbe164249ec943128a164249dc93b127a1642181c62906063c545cc8b85081a2ee25c2c1e30e6e18a45df930b1bc61a345c243038c52492492282cd173618cc92282cd171e2e5c2ee830317261a2c26687331bc61a8c0d688730e37200c9734303a48a0b345cb84cd0e6617743148f1503d6032438e871b0272211c9bc868d0156378c43481ab03ba1ebc552830327360594103932aa48b2c2c58081e30e6a18a4922930b099a3d7c41a886d01564de25d8c51b09e52eb65d68bbb09822ec25d6c4cd098a2eb29eed0af074a42929e8d0190446402a9e4c5a104014c2e2ec930aa77f39fc93ec22f218d43e60fc81f724a939fe387871b0e0e49f473f906ba1f241aa9ccd1e5096943e6118822321f11a962618559106a1ec4436933d045602aa215c42b24f11a8635286f30d412dfe5bf8a3296f7132c60d42ad88162e5a155d217246501860308629055a2dec20782aaa72705a40d042ad80c2103c030862905594dde33586d4a6d7077450052e5899a4b929a9c13926ed4cfe09c84d1271d4cb63979352a34b46942a95313818642f609990bca5f71aa40af92ed8daa4c4c0c352e5866a498a966d36b27a942f61c28693217949f67a682311f3d)) (q (ReplayFast.packedGroup 6 0x18c41145678f160a520d2cd1b0ace334438b8e71034a543c11f47178ace334438b804d0eb2103c03d822300c637823acc7172a1a16ac2f385c50446378238bc7171ce21d641ea8eb48eb34a7c68d803f2a1e08043c487850ebe212c04085470a9a027406a841327fa3c0238bc56719a2346c01f950f0b4e08043c487d706f606962a387170a9a10fc0d28f0919be3b3c2288443000e3b8c94b9472834b116c233844f1dc635ac0d28ece8acf159c75a83d52a29159e2b38f090b4a346c1178081007e543c75b45679a3600fca8781ef045e035c2b38e9506d20eac00885a91c0e3ad404095111ce2027469087590e8238a49f28d6a9c0f35dc70383fb253f16847804567845e348401f950f0a96153494f8de12a263ad46bb8e070522159aa8ad5111ce1544e04080d7007e543c04e875f0f1252747804d218a96153402c805b1a4154462a5854d07620e94008950b1d29543e1398f009c5303c40778e28aa1b08c40084e299c52350c76751efa34e113c8cd4dc18c8e10922b3c07f0acd207e0b6810c8acf207c2b3856523de090a40fc20110261e042b591fb0485204e6e0820089d713c427584928de733c406985ce8de31bcc3788417094a138440f88128c630d843188720aa17170c1cb54ff82e253fa046c0490119542609c81e502ad35167228e3508c635129bad3750da94cde36a9337275949b69e9804301de49b2a83c1730d7e0c82a82ced508a239eaa13c5c3284d540e0a58d6caa0316a434153ed9cf64fb466d54ff82da00c29b1d36306c54c8e0b99322a9fb149c27946b78d6e1aec2c854fb8b4a112c36790dea9f31e2c3d654f789a6318261ec5450a8214fc62684cf187953d62e086950b21014e029847923d153ce2308ee0a9e3535c0be87f510521452a77c05123d153b62548e86a9d7535c20dc41b0ff1537665394dd1b45181e2f894db23e6181aa54d4db2952537a639c78b18e553a613e91f8a9af15142a094d6a9bf150429f94dea9cf09a414a54e58a82150c323841ea9c7052c6a54dbf8a82150c323844b29c636fc20f54e38a8214fc365844b0a2502360468030a9c3022c01852a38a82150c2278647254621faa6fc6cb0a2553760a58d30a5474a8c20f54db8a8a15042f883c2a9b3002469554d781020f12a6ac17d29a236fc28a54d382fa1452a68c5410a8603c421054cf878a52a63ed8824a7bb052c7794fe58a7252a22fbc5f1079108ee2d3823a83e707cc2fb4f8b83c63e2a2e7c06f0b9d3d2e7f28feb07463fc2787cf4b1e1e4f722e7c5cf07353d2e7a88f4907463d2aa66c697096953261ba842d25a14e3618b938ca7d718a490094c9054515d62be85750bd13d9e2d293ea9ecb3d9c7b283a11ec531461c28c5095af0e1456b46578cb6195c39054cb8a5e095aa64c0cd04ad531e11187eaa98b4a242e1806900de4802a5fc6530ca21c82a5ec6a90a0a1b4a686c3371a19510e3c892050c114e5e39993b8a663025c04152fd83522c7c51082b91689062e2058533031652f492451138b961c820f4d18b28863e8a0d4c1a905a20aec50741a9962e0af450a4165824a06a2091d36d054e18cc889411d824604741b092d103ae059499841a9831614cc0d494bd00c106a60f48533031606840d4927502ca059c0e391fd25fa52f494182570aea4e5c1f452fd83d214cc0c581a1038e47f4153816502ce005ca5e82570afa08820d4c18b0a6652fc0d484d5024e4bf438381a7038e1034153806300f60dfc179849aa97f0494a5f54c38cba00c49688063054d52fe0c5853303d20684a5e94bea9832d1c51182d116e552fe0b28167038e52fc03091fc855307dc15454bfa506095c2ba838107d152f61a591cb824a069a8ded1bd23b6136c8e554bb882e0e148ce54b986e60dbc1f454b7a31a11348c054b59032200c5c054b38afe178a802d00523294cbe34584c5265d52c62bf80688cf3126c24986790879062e20580b9031552be282866b255152b6032807aa9572d642ec8b56a9530d4437654a78e1e1c0c32154a58cfe14d437654a386a214e409280b9034d52861a686eca93f040400844378b4e046e2288436822b046c0028114a93b08bc3d6549b8be209cca004a93865a2a4aa4cca9516920cc45974bfb865a2bda55ecabd17f5525e5b2910d96e2142454d4f5d8a1a3d723cec79d221950f659082bb168d3e6e2d38f9aa7331cbca1e53258e5a4e62795c1ed1e5532fe31093248f5b168465f442b8d2a10aa1f7c54507dd07d60fa87ac8cfb1c3c38385bf0dce19f42f454958256126aa49c72f0aa930361a68c0ca923038c146548f93b2278c20b89c8a91b08fc8c3548b80ca3812a3ec737168d51e691890e308ba110c8285477838a13daa3ac37b0a26430e41387d2a00b472c228905e9f8f3f1c861900e9f8f113c2339004954f05f45534bdd85660b345ee42679f8e099a92dd47d17da01827ebc34d254908b67eb822d0466089487e4be58b9208723ced47905660b345f245f78bee1e7443b510da8ea2d0a83cd47716893f5680b90fa9f8f3f5483c826d1f8d099e8868ff304ce43228d7d25b235d52260f59487985a055aa42c1e303ba2a528d8c3b1074a46c2636c5df0bba31b2223c44708b247227ebcf5b1e9e089c7d24f5d89fe2a62116d0cd045a41b27a1cfd71eba3d0aa41cb19167a0aec5ab5481856e) (ReplayFast.packedGroup 6 0xf1e3ed83eb078d2166778822310b13bc67e882311f753ba658b8cbf16753b8e313948a92230cfc14648f5922223ac15d88f494f3286c59f82d114f13b2676486349dbf0b145a14ecf9ff627e244dc8f511360ae44754ec99e2a1ba603086e894f330945b082cb14f13ade54482cb186d3ad61668a54985f0b2c6174eab85820b145a34e9d8696069a51bca5f14460afc51b4c0b89ca14ea5fec23121892fee8ac823121252afe5fe8bfb157e0cdc6054bfb86562fea74ac52b092539e632a843a983b3dfc7cd90a70b2a4292543d4c1150e0b3c1668a5e950f2a1c1658c3494e329c45ab82cb183938fe16782d11679388681d845720693806700905708b64182700c45d08ce475a6f0c1f900ca0dc402494e09b430f4c43e4d619ac208ac11890709ac3434411190fe9a2714d424d4cc788ba116c604cc09198e08c47fe82f520e5331e604901905ea4402604c22b0446402c17a90d297bb40dc22f9194979b2f745e882b718392de65bc82b5056629525bccbd1059628fa521ca4320ca08ac8524a438462088c873487d90fa08c411190f090fb42dc115906890b308ac7e547c1911a1f0415a82b314b91f0652182cb17a91e86a1f849a8f2f0a3404582868dd3032415343ef86ba0fbc65f452d83c248ea23dc73925b10b0e2ec82c287cf0c9c1378fc086070c0c321433d8a5a1cec2b1431f8f2e1e8416942fb87f2173a16dc3f907350a06272843a84a71a2c262924484a305741988188848b142418f423d83ba140c932936509c1084e00c8049262103fe07f8a2505a22d2207fc2cd059e298207ec0fd1c4203fc1738d6081ff368407e8e21281e3b2407f8edf089a084c71f817f01e2010c08c876b10c653ec1748ef0842703f41728e2081ff03fc1f08cb281fb3684109823d01fa091407f8cb307ce0a2a122c2511dbe07041098e3f01fa380418385e506be07241b08d6103460912128c2510072052466342519dbe07043858563042638fc07e8e01060e08f412d871306be0bd477886e90c9221642d286cf0f0e302442987c10ce6143419e40fd847a096c1098e3f01fe32cc2f2835f06c2373c7558251007e344c77485a1044607fc3c2884b07ce3b7c36880fc84a30d841af8dcf1d563ba42f8823d04b6084c71f85a1285a081476f87890f0a1d7c425825123f23bc2128c5a101fe32cc1f38d13010237841408d60847b084c71f80ff19660d7c1b0823d04a238046e793f71dd23aac689803f285a0f8476f4251842638fc11e85e506be0d84183829116f108f613e8ee884270bc477482fb047a344c6d08d61008617941af8361243216843c0847b1c02373c12982511d5617bc03e836b04260b6a23dcda1047a344c2f2829110f90bee11e8d131b4235840218ee9243216843c082890bca0d7c1b08dcf05e63aac778836b0be20204109423d9ac2368411e82f31de2219c3c388531dd2192407f8cb3244a0f9c76f423d85f6380412e8da08423118473640ff9dd20ddc1088ef1047a3884a0780ff05de36847648d6104fe0906228823e847b368411e91fb0f020904a738e00847b36841208e0104d2167c02382050f0a212c5e6809706ee020c1088ef10f3209a417b8e3f060e1b4411e92731dbe3b2475584e508f52f361208e011a26368413680410b3e17949a591fb05bb0a4471542418482011c6d0424185ba38fc1b0835f1b9e3aac1088ef10b3e09045e68d131b420a0604082810be2486498087810f121f6c3af83c901421364198847b047a3b225e6c2dd1c7e0d841af8dcf1d564fdc6d0825b285a0f9476f424185ba38fc1b0835f1b9e3aac1bb8d6101de4cc46898281010205ec12042dd84220b6e1798ef0848350140504211842238fc120846705e23582108cda1008e09042278ec9281e388432486630b3e0d9c2f281f10e260d7c3858361064e1b3413e923d0dce1e043c287a5109639947558dd31c0217cc18382db107e08445e642418482380473c8d131bca3a543ec42138f4a07c432480ef107e1d0410982dc9d2b1e2c90c8da09cf34fdc12d823f1b4109061208da09ce7152c9ab4e718afe15dc2f44e59817250ea32cc65905c505b60b6842f09e9394e2248e5298030cfc6004e538b4e39b2551caa30bc938ce33486030da538a635a873b06921baa5e2c72f275d1ae635c8bc485b7192418382da9c0f166c0ff4de38c2e42f26c4d1ef22d50aa60fc82a89ad74d740cf4d1b8c46190a659ccdf19660a1c68d82f10105346e6598cdf012e0a2267fc3f9252d32ce6c48d1b19fe35ac06b8cb31c0e378c1b0835f1b9e396473c85f119be096c2f287ad1b561e0431d878d0fb639cc3f586091ca60fac94b4d6b9ad6381e2f282231b11378e2f28de3056a0acc15b820917e2103c5244de386c20d7c6e78e591cf2346c67f85f119be096c6b582bd1b5636226f0c03d02f602826d5c5a10e921eb26b5cd1b19fe0d841af8dcf1cb2337c12d8e791b121eb401f8d21a4c21e2268dc5e519be362411182fb1c66096c73c85a103fe1e14425836106be373c72c85f11d39337e1b094210c6925663109312873f133439785df041202ac6f1886903560e7a0d2c1a51b551d664ac8116834b06943ac83e31ce133462a5854d2a151d663ac951119a11d662d38047034a543c2a3854d07b2038c2098eb50c6e3c042f8860b10a21e2c11d8de10e2f))) (q (q (ReplayFast.packedGroup 6 0x1bd61c2932109821bd2480c37106e6034c1ff48ef91de0b2c15988a291df227415c88ee84cb102c37989011d7639ac2c5857904ca3f4434184d7206b0dbc1ba901888a70dbc1ba903f22fe114c81a503f86e20dd482b83a3233a114481f5057a38e114482d5019a382461422791d09fa315e41b883750b0204e425b87050e2a17a43214fbb9d7609947358b890b1615e41b7837513c227c434189ef295e19ac0a691d09f370e1420189ba9d77131c26589ee913f4d6c7cd42658e721bac35a802b0b0e39ac9ad8ebb098e3b7c12b8b89081e3e6c8ab8943218a099444f4f9b86e20dd4a394f5d86de0dd48e0918508a2414a132c26504fa443a44fc939113e24a449b81e109753b8e05c83e89d77269475d8edf817252e275dc9930b1615e42c3836f0b020dd449d832922764544488844308a2455c0a590289cd7162c2bc858706de16041b98e6b07d202c405c88bb12760b144d24e6b97120dbc1b984ff07d202c405c88b91272358616289a29203102c379837306ea237c480850b09fe23943fb88dc92031bcc6b0840b11be103c44c81e1098e154c41b876306e20dd4480919d089e11448d682f5207d240620188d70182237c0f0836f06e60e9448080d89ac3102c46f86f3081e22640f084c70aa620c41b7837106e60dd48c2917f22da45dc7358d610806235a6b0c8df0a7e0dc41b9837507da233c47194730e5e1a34386884109e6137446e4cc78e1a51ca5c4c16927012cce1b78371231a3e0c499c3ab22d924461b78371227645141d28f74855f22b449682af12a91bce13a88d88ddf0dc41b986130c2e0ffc4d94275a396267413a80b90b970b14499455d93920b2449941ad86e20dcc05f80c1035909d605888b28497034c377421383ca04940d141ad93661bbc4ad41218242068a0cfc1ad0426067c8f092ca833f06b4125814f033d092e2e5855d242d067e032807b003224440d682131dc61bcc12583611b0e09d40cf8b892995067e032807b00960124588819f08162c2a0cfcb01161e2ccc0e3819e9667478490042758426100c4888d87035a084c771824b00ca01ec599804b009201c41cd85cf0afa2afc9f580bd038e2e242058275058a287c9728a2484eb2d0c50a8b4903c22e5413c827501363aec54a8b410a520682655cedf143d2cce7558a22833f133498b8ffb064e067c5464aa783ca4e6a488c2131666092c0d68cab042618dc032937f157e4b2c94b839b038e06fc0e680cd00f615f42bf85cb003600cc024804b009a21645218d61073e05542598e0512220eb413c900b198e2f7c43e83d307ae4e3c55390cc922301940d6937f04264b2c03d804900964a5c42c8d6104f20134521839f044608c448890188de749a437991fc954b09c411f49fb954a0b2c4fd4ec998360b2c537424b84262ccc1254e0983ca4e4a6d0cda116de132c5aa4da1899a131c5ac4b7b865a4a52599c4030b9d092e0d68cab00ca4dfc55f839b039a172c12581550965092e10981ad19564dfc965929700ca0e6c55f81bf039a49a412392d90e721cf4391807b009a012c02480330036172c2bf824b046e03340e3825b0c6e12a414683271c0a2ccc6b08a43073e2dec21f938f17be36825bdcb7b1c120b2c3e78f8b0f96115441c8a751c5e280a704c4cd098e307a5bdce0905962dec6184e099506132c5374e059c120682599c32705e638145998b4316e22a6c3dcd33b0f72056a702ce0509fa126c7648a95262e2a7a764c50f0a1a2d6a702d4850aae3e2c47b88f3165e2d2430f8a9499574db49bf8c96842706b4109929725824dfa109c1ad042615768f0937e842706b41098d8700ca325c1cd85cf1c0a172c55f82a3038e06fc064836125c6012c02680490036055478a8247027212cc2ae938f195618c45f686c099573c545f6873f051a0bcc29594948abb15fc78a824705c615cc6558bed150e3c5439f868305f20d2c2ae8ec90bb23d7459e82d114313d7626592b49d932d145958a71153a2dd46d8c68d09961d9a655c57f087618c42738caa997f3d74a4b4c098a6a126255fd37f1c0a0a9a488c45d047d13b639084ed17a90f1ea4690c6867b10142e74213a3c206b41b08d8700ca4dfc70282a3054e071c0df80c925c60524024804d073e055442c8a430826062c109843f067a14ac764907d0936091c3318c0905e608fc1e38abf02f60b341678a00878f425c115906284272a1c1098cc714e1084e16682cf099629520d6c1ad12221f0467881ad00ca01ec0248911197e289c14686371b62096c026804910b2358460e82890426373c2f7857d10fa182c90b8081078e21226d8c1ad067e289a65fc403252d2fae5ef8d94922306b44888a2697ab195c21d491180ca06b403d8049122206b4032807b25fa084c2be8403242d2c7e58e82b916850d161a290f48fcf49747e043b7a1a6088c880439f82aa41aa161c68d073d06b6202840f163e01c41c182c3081a1e745f593251efe13342ef81ad076e1f9c3fd8db117aa32fc60a4db1856e36c45e74beb986a0adc5eb42c3881e2c7c0388383162e3e6c59d82c3197e1ffc3f483b7099a3c0258fc40d00e20e0c207879d03c61cdc5f58f9b099a156499988310bb21fec58f8cbf080a2d427cdd43d16e52fae39b81e3059a0acc5f58f7f899a177c9994f0989a249e2780c40d0f393bc62fd831704b1) (ReplayFast.packedGroup 6 0x6122a9c5790b0217a226ec09d0ebe1e2414a43f7807216843a4820087eb0dbc1b885790b0217a457d4389a12608bc7b943878b4e0802157c6190c2e26fc4808966850b0dbc1ba90e3231606ae82c8451238903661ad835d1291030e04c857906ca0dbc2c0837106ea224c4aa835d035626bc06c8285134a14fc88783f711a607742a9825b01861fdc2028fd1055e103c059899b134626a428187331ebe38449c4920d071220c41c389a1025e1fec25b83f50d0a0ef442285e3135a1ab426e8ee70bb246042cf922a8aa724b404c895501b2103c15889a887ef06ac4d7887701b10abe0d589af1fa2268c06c815902be058446989870a720d2440040d9813222fc04c8955115a02fc0d589af06ba0dc41ba87f7055e14e4293853111a6268c4d281d902be15042a984031336443c8808831106e20e43fd87530ec60fdc1fa812f070a268425b8685135a1cbc422920b09ba261c06c809b125a0d1c14640d986de0dd406c83a51fc5154e1f282af8e9e26740d589af0fee02644aa88ad017e0d741b8837503e652e420589a3012e2694201854103c213fc4cd82af221e234c2a9815f234a20c419387fb0ea64d6c1fb812f070a516a3a7c1ab135e22b429a81f32972102c4d18097134a078488782af11a6057c28191a5064e19fc37642af81320aba393c4b928f106ae3a78727134a06ac46984fd0a023c923a7c727134a1ca43a788ad03c2155c4188727134a02644aa87290a7e25941ae87f71c8e21023a7c727134a1ca429f8965013225541ae836f0e9e103c4d48619080a266c8878ee2855f02e4157474f835602c446947278356062c46941ab928626940d581d90e4d06ae0d589ad0e4a25943fb809912aa0d7447c8943134a1d3c380815d01861dec73589a1026625c23a7c545181906ae4a189a5035626841f7c1390e9d06ae1f781ab1c9e26b439287f7013225541ae896511f20dd41b989872646268c2a08843102a4cba1f7ce4f12ca0dd41b989872646268c284815f135a1c9447c809912aa0d743fb8541108a1fb4270930510061c044a189a501861dec73583ef134139ae097874e9c9f250c4d28c0d8802266a4b2c37306ea1aac73549438fee26b439288f9013225541ae837306ea14fc0ee850f221e15544188839108a4f5c73547f78132255430c86211352100c4cd40c38132255405f80c3115a10144cd4285881626a41428727881a22b2142c9650133303404c8e4f135e0a144c388d30fee103405989a5261e517a142cc0d0132393c4d7894313521c9c1ba83732646268c469850920d20a1449686052716221441c840d1c5e2692142c099048e0cfc14250698132393c60689af11a60c9c1988339130e24b4123828581660a1228ec51d03e530363fb8c0d01313fe692d931a9c9f026443b80990fee02bca5c89af128626a439389011336185c0648e4f130e1aac1ac854506de103429b89a5133a131c771c389108a391e47c89ac9287103c04c47f78132103c3fb487786de0dcc058853907d11fde9fc892c8f370dc41ba853f0a8615144dd89b509a643d23a7c37106ea134c25846678e5e13342a8453386de0dc41ba91a922de11248cf43bf877e27bc39989f2877f1cb439789ea859302e4146423d86de0dd4096849283e70dcc1ba87f6830b0614288850f138d061646c850b11bd05967fc80d71f5102661b7837302ca0fa404c870f02ca07cc46988ad0c5241a44d482c9125a184c3838185134a4d044d7809703b2199a0c2c37506e613cc4d1815f03b226a4480899b01821ccc28185571c2220cc3b894b9012e2ab402d818519e6514c4d7418593521ccc28181d91202266c0608aad02be155c4198771030a00dc41887fb26120efc164892d11260a3c1b286a9047a09444c380f1048e1d3c3c4879b27a621dc83d41f386e602640b28629135222b4164892d06de3b8a0b2c8ad013218a438a90e713520b24496890113360a3c1b281650a6614c429588d3135e26744a1809703e642da4a1c51b134614c44d786a90a66234c295899d09fa26a483990ff1c8e26842ad8942a1ff207443d927b0cd626b287ac139096123e63468970813343d420589a506e60dbc04c88ad07d2025c480899b018223e45ca89ac91f301cc47c4f259712268a04cc09921ea14e44d7840b134a22b40f0852913464ef441988610d521ca429b899d135a19ac94a94bd07ca09dca1d892c813313f445683e51e4a035c87a840b134a22b40f088d3220220d43f484fd07ca3c9404c90ff134a443c87a825b0c6e00942bc836f0b0200741b8837306ea23e403d89ad0bd2177c837864315f63e547d5870517be10fca39510f899a26b2880c4fd1c5e154c4d784c70a6a2672792c901133622b487a840b134a0784060802506de00741b888f900f601cc79280d91e461d8c1d088370aa543fe49688ad058223e287ad06911f143c68a9915f089244f2333c90113360a3c85b88d3135222b41b2836f06ea07cc4ce84d50b7704ac24941f38662057435583590e4e185c06085450a22094498a93750ede180c3db87fb1082199c99d93091b7216ec0f950e79202104a85bd447130d41ce4d482c9125a0c9c198898720e3091c142451f8a3e2e22834c9a9059e22b2831c33127a905960ec816511a53f461b983750d6653f275dc5291711240631989009cd7261c35493231345)) (q (ReplayFast.packedGroup 6 0x4bc3bd80bf018223ea484c6170c3223ee4ba8901129123be2239397106a21b43c748e38d1a25fa460c1f306e20dd466342af928e23044f98099058e23bc4f7853f123a20c446083bf13e60abc48f88e310821a140f9844706e20dd448448e3918227cc4a3809911f6251c04c88e313ce1abc4cb86a913ee23044f9858b0af2161c2c082c71ff224f24a3c8c113e6259c15d80c2923f0d5c1ae809912cd247647789ef03e6273447189e709fe23041df8915888e1542471c9151d76238a48ac1f3139a23bc4f78fd113ee0dd41b99323132e1aac1ac88c113e60abc1df853f088e0dc40ee92b1066220c496688410c0a1a14484d47300492306061840f11820b2c48e49078d0a51ca477c40b11dd23ee16888c091df07cc4e6858b0af2382c47d868313ee23bc4f3851f11c6144428d8453888e0dbc1b883751cfe40d4229814b1f2e2ccc1d883a50a6523ee28e89e711df100447789be91e33e0c7c683a31f4923be0f989cd088e0dc41ba83ef13ba0e1420b919b0ab64674283818b11c5234e1b7837301660fa2462c5df288920de223869f0d421a3441b489d81c629ca400c73b1e5507ce40081f2836f20c43fd8835102a06da400c36f06ea19fc0958c08836f4cbc1c281b707e514963978dc6891b0dcc1ba884127ae1aa449641f386de0dd409581f309aa3a5211ec2bd13e907ce11e89f7091a277c0f9891f0bbe149447281dd0901149648f88d3025612344ef868b081205dc4a3834b10024aba204c91f0bbe5114461423d83e61234394823d0a4a1024483891d12121404462889d11e21bd447d80c3120223ba462c447118a24364188550918b241c22387fb1022101447d8b810c2e103c48a458f858a030a204c5250812279c28084470b1615e42c3858101860b344f992bf066a0cb416582b3127a265c46092df12cd10262ef848d0186078c9b8848104a71a344bd423d83e608f446288e3091a236c06185df03c6120211ec1f3088e3fec06141f38256111c2bc836f0b020dd44f789f1047a237c1298025092e0ce40f9890d0bd2177c89482ed22b1094e24689d513e227bc2bc8581121a17a420489eb059e22ec39289810266094c4398819265e10144dd4409921a177c1b88155081222ec0398f9b1f1d10262238409137626042c7895925962582246c4d1091908f64f7812b06de0dd42928537047a1264268866313aa261c2ef890c930f27c439289e10a821aa44c289eb12e2111c34e88731032100c4dd8b85130126164b88955088e23e42ec87768a4b14945c449718d1a26024b2c34126f9257619892c6915b1cbc223869f10cf1a344c248378bb2260a3a7c68d119d1d0605c8e9c8b770e8c34e44478e821d3c456883709720dbc1ba84470b76270a3a7c375097220dc3a7444790ce236c41b84b90b1615e41b98375087e131c4ea81ed0ac6030c39187030e76076c4ee84f313be1a0c4e883370a2219ac22392fa90cf2574456886692bb20dc25c823c90cf219c0c589d48ec31d844b048d3857e030a41bc8d3106e1274613495586ae0d744a1c09912c124b64f09323132523e630b8619137624044b048d3906e14ac456c4bd098a273241bc741106e275420589d9081a224e45b877f85a20af43bf4837906e219e26389c2906f14ac61348018a6e14d447247f78a72237a1a2c58b0af2161c2c088df132624ec0f2812506891dfe04c895c8ec724044ad4761857627aa3a0c4b909191bce4c7932313a1061e0ed815f030d1ab6354872b0da912361b8837521e90e3616288ba83e707cc2c58579071a123434186e30ec112361b7838d214243242cf8375217603e40f9843f091a401c3b18aae871b07cc0128a73004a025c139838c83e70dbc1b983750efe1bcc35690b52176431426d8cf703e51ab617a877f06de0dd4249874111b20bcc3fb817f0d5a44e23fbc02504de455a379c77f06de0dd40bb82f509260bcc37946ad808e169c1b98375229e1ab48a5477f85ea0dbc1ba87411eba1134231917c8ec70dbc022804321411d86849802504ee43223a0c36f06e60dd48198493208e412c82984db089207ca356d157052e2b822a9c4272141137604c895a82f351fc426402582f20fd4012801d00f6154c1fa836f06e2038c7a5417982f20fd401285790b0200741b884dd0d5a109a26ec1790ec20e8c1b984dd0e8246d226ec17900820fd4012801d010201ec06a84dc8ec305e402083f5004a00741b88373233202043b0809d01aa01ea3b0c17906e242ac2d3837523360fd43b087d919b2052481e474187ea00942bc8581003a1ab603d840f0bcd109e85583a3218d0f061b7837106ea36241d191c3089e47521c6c3e51fe50e2e20589f4850b150c2a0842682f31d8c1b7918902f20a141b790a127e210fc1b991750b1615e42d085f1040a1e144258ac282f30dbc85086ad06ea0dbc8be874101f2193c85081ef06e645d41b8916b06ca1d8c9f882050f0220140bc842307160e341e0883e8ec705241fa474186de0d941b8916b06e645d41ba917d214244643b1918b0e820b9c81947418c8e16940f7804310ce03c43c0878b100a108c212838b071a1dfc1e0c3c10e811d8e1b790a105de4fc4819876306de0dd48be80f128391d8e1b786ac8ea7169c697474f86de16ea356c5a1231107ce1b98375138a07cc9c08b8909e6273c0dd87030ac6) (q (ReplayFast.packedGroup 6 0x59c1a48212825f095494240a3805e028a076c58b0af2161c2c0899301da24ec16382b1128503b606182d10ec23fe445d40a386860d34494402f8146062c01740a3805e03b4061840d11320b4420588e0805f00bc07682af025e237c0f9841911b100be09781f3030a2e2401789c713c2141411c402f830a2e2409781f3088e00bc4e285010486030a017c2af025e1c94355858b0af207cc0518683060a111c017802b0b0e19ac285832901320b8c12c912f22220c1c208418589fa0abc09787250d560d640f9844709c609d44e3853f0309138e27e8529055e04bc11c84198652030a208c6d51a922212194c6ab03c62dea121c32d257d08e609782af0cd61aac2c5857903e6028c341836f06e225c44f0854102c208e42709305048627ac20189bb06520fb48b984510717049482243298e4a1aac1ac8447035a210a121c66b0e4a261211cc971088e20840d6c86d177106160c289b31a921f2c422862112b6026419687ce830b111c48084050806256c45989c9272e1864940412f814603b447282430472028c07688e5025e0abc43381f3139e0d6429f872f071627a40b084ff030a20c440e884109c6138419489c1120206b2194c4190bea13fc0c2883510da225c1b2836f06e2188430e83ed12d6026419488ad0cda113c91591708473028c07688e51d7608e21c5c0a301da3aec4724239814603b447282390487062c4f84239814627a42a080ed11ca04bc157886703e6273c1ac872f09fe0614418883d108206b43e687cf013106b60d6896a830b1cbc48a412f86e60dd435386af0c9627a2076c0c3055e028c076818513e20774223872f06b207cc4e7812f0aaa20f43e6832b0f9d06b631086191382100c4fa4185855e028c07681ad030a1cb41c541ad86e60dd435386af176227a20c2c0a301da061420089c0830b028c076838b014603b40c2840d118506162a282af014603b443383590c2e211440180c107de4b9c4ef412f90ce111c1b8837306ea13f4283850d13d227c49c084f30802102c0e2870d0d4e27044fa84b70a8a185c39689df296a2112076c17706b20abc0f9837106e60dd4355872501da13f40c285090a22103420589c504ea22cc4e4938109e610040e281c70e1a26cc0d686ef096e1514422871b138503b607681db018503b62e5879b025e07cc4d9827506620abc39286ab02ba0d6411c895b013218e430986170c36187412187bd01da4bdc3bd424383e604bc4e48099112a0cc415787250d56111c1b2883d110e155436a926720c6271c33285710822212c45982c50c1503b6198815d0eea1ef40c4895d267601fc01e80ed04c2090c9b781168c731c9435583590e021f340ad423986621aac0ae8359088e0dbc1b986210e0221143ba87bd1072062411c8555012e00944e3855b07d1172e09781f308a72404202840312b622cc15e89c8825f0abc39283310d5619ac36a88870f9a056c06140a39fa207cc051840d081604bc1dfc8b313920b44061412f814614c439d81ed0ac6028c09783bf0a62102c1f785071c16114c061832b0b9640fc17b814b1221172e15781f306de0dd48bf918d0bb2523a1dfc3bf01460abc0f985310816382c2e5818b11b2238446d85d9070a14ca2e5c3ef01450efe05183bf080212ee0c588d6877f04bc05182af03e6111c1b7837106e60dd41df89b30a0e14c420589bd1c1617646c78e0f231a052c81f43bf8802028a1a8c417136909d615781f3113904be157812f13c607cc4e280a30a62100470589b90bb214cc1c283ef13a104be20580a3855e111c0518739025e27843978275004a103c45c81e10ab220d443682af13c21cbc0f9844706e20dd4a3987150c8619844bf42759ac2103c45c412f8146030c097840f11761ce415781f3088e0dbc1b8837306ea077c13a83e90fee0b14195802528e61c544c08bb5289509d620781f3138e0f9413a834f1f7509d645d8739088e00ac00e80bb058a00941a688c10dd504be0f983bf04ea111c0f988d90a0604ba13ac53910ee09d445983510b96030a1dfc30503e600ac2c3836f06e613fc1df853907d202e412b84bb069e227a25dc447004a442c8628269239d0efe27f82af0e5e100c35785410e720d6422383bf0e9e235c46784bb0132232c310866689771cbc9678835106221b442080ab0c262ed21dfc4ff088e04be061832b257d028e15781f3088e0efc05189c913d6278c27f89830aa220d443680c30d1a111c95f869f06520cac33189411fca2382051c3bf03e6028c4e289e1088e04bc46e92b110661dc4061850d19d20b1c04b8bed127104be29c80c305a20b1c45c88d31271028e1ac86af014626042a083bf11f20abc4b8884110d2111c3c740a3877e0abc0f98447025e12ec20287630c2e18644d9895709fe02644ba92cf106a18e40514763877e0abc0f987630efe227634689788eff1abc2a08359088e2104418945701851d8e1df812f09761abc2a08359088e13fc2a8883110821a140f9844706e20dd4a3983f587ea227401246679082243225dc6af0a820d6415781f3116613fc453868d0976210441886668977185c30c88b11202228a097c1610d5e15041ac82af03e6111c0f09397106204bc34584bb0ec504be09782ae8ec7210430b86190ec626ca097c5410efe111c9cb883d106207841b8837511de24244208685096e) (ReplayFast.packedGroup 6 0xe8c7bb402585064e3200ec01d004a03640158099005e103c07689ea8057103c157872f013200ac35a80d903e6111c1b88375014651cc38280c309fa0c1c41a886d06861b9c33188368187026435a80f68147111c1fa402b81323f4406c802f055e111c4c988d11322149441a886d0056103c4ca402b805e03644c982af0e5e111c3c7896c804b007443b8098803b00740128099005e14e476f81671251009612d8177013207cc29c8025069e0992012c0d9013200ac2c38413120204bc1c5401d803a22642c780d911be0abc223852d106a21b404c802f11a21ad4397874f03e60dc41ba8025118e51cc1a38705030a1b9a00ec0d903e6111c015801d0146135c012825b017629ca051c0d90146104c48088be814706b41b88375027212dc38687150e0a1a141f281b3018602640db86e7064e028c06c844724c60e320dbc4fd0cc62ed40ed82af0e620364223858b0af2161c2c0869d10e620e4183898112760ccca2541b397da02620d6c37106ea04e425b870d0e0a0264015836f003a0dcc1f486eb069a02ea07bc3430dd503661f780d901ee026428e82af03e60dd42008531081626cc25d89b9137a382c28385d9238d03de06c80990a3a07cc20089b306a226e206cc0990a3a00bc0f980d9081a14c4205948f1c1603dc4c688b31c76157207bc2af0bb214cc1c2889281b3026401782af03e600ac00e80d9070a270c13a898f1c761034298840b126e22dc7148e0b13b2236c05d85d90a0e026c7fb40d986ea0dc4223919b0ab6467404c851d055e07cc205818b1c16467c2ec89c913c6141c4704099805e0abc1b8837306ea03dc0d9809901b226644f8932313d206b44ef8417081627d470585d9070a467a0d6c0d901320fbc4f840d981ee00bc11e81b70a2206b406c823d036e03dc288818b11b906de06c823d01ee0abc335858b0af207cc34181b707de0d1206cc2af088e162c2bc81f30d0603dc335823d0a0a03648ee423d81b203dc157866b0e4a02640d985450b1615e40f98683005e0dc41b98375132625544b8932313c252f48d9887b091a0fb48df40d9813203dc017837306ea0364282892d01b203dc28286c70a220abc3358725036615142c5857903e61a0c01784470816382c0d688e313c6185c2ec8f110eed06b61b983752646147c46840d981b2111c2c5857903e61a0c07b82af0cd606b411e82b1036606dc1f687250a8a0fbc1a286a90daa21ec420868b04a50d160d9802f070a09d61b983750de508f6777855b1e0506de223836f06e20dd46c4855b235906b607b82af0cd61c9404c802f088e0dcc1ba899312e24c8c4f086a90daa06b444040d981b20264017858b0af2161c2c080c3066e0cd446f893b01720d1206cc58b0af207cc34180f7055e19ac1b280f7055e19ac2ad858b0af207cc341836f06e2102c7058e7e8133111c15780f704ea142c183883510da00bc04c81b712d9026622382af01ee09d42858307106a21b40db837506e64c8c22382af01ee09d428583071066218411e872f12fe1aa436a832701b2026419b8335119e249c05c907081b3162c2bc81f30d0608f4157872f04ea03dc223850b060e20cc43094bd0d521b541b288390a9e06cc2a2837106ea03644a48621120e211213ac23d055e111c07b837506e600bc4cc932313d213fc183883510da22b211ec2af01ee19ac433823d081e102211ec447055e03dc1ba8373005e266499189e909fe0c1c41a886d10ce1cbc92289f4836703dc15781b30cd608f44e041b3836609d4480835912c2101420188bb057a27aa1acc275036603dc2c5857903e61a0c157844706de08f42858307106a21b420183591c160f048c5423d920225ac2028403047a230a1c5c02f132a253415e88a886cb111c012827d21950d6615781f3088e0dc41ba94730d0a2ee213ac1b301ee0abc22389c11376142c183883510da09d44ba4349882e06c625281b1253909d622381b78d1a2ee20d9c0f70b1615e40f98683005e0abc223837306ea102c20089bd1c1627044c585d90cd64c8c8ea89b90ab646f207bc1f301ee114c4d940f781ee07cc205840d077d03de0f989cf06e600bc4c6858b0af21a0c1b7834911b20d041c580f722f644dc366917881ef0e2c22382af03e6273c1ba8373005e263499189c5138e140418388310ff6207498281b307e61aa426f80f70a821c9413a83591082187430d883510da22541b283bd0cd219943be880d036e108a1dec2af03e6273c3928275088e16ea1c5c1f3138e0d2446c8447055e273c1ba8373005e263499189c50a020c1c2a0872510621aa413a8359108218844ad80990682185c4e4861d0c3620cc43088950b1615e4341836506e20fb41f88411077a0e2c157872503e622541b286690cca20fc3e8837b1cda00ec55c840f116510461b7837122e644d43669170877b1aa43928045077a1ab4369833517bd0ef63348665251d0d260f9837506e600bc4c69323138a150415789cf0e4a111c4e38501060e20c4354827506b221044198771103a162c2bc868302ee21bc29d834886b30d5c1ae84dc869307cc1ba8373005e263499189c5077a140444a82af06ca0dbc1b8861d07da18848b691ad12b619a43328099107e3434194c7d124250c1e39785508563111c1b991bb0ab646da121c6b5068e4a9211cc68d0d3d0616331869e82cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ac3388d8d19de001c087887909321a4e6a18d848ce31a4c3388d028d270044054843f1e161f643c580090e8919b648285d5002208ac30084fd0e221c24372866d1b6e18ec3658b748cdb175430081d5002208ac2a3854d082602cc05880e3191209cc3368cdc83ab0f8c4828011095e13f40e181cb04560754003817d021e0684349867184e219c2349c4fd0e221c243728db70c761b2c57b41d589fa1c440ea87090a8e152c0e1854d08261b9469380e90c761b2c6c38c7f18ae0e146834671802202a421f8007007e05f4004878913961d7c9034601802212bc2a3854d1b7a08c43388e83120a0f8c696800702fa09c467c86008ce308c4054843f1e161f643c5835904e63c6a336c3b11cf919a65058a050a02281a333c5d90bba2a7a330c599008a0dea32dc649244902d66c38e90815302d405487110e1213f417986ea835b0ec400840b58e121c4427e86e5015302a40d680b510e906b62a3854901da06b427f850515e506b62a4854701da2bb42858ae6816b02a42a38549016a2b6456d40b58a8e1524287850918c102a632d82f3257204940548ad31af2115c6b240a989fa072c0e18125034202c42c880b50152196c172858b069e19842a385490ce219a477a86670a96151c53682c1035919a60bb81150ed6218c334866d244a3bb42a3854b099a19de2628c5a8ce304942a685e11aca4f7c94b8d4d0742354a336c76b10c619c43c185a51b6d19a632286470c924a4470f466798d2318c2808c6e8ccb345c1388da48cc3196c2a386650cc2199c282834b069e2ef2333c6610cb6151c2a4834b17651986332865b0a920d2c1a786608ccb196c2a4866506962e8a332c65b0cca199c1a58baa8ccf0d3c32d46658cb6151c280834b1749198628584ff176d196e27e81cb042516d638887092755122e2da865b1aee122c6db826d1b01196e239827f0c9516d66938cef1a2209a426d85b48c97366426d8d9e8c7336940a68d328c673abc26d8eca8c57007c03d46238936107424846218a96152426d8750895f165c2cd8dbc894f1a4c9bd860b094e193c25787ea8c330fcc00e460b8d2647c22fac2b905962c722f3c5a308c21b2c6bf887e8b971cf49df459180460a3c2c845c78d1613149bc45718a1215c22ddc429096116462c8889b056622aa2c8c023051e0ad444d458f87423fb22c5c3ed02ad01b60368df683cf079c0588537097606822c4c0950bfa09522c3c2070b9a1714a4f458183c24a522bcc0b1243515c60af929d1206056a18fc27101ae00e4690949c80030004006811684c3098418f8e2a884b03c4212455da1423d3401d90c90aab2f7c85a42998c420a62297c3bf0a5e178a0dec519099e158c0de938e8aa317142f345338b8e444a00ec01d2705149600e925e811b0074046451f803a1ada28ec01d29e9141e00e8d1a89c70074a7f44df803a35aa26ec01d298512ee00e935c823b007408e44a5803a19da246c01d1e09114e00e9108888f00743154419803a360a20bc01d2781104600e93c28813007476940c7803a031a1fac01d248d0fce00e927e87e3007431143ef803a492a1f6c01d23c50f0600e91e48063007401843bf803a16421dec5d9279d0e3600e83611c262e3c9c8438b8cb6139c21e43878d9618321bac56f24390dce13882731fd10dc63248f6686df0dbc26684c113b50dbe4f684c513a504be22b812e86cb1a34462423b808e08ea0d4c88d03510d66023838686a31cdca2b43459d2e2a8a108c5a3042100960458024860f0074147802325a10b1e0f08aac856313145c042af86824b5a154c725175d0a2e39d934c84eb0a2c13a89a700460a3ca40428b80460a3c47a42758566008a11ec1f9050e00a64958023847a07dc0fc9255047a00a4011841303ee07e493441b98992441a09ec50723bd00a606986330551008e0c5823d0cba07e40fb82a1037e071c387870726fe163401680290b1209d401183d30a3613dc2b184d32515008e11e90f90cba07dc9bf81f924d20a8405e81bf04ea07340e3870f0e0e16340168023027a158c27c84b908760a2c0dc88af117a22946f188b4837308f432e870703f207dc15081bf027a008c9bf870f038e48242b184b909f202f413a81fb064a184c1578543056207641638973136226244db835b0d2604cc0ae85070d5e1bc40dc42c78b1a00b421d90bd12fa25dc28394ba8563235485e88cc855f08f432e81f726fe07e415081bf04ea04f438781c7004607342c6802d09f210ec145823d03ee07e493489d705a2267a09ec23d0cba07dc9bf81f9054202f40df871504ea184c2ad813c85171c549f4413d87ca1634016858303f2146c7de8f61087604f44928931125e24d425e90bc84eb1c1c5d3423d847a24844a882c5058e2284207896284cb50c484c423d83f20a1c11e834d12d108f6193825311920cfc4a5815d04ca257c2878f61012e08f467942658816099211ec775047909964b1948111d5094e1a581f901720a2a11ec1dd0a1e20f49a141f38e5e02aa0dbca231436130c50f41b389524db20d6d2bb19ad06ae1138d7a830b438c91887270355059e026807a825f116c222917e81ef115c22a8441230503b628385110a1a321a06cc1dd03b6076452d40c38f824bf2051cb55152e2cf47fd8b5a813329c4017ce3f1d6a2862015c02b1ed60eac89e402b874a) (ReplayFast.packedGroup 6 0x38542d2819d10c61f5c785826d1c6d07460038207015207440ead49f0d024ada0e8c013015213f42a5854925e20be20d6c26d1ac906ae2a5854d15ae2b92098c1311b7a36dc36581310026369427e87110e121b94105413180ba001a089c27d1ae9040669f83d2802705540038207020200442d9805d0152044c23583ab026202a421f8ce3198a165c32383e3193e0f5466e80131985044e00382070202004464c85b28203001c02e80a909fa152c2a485c5029a4adc73885ab093234a421e405d840e1c7c38887090b0e4baca4f40078202055402e81011b0e364c6d2800707423632003c05d0202361c6c980071b5a367c1ea81ab1b31040602e8007015207440e18101022636342478156822701740808da5075e32a2080c05d1952001c05484831b1a06b46c68ca9016b33441d28d9280bb02d40088cd10a8e152c080805d03aa0e840898dcc83ab372c2a3854b0227088c5b1405d8202001c05a8011015207540f7848719a205540898dcb1a9a395c65b8223008616f402e8e7d0b4217c413988130eaa0af41fb4113816a004408081ef02aa33440898dcd074a32ba0f7cddb1cd2044e2d380a9087e044a0eac007016a004405485490a9a07bc13381d51d963254013857507a5099e757846d1d5107be08080b5002210540f78cd102aa075472e8e89074a330a0eac155000e02a424384fd0386072c1ec81a107b235dc1448fbd03aa32220f7c0a909fa124c7348eaf1a763a441d281491995040600380b5002207bc0548483091e36b466881011bb635947658e9100ba010c1b680f107be3abc6bb83dd1c06099c68b807f02fa1d1a1efccd11d22136c111854b0a9215345a6838516b9040605a801119a2001c6d685470a9615245b1810107be3a3426d8c590a790f7e0d582231bad06ae2a3854b0a92127c26d8621099a31c2080c3d50446374205ac0070152040411380b50356120c6d6841d074e0ecc41d83df07aa1b121efc3e3084a361c75083df1a0d109608781c303a2055a20ececb07c60f547768d171d5e0f7e2f887ad242a326a0d5c0b5000e0404054843f07be0ba40d543df8b3604041138ddd015102d62e9800701521784243848f0d920cbc1d883ad016a332a197c6c90a9615347348e570766325c65b426b8a022a620d5cd8d03563862101c5470a920cbc19c826a83ab07546548223195d0756114822f1af9044e1118ed8800f001c2a5854d083a044ca858ea4822710740ea81130e121c4427e86e5000e02a421f85a5084a11cc6688d531d420f7c24286cb1d1a3a4432382030cde217442f87db100a212c2458e8909b617dc0078dc0891735dc1ee8dff1972341a239c54b0a9a542c72b4425883a001c2a5854d084a1b2ca858ea0884b07542d280a9087e3c2c3ea885306ee107400384fd033a109424c814d092110962a5854d1a86542c70e419d8b4a067220ec1d5022602a421f84fd083a109423985a50b6205346a684991e16350c24586491a8116c61b480a909fa188c32285b10b7a37ac6e580470bcd16c62d281ef015210fc2458f0b1cfa19cc42e883f0be217cc257ce5d1aee37ea245c5a51afd11ce08981d5083a0da40f780a9087e13f46f88d791e363a0c2de946d1e161f440a686230c8a11ca212c113091610946bc448b82261b2c6ba8425829a044c0ea841d06d207bc054843f09fa188c322842528da1b2c6f88e830b7a3c2c3e88473907e17c42f9874a884b3c6c36782f11c991076384871109fa1b94054841d1aea0f7c2428ed71dda127c136848b07aa11ca20ec0a906d207bc384871109fa1b942a585490a9a168420e848508d635e469c8d5f0d9616f4323842518a231d2212cd5f09b635646bb83dd084a34f220ec7090e2213f4372841d1af23bd41ef826d1dba127c24584db07aa3b1a245c0a90a8e152c2a48c71024e31da20ec3690a921534365826d1bb635942de83df1d96191c20e8c510c6635dc1ee8e03084b122c2f9922a883b152c2a48c7507aa18ca136c0a90a8e152c0e5854904da31d463d850315ca0f8c33d426d8a8e1534260838518a9082e10185470a9632042608c90840713342a3854b098a31ea0eac1130e121c4427e86e5000e02a42a585491b7a35f46db8d330d9607546688d93040636341ef84851b3e192c6d2849f18e9080e1d0863883ab36f46db86cb03aa16746bb8d81040634ec6c94203840607c41b485bd04c648aa089c1131b7a35f46db859d03e21b2c1018425041636646bb8d811a76364c1b485bd0efa48ac3eb826d242633bc1ee8d8c841736f421281f11b6e107410544258c8e19243498d9e883b152c2a685b10b7a0e5c6c9420b86d6080c6de859d107e3712101c5f10be636646bb8d808227044c2d085a51e35044e1018df11e36082c1398d431c6203bc02180a9087e08fc10281131d05082e021810f015210fc27e849509323b74078815519c60894139820102271e243b5811302fa0f8c6964203821e02a421f84fd04061054078864709322224a0887650ed620144318ceb084a489476083dd0915080e02182031bae37ac6a18dc30c924894432878b0415080e11180a9008610fc10187870f0a214c42584af0d96107407793f2895f02a421f86730ade192420e82730c1d10762a585491c5a333476b41d58c8a191c20e8d9e800f004425785d5015213f430081d50cda)) (q (ReplayFast.packedGroup 6 0x186c7e0863104be09dc83f80e304b6213c2be8a3508060f8c15546318c363f04071861b1f82096c84c826320ea213c2be9097146a100c1f192171fa518be12f827720fd189e0a78141010d188e0a081a48c37186c138827304ba09bc12d91051fbe18862ba884e8c3709cc137926b0c36038c8b28f7907c651aa30dd26b04e60974137825b220a4594427857d07c644fc12d8a3507623de420183e3242e44fc1d191488c1f3d1c1d890968c0305440a181a48bcf057c354937487cf0f9c3f344f789c613da2f0c51f09e5175e09a810c8bab1e240fe45cd94820acc52d45b585120c5414644f98e2613e22d9c5a51ced16c607889228b0f16842d290608a9b00fc3c8413184fe04c22a5c27f0be236aa2a3c5f1170d14be15c8b1a89db373c9e28cfa893f0f8c24f806300be007c2d584ed0a5e104c32092010a8e152c2f481d505123bc41464387810205f401e875c82f316743658179070d152e1f1801f0b561c4c299c533051115262f8836b0b3a191c91692268a8f13b42978413093e018c02f853da402289a299c5e90aea07541af82588a5f102c2f542eb8b3a1b2c1c382eb0ce913b603b849e822703c40be803d02261d9408c4131810204c2257c03d0eb21e42251c12703cd12861e884f4893f17ac207816689230b94146438fa1ee088c862430982de05ac01840d18b560c2402683d5080a0ffc068807a8613189c3174301806a50e20facf73074a450a07ac68b0e6242f41c7931f0266187430d881b10221ed43e6886906024eb49d086a30c9203d418485d703e9122e3428705266a4d22243c72f03c201cc7bf411f823e04a4183448583d603240d244738a3a3f32222c22f04623eb2212c73b0a62158a1c7c54506b61314099838f263d0676288819c883b01ac03381a487ef11d466943f587ea0fdc828846120610fde224844b20750fd6826905c87bf02440ba43dd81220692072c0e503950f6e14e85f887a71a0c0ff86510ca618fc32081aa83ff52cc341406d8b4207fa003c00700d90e36003853286fb001c297436d800e0e32197c00709d90a7e0038bd484f7001c553426d800e1932133c0070cb1082e0038630823b001c08e4087800e021a101c0070cad07be00394be83af001c97141d5800e385a0e8c0072735072e00383f4820b001c082418d800e06320e1c0070b9903ee00380fa8357001c39041a5800e075a0cec72526ed04b60ed832b26c64b2205ac0070cae0a7a03fc00f000a0272009c8290a25004623384a0800f02d4096807f000e06940ce81ab1dea19940e1807f06ee15342a58013192e04b474886c90022067468b8041000e06942f586371dda2f7c1eb8eae835704b40d582f51ac906ae0968007034a0f6c765807f033a345c22880f11b4a169c13d82f31c8104b603f83a1025a00441d6807e825b01fc009854d252e04b40ce8d071d4206ac6f2412d80fe0ddc00381a50396110c09641ab8026153494b87d90f1648646c940a9866e3e2a03fc1ab1b1a067468180a91d06001c0d285470a9a169403f841307ae18dc72e8e7d243209fc0d6d237244d01fe0ce8d03007e02a474185a500fe03541389407040904c690c803f280d04462608c5e815302a4088819d1a0504460548013022205246a64111815239f405480b51cd235bc00381a507b6398c07883551b1901fe040807f095d02d60aa80128153001c0d28131002702a400980b5035a363205ac0a919520ec405a80108153004c0e880a9029a0442096c3db1d1904461bb8007034a151c2a583b1074a135c008843f08fe11a4668812d1d1a128c6a940a9802602a40d6814d1a9902a60ce801303a2001c0d280a907c2340a054c0a9035a39f2054c039243209fc3c4876b0ebe02a40bb80a1001e0442054c007034a0f8490c87890ed600e400381a50a8e152405486c30a7610fc23494331cc502a690c87851096168405493031bf617c46bb8e5c83a3001c0d281d103de067464f81d5154907be009814d1945075600381a508ce114467183db1989067600383e50349004e0ce80128387113c2338ecb19ca3592009cccb000e0694009801107620f84734419d800e06940e1819d03a30f8465b40138356004a0cec377074206720e5c007034a35bc0e58e831af2110c6728edc839735bc00381a508b611146a68ce51cc5070e00381a507520f840ce401399a2004c0ce8e90835b001c0d2847d257106ae00383e1034906760ce801119a232f41d78e56833b0eb4197413189124f82096cce31d060e9475241138fb620143df40a984d21e6202ec273045e0fda009c05d19960e9473440078226001c10385b30026004202ec3a9074232da009c00700ba004c05484fd256e39c42d586228227004c00380a9022604b4098837d256e00441d38ef50d963bb2098c0a9000e04b400984fd292904b610381d4822713f4388870902260bcc37280a902260bc427e801305e6126c1728131087e06b41058ef51c46067407788630ed65042089c0a909fa070c0e585b503a2044c087817f034606aa089c1d109fa02a42da8131002610fc09681ad1a9a044c11f412d83a213f405485b50e22072c09682e7064207bc0988013015210fc0a481ab040608fc73483a9196d07be054812d03a213f42da80130356060413683e31a2d074627e80a90b6a04c4009843f1c82074417a82e71ca2) (ReplayFast.packedGroup 6 0x14045744273a7ce09cc17e4373a0860e9479f42718b865332072c373074a09c41b983a528e209cc7f740e187da0392052c0db01c2012420880a507cd0db61798498864b0b94192433d8a1e2b2218ad40d09310b1635f907684f31ce4321406980d209e412d8a268343054c0a681a084f3103c13c41d38382074c07442c1800e0e7215fc01728061072155c41d043509e6034925284e309c4a14426f8d1a1d9a034c26f04f201a49778629011601ec0248fbc84f301a412d8f1500c24bd2137c26f00d249a4034836c84df01a412d8f1506da4952132ccab057e0b0452d419380ce0882045c01f04c901a62c7808b00d2064c31482a72596033c0cf81671ab609e41398630832701a414d8063055601a40cf808b0b1e4b6439c836100d6096c0b3819304dd01a62c792d901160aac39c873d0c52100c0344193862a4a0c1a9819307d101a603583271d363c7c19e823507660b146558a730c9a478415380cf00d20e642b9858109a24f8a326ce9b0c9a3c7a155c40f0b1d022e2c792d90e720d84035825b0116137415580e3105e01240eb42ab84b601ac2c792d90e72022c39e8629064e103c3b482ab26fe0a9c7a181bf039a0b1465581570b0212e49318b2516762cfc37a8a148b0307340df815709721344931858085570f8c8f082aa8c9b194c1d58ba104e63f122c7c25b1e2a163c03586510192496c153864d263a4a4c12d80c9263a0d842be825701220504242464d8192496c15384050b9e1932329c27104f23a6c77e8f1e8b1f096c78a80c9051e008c1b0806b03d619441a98125016247d40cf8411034218042c7465183d603241b08315049e06940568079185919361f180e30555160650a8581168d0b165a482c5144918c63188fc284df180413745818b022cf2325c46307e919161fa84672551099600b82648c7339cc34b83be884f18cc213458f87c209be137863304e2163c7f083a71fcd163e1d6858e8c6718cc84d83a7214918ce1d683a1215d18c67e283a31f9518be2338ff48c43280c52a8a6f1ff629d22c0c1e10b021be45e4461b98662fcc6108c1709a21bd4614460f95ba31a47fd8c6e8863147c21844dd862a063c1a944db98d231bc2878adc895b2be42858af0891b119c23291848737117422f845923210e361c6839a886f10dc81b8f3d074a410221bc43707620e8c79a44379e660eac817424f851e008c1b0824f062a0f9e1f681a486e70dcca15436da5b6173c7a2433d9d363c7c1d88373241e48d2155cf0f04e6072a14ece01231109de1f2849a84df3d2c138855284c73d3486383b12141097e05d801f08060e6a0e8c1d1227a0e9c89a41d187420eb48a341cb97164b847c383a31f2100ae015862122690636914921a82c708f439c848d0c850486230916681cb05ac0d2406b847a096c12f80e507ce0634045826f00d6058c13b812103963d1a090c25b04be03941f3818d011609bc035816304ee0f8c845812126fe0e9484685c300d2098a090d37f212e183c1d18121211a522c153416384be01ac12d83e7031a09bc04580e5047a058c7a981cb82420aac8f3416384b6097c07283e7031a022c13783e300d6058c853937f075e0e940e590b1298a170c944841300d212b400b932b0ac2074405d4163a46a48cc0908065157d04860e38121272101ae12d83e7031a09bc1f1808b01ca097c1b0823d05360a740358163067a42648458045032a3d1c1d783a5039642340d982fb0b9e424484783eb08a221fc3e887db0f4e425219ec25b04be0d841f3826f031a0a6c0358163053a0f8c04580e5047a09dc8538045032a3d4c1d783a5039642c40d982fb26da430485c845101e2127408b876507ca201486784db084109be12f825b0192098c1f380e301ca0cf47a383e321160e94137433d87ce038c07282771ea60f8c85383a5067a42c2137c33d2119099601084dc84bb15d412b41a3838e06fc0d141cb81ca432413b9092831b0394317826482c7039480682771ffd01ae045806b26e5046e3ca8333066a2a82072c25f04b6058c064826302c609cc137825d220a09c47ef825f0c3603241b085a701c63de49da83a5075e45248ad806f036603948aa811b2059034624f819f01a1058e0b1827304de097488282711fbe097c12d818d21c2088c30d90e126fe072c7bc83a5075e45248ad85c3073653142568069002e4cac20991ff0ac207420e5c28f252e45243f583a10f26456c3eb83e5029602148b08463205906360458361047a0a6c14e81951ef24ed430d85c501160e941d7914922b606cc2569155031a10dc81641958092018c0e5416384e609bc1388fdf22ca0db412f819526fe09bc139916504ba44141388fdf0116096c1f1913f07460ec48a48f79291637849c882a702c604861f28120832b09bc139916504e23f7c0ca836d86da186e1f1913e86db0ec40718f7883974e440f2836c832b09cc137825d220a097c14d916504e23f7c0458361047a096c1f1913f07460ec48a48f7900de4db402493910976186a035c08b031a065403581ca8c43451c1d88f6c8c3707944234121809206fc0908306855701249c883ed04f5098e03082a684bf098c13b861b05563f0412d825f0c4241fa131c61b05563f0412d909904c6188483a42ab8c363f04155863104ee0f8c91a46318c363f0484b82ab1e8e0f8c1d8908a8557))) (q (q (ReplayFast.packedGroup 6 0x35c7db48218076011479643ef97d2323a150d2db0b9e0fbca5882a090370c1c8fe4811818e4c72406c3af0752445a318d3291cd9111e31887290e66324a184c4470611099e0818266897b342417c41118222132c25e8c788fef4784116430987260c22221c44310191c267ba913b0762457a097d3a716e903de07b812e8243048489e40f781ee1c2423087f68e1303dc384918a89e313c45aa44438886115422b9140888745742309138825f4064097919108864722406d15722c6116c89d471595e6141457346398e1a1c5438c86388cef044433b47f7889645f23f3d0052586413c22790368f9f3e4c8d89173075646523dfcadb013629ba3dec40f0c6e2a5c47f8a1911fa2d545ad934716611ed615c8a8e8c2317c4191451f8a3e13ea19cc2b916450cd62888a9a866718441998c3306722b2a199c33506662bca3d3c0d728850ade15b92ea8f371dd45114799a4c62d223cac01f0f551a463488b3e87bb4fec306408f811e0f72036c60d246e01b23c9c4631f491e462f8805c8be717cc191478f9e72119c7d1462f8c5e3ed23c1ca1524c6287a3bfca15143e3b3c512425fa7ee097c6cd477d80822f2a3bbc509190909ae287826a8e9328547c58a1e8a5f14bc59f43238b421d241024203840610d2126c24d064507d60fa91388eeb2d1c15c8b208ed318a400e47638b564f8a0bcc44b02f119165608644843f17745df41c38386087a3b0c0a726391d761d98f7c8eb31d645af84bd16a91d6626084c716a51d5696e8a268c3f187c250475183aa0efa285c50914f90afe076850b057d19163228bff066230e22c0c5810d7d1bd63a886f518420cc45fc47518dea0cdc1958c048dd33f1c84f4693869a5292325c57116c919165608ace8c671c6c10242b78db60752011c0690045065e20786e90c69063e0cb818f0349008e01188e7056e24fa081c1030d2514f629e8f1487eb19141fa84650c95154e31985528e9f0e843a5c22321d91bc6378874a8e8f0a2414683471b9d0a96a0f874705491c6e023871a8de3177c3788c348e971bc45a24747a83e37d423191da8633119c90842e3863250641714745a8be2cba390d18720aa119c8ea4701859e1c0238fcbcd29050e2e020838a8e3700fc0218fb2884f08fc213470f8e1e496c192471199f60fa2384c44923891c061668a5a8deb2aec56f832d1589199e3338af50bbe2a72379ca9f16de2ddca2f8b368de317742ec8b46854b4654232918c81934f6c03193d901920a9221ec49b092e146421e465d85e60a32213c377084d00562a7801489bf08f426f411d83ca0472246c45f0919137614184dc84731cc411c43bd8e5a0ef200ec65d003914963728524860701a418146ef80d250021f7c6e507dd0b4e03482d28c631cb431844a183ba49ba0b8c171094112161b08484847701a411d46e7881e1642372d0f90b21070e10381c285af01a416b46d38e5a38ca1adc35b17891b2613f8daa8d8f11b4a0d46c597222c141658a2c8b0311542c046bf8d7e0e6c71046bfa30a462c23290328cbf5034126865e8b03116c2c046b7a142088c87246af96f22cf450c82b9163118ae00c862a8d5b2cfc1c28b3a8d4f4e643948c388d4749f47cf464b889a192c8c1431385120c4c146469f8e5e30e234cc725266d1a4e08381a48cf31e449ac92268cef19dc63442918cf20a42340c1db28964de43458b268cf3526419b832b16710a465508a93152909861488260862b0c5417c40898112373a259c3c1096519169548645258a0fd2249c493020a19e2088c4c7099a04420cac195093519ee11790cc81cf039c06f81a48c7318e40d545358a6a19d639c86ea8c2318445cb441d8c522f9210fc41d043d195e32b8f5b04463d3a339c23504623d32338cbfd239919b60b788468c1f183c26384cb1775199635a92a48ca71c3c375461195562ef225dc7310e562f0a21cc105087505ae0b5841684f712ec13d42c5a78a10e416241c38bca070a307cba9099a2e92070c04901c200c22fdc4e309e913e60e484f88227409c8ab914f1fb6452c226811289e34ec454b44b18a1a142c550438b808a3eba1a0c60f183d0c2634b85d0827704ec25842bf89fe2bb213dc30906a509962b9857f0d05097e2fd81aa838b071426884b709e210ea105c4d1278d06561c5849681cb170434c40898d724a82012c5c10b8a082c012926880d3194c034907c80d7073430882a680d306547de808902aa194c12d8a2706c201a403585750ce209b406680d3271a531407285ab0cda17a20cac08902a6194c12d8a2706c201a40358195057e2ad20cac40b00d6194c12d8a2724d20094034857527d6199431483610ba60c9c13293170c8206ac3429445265a0d045004089811229cc3328653099a102c132408984b601ac3298a270c52384c3b4859100d215d404492dd2402366c2e281950c2209ec12f4089837e0734067808902ad19c604893948cdb1704320820a8ccb194c12d8eab146d09ce2948e0884bf194c12d80bb00a2194c034825b04be09ca24fc403093d097e201825f002e4a22192c32506a5194e20786528cb3024412b44b1885a12c232bc22f045241b2329c5eb00d1194611490148c9b1cb435146318e5e1c94647458f8b46169ca3690d48b030e6c82e40e581ca3c7a208cf2728c23faa1f3c2e505e2043200ac0150a1e) (ReplayFast.packedGroup 6 0x21740984101864e12e420784950f3903860e3815503d602d405980e8819731b4a5540c7802a07ac20c8438816b055400a84bd07c6103c2f5814d07ca01a410f819723c202d415282f31e1e10dc01580c7054608bc3c940c7961e2a34586817f1b1d02d619d8b04815f163c92c40ad8c7212da00ac0ad002a02d403b81eb024e01e4057834b09bd02d62078023015a01dc00a812700f2079a056c0cb0162005606380e3018e02cc09580c7002a02d411e81eb02ae029e05380ad07d9005625c84d109aa103c2f580c7032e478406e8015012e04ac041826d028a07ac04380b5087e0384080847f08da0ba433f8333183a3c3c21b804300d2018431a821f040a47f43c481fb0ed62aa408b80ef225904061f2810081c304bc01591e11ead02d606380b3018e03740638097002a07ac20780b502aa05240a080770106021c26d827501c102d606380a70256031c04b801503d6082c04183df02ae49d409a82f3292a125c0ca81f901690f7e00a81eb04160c9c21f840f097213542f5812f1e864db419dcf0f00d208fc15141f983f202b42c5427b8a420f441f4421f86764c2c10f40c7818e0a34179840d002a032c0aa8149093613f424b8327081e031c0a0827b090a039c38c93db01fa17ac0cf879d270a3e2c5b186f10e9d09ee14485b509d204241ef40c78196050420780c704f608f4065814109f305ac064427b819601e403b81410292055400a840f05e6344c13a827b018d032e09580ca864b3d241d990a4819707ac0659486816b0c9438786e10a4602d226dc2f31a260d4a065c01500aa07ac0a284bd01d248a47b0828910220a3406583e708d210bc38844bd83d605ba080c499097a13bc26d40938212024c277810089470a44207812e84a7067c87a401589f201e400a8077081e128c129802289f300540588015024e522400a847d2452068224ad2630de1044e2cb8112891f20ec33d442d8ce61a8a1b7c36f21a21674869436f8b36165c2ca90d4802b04ac00a413182623fda0fdd3c52506095c35d84f2826343348ec8131237100560fd801508d605540a280b324520dfc2488f61021a20420fdc01502aa07ce0f583e302df103ca1b412f82de04bc992947c82df04bca4292630de207cc5a3412f96de2a6c5a18b6d0bb21a02089c69b0cdd00560f58015261a0f8c07440c7890a18d200ac3e1002902368e191d520aa2224863401580f2050400a81eb092a023411e8113085a031c20b82f9281e19b4a064113802a125417c940f03f5023600a849503d60234216924f02260d340cb4113881e09d420b8079018e07ac03b8113108e1c640cf93848227029c13d8091051102360a0840d011a0d341a180c9832e4f6494980c9090a15f432c408d881e17ac00a849500ee044c1af80fd06a62d8c1b7877710e213e42178dd3011a0a22089c40f04ea050400a8495081e17ac17281130ce201dc21f81eb091e05bc03c8077025e09ec2428a73043641ac41b412f80f201dc0f5840f04b61724835812f20aa431c9369128825f04bc44d86668ce30dbc24788708227125421f811320a643148e69127046235ea089c07900ee07ac5b181130b92188e31190cd044643f2311c231045641b22e4d2930b92219c06441fb83f6123c666416f81b6029c311816f020a05d2247c1eb085e47dc20b416f81b6021c0704015802a123c05882f3256505ae0b7816a802b1034179840f0bd60ba433f8483091211dc2478663087e1d840a086970ce200523bbc5e51b4e089c77b4671a922044e0348bac802b08f407e8113002a19c444e46979e121a5c87a411383d647dc40f8416802b01c420783770eee005408980b3066601a45fd8836822752441ea833302251d86179823d0ec121c63bb93a5098a31ec62e8c70802b21c400a489da0a6470486291cd01e24fd23b0c483091e07ac986837f0ec11a5e34b8405242d21c62ec88710d411d863b0858a83e715642408835164e21b40f9489b8a12143c5b248998e52156241bcb0916161404588433d867a2b42259d2571e92088c7ac42a3906e3e82013c027085a12ca0c9d2dd03260a8a44bcb0115fa2a34588826f161d0d9e1b3836922d112c629f85430a8a311a19ac4b1066a2dc244ac2b517ad19ee33d8fa48a3f0994a0d851e91270b2c618488d9422286450f8a15144a288c437c68d03c62f2238ac231046a3cb2119cf31205608cc7ff46bd8c722e622c0c4b90b010b8e04882e280cf019c43744478a9e111a126c6bd0499129e09984a681eb131407a40e186be03820e2c70d0389179e28485e687a716a41e942bf980e0afc38a488796d2140c5b747778eee2bc457c850115d51dde3bb850f0a06322a1f9c3f323f9221622790de8c731c1431c48818cd62a1a43cc1e126d521dea3189ff14a20cac505416780c6059a43ac0ff1d6e2dd2437c29b04351d3e2a9906b0e9e290a0e8c1d12751219e9ed821b0536041420448658ea6431a42fcf6522320e9488e485d997e13c2427ca45149629ac4ac8a7a908b15149d142a1a5b60a82091c123019e034c1cc42a18542173c2b9941690870d7c1a282908a3b14749c2411f854e047c98643719ec60dc47c44445888a434c11a8f548ca3194479b44b1896213c23bbc7771921136e18a92f9097912b626d84ad0a1a1444648483b846a08c47a74837846a08c47a4482f9e76)) (q (ReplayFast.packedGroup 6 0x8942a8901a80bb01741b7407f89aa43d42388e3c80bb0cec807906100ba1eb43c087db04fe417c2cd827480bb005402e402381021eb4011854680bb01747a0900f20be089c0b3901a804717c413f816b0a12008a03ec59b0ff21f6c3c588491a6a1774913405d86de417c830863b0b2a035c01a80690cf20cea005c2bb1e8208047dc80d7006a01a48308637201e08bc2c3949d0f021e243c287a50ebe1e8c169828f00ba0fec03f809d0ade17bc80e807d04b20954182831305be002a100d00f05763d0411780690b0e00e410087851096418431b922707b2412215dd00f05b6417c1c080632036089c0329045057618dc1a890608703067c82282bb009a01ea1a8c3510d920dbe1f18fb886a341842f8833b87aa412215dc2bb20750cd67a082db20bd0cce045807a85b70b6c2f542dd87ae092a16dc49f2076067c82282bb82aa0e8482c42758be202040b5802307920f84284905c84a71a5421840ad878202b210fd18f1f4e0e948d542178a1e142a0ffcbdb18cd06c631681b08337066c1b081fb802a030a0cdccdf02920d1412d863705ea025c1f18cb3033602bc1ac878510960f941ec87532812489c3068ec30d963ac20fcc0150e3a1c2c1b08643018507ce0bf8463008a51320f3c015087610d494c80b3278d074e3808a80835b4d844474199812e0a32050d2190f121d7c3c087db007e17c404083c92606028426c8d66818b16b424194ee80df0054a56404f8b4201a40d6823a801744cc844806f21b6079c88d823b0f0a212c3c487d70ebe1e043c691fb044601a43a9804703a644c40cc83d907ae3f6489782dd01ba11542319103224a44ac80f81f30c1a008c31b856b03f214340fd809d0016085c14782bb0b120314027840d14c107ee03790db2112088c06b82bd1ed21fac9e6911e83f308ec3c4875f008e169c1118069013e4d4415e800b102507ce0348511013e035c0a58f688333422403790db03ce446c11d878510961e043ed822300d21d4c0e99131224239940f983e5225e118c36885110a0a407c88a94250332440c14180a683e7422403790db04761e1442580690b4e448491387890ebe1e043ed878d04463f640f9831f0c120af47b483eb0fd64a5c88f41e780de436c844822300d20f8c1ea83e11fb244cc890912f0f5a16842f8808102d61e0401187db273d074e03790db2112088c0e9911b07c60f548998fd9224218ec2a541d387620e8c7b4819f223d01be037913103a618ec89941d3a266079c1ea91210be24224037913104621b240e941e7a11201bc89882310b3601a488d83590f0a212c91383a322420bec88f41d387c63f62037c0692112079c7ec803f25823da411785d50ebe01bc88d81e71fb24b047b480d700d242241ea81d280df079c7ec92c11ed2035c844822f00d20d643c4875f03e60e9488f806f01bd07ce7ec81d32111079e0f981e723c2447a0f3c3a503cd07ce38b8f6883d7018c03d41e787c6446a0e9c54d2241070e0cb8a26837b1ce478a41b78b5211fc0d3950083631ac42ff41a78dba1b640f78750832b012407181d6831f04bc1bd418d880233ea0b7d0c306f505ae01f93ff018d05069bf94c4827f21cc40c87ed036104d60f684d30849029e00a80a682631f441bd412f8e360e2a088c72b0dad04162d481fe81fb1c1c32940fb866a13c2074c40f1446103c07e8a1901f6286c09c881709a24e3c50e8f09082a4e142058a1f142a067c70689f90a0615c43a480e9144903f6207840b143e132421f8783064e058c44640fb8816103c07d8403142d03ee2078a1f142a12740db8351106a20549908a1081d30c9c0b140e7803e006403dc01500f5037e2e182da81bb112404240db8a3210a40de85630e1a43ba065c66b24a2441a064c1110ced031e01f8200816b14e40d340b38036008403d40b1875e02c2053c069014d02c61d08f8e814f27ec54640a58d222c92046ca950e8a2d2203cc5390dd901de1f286ec809f0fbc6194015802a049402781c9002a15e402785e5040e00541a58196809f013c00a814100ee036c052818f047901de0278141029201e403b801503d6137c9ce834b0191013e0278015024a00540c681eb002a0d2c0b7404f81620052011c5a125fe1eb200ac023016a103c07e8361002a1c7c263840f1e01008e05a801503d6013c01193df0b560f8c9f19486804707ac04680df0282069401180b5011a013c00a8405070248bc2bd814101be15dc06390f503d606940b5807900ee138c2b983e1081a038c5f68221014e1d644388622814f41ac251408d809e02cc0f9404f811a013c0a080e70047103c01184f8809f103c2f5804e81230ebc1d68f50809f103404880dd011a02d400a81eb081e029c09f80fb009e021c097823d006201a40cb860f00de2bea053c0b5011a02440f58157081e008c053409183d605bc046c40f0bd602cc06f8141081e038c7b081eb034a052412d80b5002a0a240488417020a524417981850196023420682530ced02ce05980e8825f0bc413a858a81d302d40f580e9051a0bc49864101910e2a7a070c5a106dd03163a383e8816b031405a80b30cb9035604085f6818b055405a80b303d603a40628015081a135c0e9814501c2121420785eb029a035414682891de204041a6873f03863d0c77884b901460cfc2fc8dcf035612ac3f384fb07c2) (q (ReplayFast.packedGroup 6 0xfbe23383de87db150429f8cc129e2333a180c08129ae481418043dfa9ae1fbc73643c38296333a1cbc46108ce35a218fc5f516860ad45e9400b80163c62169c0690f4d008e01194da82cf1824011d1f305a5002e6dd800b00463a040b383a51d45059e0b38d2b04fe002c01c8545063e3b1430494430ff201cca7c431f8016008c74083b11e26170c1d78ef302ce34ac13f83f905f60f5c1cb8def1e0e12a4112875308923b6a0b3c1670f021f6ca6d83de82cf002c01c85a100bb01a4a20402380460f8c695402380160f5418f8ec48017005467083c31a5609fc2a280231e260344740800b07ae3b1430485670ff1002e0688e81078634ac13f8f0707d233fc751800b07423bca005c14b041e002a011c3c31a56017474083e107aa3c1c7628023044e059c6f7405d878634ac01f827f0a8a0fb478383d700ba3b121f6c3c31a560fb43c487d71bca066c22a93dc87db53641e1c3c307bf0f6476243c38092038c2a285410a8617c41e187f10fba52b44118ea300ae018c1c885bd1bdd069e2ba8e71047a54042d4867d034d0f4e7d483ab235909260218b4a834b00542c88307049206920c8c0490322075a058c0b115f506961f681a481630f4c1d680b087a70f4c1d483a71f090f4e3ae916e879307642f34099802a02621dbca03152e0b2c562412d821e13f4096439f802a28fc5e882cb16310e36018843309ed0df654b8b55167a02a45ad436186c20df433f94ef17da0e32185c5a106150e36205924886c3103429883608717102c78a429f88d60a7a1c3c0a703b60764515437d881a14c42d683618dda102c1a68f14809f013c313408f809e023a0d3c04f034d06560278194836f013c0db4267809e099a101c04f040509d602782748207013c081435f809e124a160c04f05810d160278600866b013c1c642ab809e0aaa003c04f000d0cbe027837c863b013c197429f809e0a7a136c04f04d9021e027808683df013c0f741d7809e075a0eac04f03a906ae02781aa834b013c0d2410588da0412189c04f0e721acc0ea42eda71e10a4a3b42bf80ca208a119ce712a0103b615f8e5f01da31942878c6083bb143c0ee8e2f249a09420cdc463033508ae2419338840f0f3412541f985960b3451c840f178107d63468844839f20cc3b888310f6e073c12840a98a1e02a20e7d40b267507269118f3c83830134037407b879a0ffa02fc07b14863d0c1cf81c102924f4402f83b708be01a41ea83e307c221f442c83870c45070e22d845d001501ee7a1839f1e8607040cf83a10385017e7a1819f0382070c1cf805f0742290a02fcf43009a16b48f484890c4610fc03d805f00ae2e340e08149032e0f8c1ea8859051a21f417680810392088c01f90d90b0a43ca0e4c0812016421c85f803d0b09070e3a590ae802303ac00841c1845608c47a1819f073e0e9c83341ad83ea06b41d483a11ed506b689a83af1ed9061e0c3902107c606b4815818720423ec40e080d11e6107067ff822f030e40841898187204240b47ff802307aa40920d6d02d0c76174c0e082331ffe40b40e190250be206b43648fb08387061c1ea902083833ffc0c39021002a40b41f183d507c23ec481290290046089c0b39010835b061c1f19020830f061c7988155204e067c1d09022830f3ffc0c383348343199412e418780d208bc1ac83af0f02409c3ed81a1035a061c81441ad834201a4117875308c2002c1d285a92046170c2f141a1809e40b4034822f06b21e14425863705a640941eb90290ea61184306843f00161b0c1e9419b88c2002a0c3c015205a156c1eb83e5082640943d48fb08223005435740f18a121aa40af81db0f961f1c3b987ed10c2061c0c4930509c204440788605095d0456123831d038e06b2041c17d0229013e02781f90b56020c2f282070e261c2c1b081c323d253bc00c8532810707e402781cf0382034467a8361002a030c2f282070386013c06880830ba61c4c23e848309aa13447eb84b9002a013c0e4836107c6068442183670efe03643ba83c907162c7a041c04f01a20d12027c04f0105063e00a87c08107337c14680970335013e178801506c2030c1b0835f19be020c04b82891b9e32cc02080690bca18dc17980af009e063c1ef87d30446212c6d992271b290f7e3a98beb1b65013e03485e528920f7c0278d5508ce3b0a0cdc19b01050fae32a846e87bf3c5c6fe8d70879312e40ef944b165a2a447fd868109a62ca21e0c4a928690e2e2408b3e87032124377436f87d2100c67d436b97b22d2415a8a6086730b2c19c436786d60d9c4fe82b313f10dae5658a9514022b3c1b28ab686cf0b2c3da435181321da4357433b8d7e12342c0846323a10cd61d8902a86270f8481442218afe0882182c04d03d50b8e010801b00f50b7e04c888110e90b6e07786491a39008e2d0802285a7167c91340278036009a129c58d04a5065e0cb853c84031cec10040db899e036a097c377025d041e08382e284370dac1b341f7844215fc0fb857307e6086a15dc1e3002a21e215bc4a7267909d636f82b684a715fc12942558a621bb2100c6b328a105ae03486c480bb01f4304400b8016416402e903b075e0eb419a400b80ba40ec0aa8f4100160ec42f5905e813b0fe490b405da01e0f5482483e120ba41841f18fb900ba161c011405d80ba0b6c7a085ab0016) (ReplayFast.packedGroup 6 0x2c1f08dbf1a3100ee01d8011007e00c4692800b07c20f5468c94a91a1500ee008803f0062002c676803b193a0f8468c84570296345201dc03f0062004423c87631a3e34941ea8d0b29b631cc3fc403187c6004601f800b00a60044018803b1a0239ec73784651a96362c04a8781247e106204ac7db07b2020ea6d8e5a807700c4008805300161184227839707f63bfc7668da900761e043ed83a529b63a4c0038eb2807748fc1788e448063014c01880110076044c04183d9012a3bfc02d8eb2812b002c2d1837b0faa20a42a0853f012a144c36782f11c95020e0298031002200ec089800b02a204c41d783a5100a0b04a7283d902de484c0418ed50fb206cc3c58de91b6a08942d941318062004401d800b0b4604c2160c00b1d26025474f4151801635a404a8d728063014c01f800b1a0239ec0a88e6e8023014c01f800b0022340473d8e6f00620546a54814387b2396a018c011196a014c737800b08ae1194a718e668023014c005801108c20e5c1e183fa80230dd402980111dfe36a4023805b058100461ba800b07e6011404a8cdb0092004477583a100de3a7a008c00b008a025400a80111e1a1c5c6f48049021e00c474f83ef0e860ca2018c0150b22014c2a0853f19fe4f340329427093217eca7b40118092002c02280950b220eb41d18eeb1d3e01940a18151010e004401843f387e653740058047012a35cc66d814b1dd50fce1f98d730292336a1f9c00b29be02541d68825008e1f6ca6d83a11b5e329c6cb8cff1b210dd60058053007e34642308113008e33b2185c3ad1a3d0b061ec8eb2812b168c04a429787b23ab20b7c00b0b460dec3ea882900b6537c7668eb31d26001c77041138016168c01f8d251a3202560b794de8107002c7758d631d5a0114233805b8eb6536a029c03f00160f941eb8d251a02342c2f894db0fb61f44424921319ce00fc676803f1a4a002ca7482f119f900fe00580530b3a016c01f804125460dec1ef87d51052537c0418ea707ae3b32041c05b007e002c029859d07be150c29f8083012a0f5c6ab847502263ab42ad830b18b5044e2ce83df075e0e846608e87009601ba04ac0410b3a0dec3ea882929be1f64049c78b243236a2041c00b00a6016c01f80410b3a0dec3ec878b15621f5441494df01060f5c6d44083808216741bd87d90f162ac41ef8d96807f016c029800b012602541ea83e11d66537c416876d0106002c029805b012602541f083d51d66537c41588631052213436582971aae11e43b1803f1d72365c756827f06ea044a14bc0950126016c029800b052e3a9ca728809104e537c1f08eb2852f0f5404ac0930016014c72d82970126396c02d8053001615142a182c11cde1b2ca6f8829109a32e46fc8095031a08041e68c4b0852310a04ac095079a0b662a2853f096210a461f4095812a17f42a085430a7e4b4c6308c71190e4a9c9a942c181260b6214bce611b7e10da049c05b0016014c2a286090ff21e2c04992191b1507fe96d81fe81270f842a286090fea20a4a6f8da901031514160405b80a6002c2a2805b01260a5c1fd80811cdd0a5e049805300160a5c1f082d385a60b661eb8e5a85a715146c582c18c1222443fc42978a8a010422d829707ae3ab4304944302ce1fe4167878b06b2368a14bc27f1b45024e00580530b3a0a5c16082d305b215141eb80931cb50b6616082d30016014c2ce854508ce0f5c0a682d887df15142a18e8485a70a5c02d800b00a639bc1cb804125463b341e180410a8a0e94749800705a63aca160c29700b6002c0298097058239bc1cb804125463b3473783e9000e0ffc74943c58a8214fc1e283cd19090f162a2853f18a50b06160800a8617052c2548cc1074a3a1a160c55b0cd6151429f80151506314c2018c8d05a230c214bc05b00a60f842a280819b5248643c087db0c1210e202dc43f0016014c2ce85450d961184225846500b600fc73083d51b3a0a5c753405b88ae1184365859d0a8a399c1ea8da3052e3ab201fc05300161b2c27e859d012e151401f805b010234c41ea82c0810315141ea93e30aee11bc6c882971d0d016e72a800707d100fe365859d0102352c6c586cb007e09fc0a58cb5293a1f8c2a2854300b608bc1c8856b061502061ea854501020b6669882c19aae0a5e13f82d8810315143b180811b2e024e03482d88103151413f82d91d72052c1d58cc080a7002c2a28541012639ec029843f1b6a0f8477f84651ae60f543b18ebf1e1a020420d83c4828f02042a28541299e0fca029c0931cf60f5475f80530b563c34a758db480a702040498e7b001615142a083c50fea202c41494e51daa014c6b983f307c23bfa049c00b0b46024c775845b075a0f7c7868ebf07423a7c67f83af19b5024e00585a3052e3a7c21d8ed50952001c75f83df07de10fc2308d73251a3bfc1fb857f09d2051c160400789520fe41cc84b101261584003443b8016168c22783df29ca3afc40583d70faa084477f42978082002c2d1843b1daa113c14b94e488770e9466d800b0b4611c477f855b08d211f4233843a88fb150429f83df18c2139475f44718016150429f821108c21f54414851502fa10ee0a58d7288730f54759443787ae39ba218c27f1a8d109627381aa88330bc471a44179cea0eac65a43ff874a0f0a1fdc45b29e50fce2a0853f29a5))))) (q (q (q (ReplayFast.packedGroup 6 0x300c202840302f629bc36a887b0f6e0c3c11b81fe810306bc293852107ae00c4008800b0102355c6b994d70be21f6c11988490dde35b2040c05b035e0f5c01a8377002254142288ea70102367203ec05b035e149c29083d701be004401a80410a8a150c29f8ae315aa2b6c579823d08062bbc302827300fa1144753405b835e149c29083d701be00d400585450a8614fc20a805b15c62b5456d8af3047a100c577827308ba0984082828480b7002c0d785270a420f5c27e80df002200d402086630dfe1bec37b853f013e0b646358405080629bc3df8c67059e1d4c0b3817b0daa220c42b8d9700b60f7c2cc863c82cf00c400880350082355c02d8d72813f06bc1eb80310022027c00581af0a4e14841eb80350022151429f845d02de12c411e801514d2104c04d863702ce3ab411984a91d720e8c743416f806a11741bc81af0a4e0f5c2018069058213a4018803506ee0044005863302de1e0408287db29ae3ae402983b11d0e33041fe83448583004401a800b0a8a365c6d18db502ce041431d8dae835f0b4c207863701be00c401a80110a8a15042a1853f08062b54534809b05820b5c0d78de50efa1f442b78805083e35740be8ecc835f0b5c2a2853f01be0b4c2018ad50022103c534809b030200c401a83770016198c37d81b5035e1bdc6a282ed18aa4bb428884511d990bb62a2853f069a2e7a16bc03506ee0b4c2a284030a7e037c56a8011081e29a404d8b9f07d2060401882d91a8a304c16b834d18a90b5e2a2853f01be2b540c080350016198c37d81b5035e1bdc976845d078a09bc5fa42d3802a0b4a0c0c031002205ec0c08d68858300c4160801085a706cc1e68412858335cc0be8efe836700d41bb83e881bf06cc2018177006a0ddc00585410a8614fc06f83d70a5214e429b8c711906321c630827308ba11441308233050a3c34a8283a309523a7a142c011006a0104302807d1d723a9c02994ec84c3004401a80411dd6098475642738062004401a80411aae35cc130c60500f9037e0d98405080600d41bb85410a7e0fa41e68c8301be29f211ec031006a0ddc0058d732a0a11742198eeb078208cc74f83a31e19089e0298ef8844b00c401a8d7308c63bfa0d9c5410a7e1514626803104e5051e2018c8301bf0b3c5b240db802a104a02cc0db0e0a016203ac5450a8610042068c4914ca0b4460840578a8a15042a1853f18e2101c6224053874600d6008803500a6002c9b383e107aa015c03a93e1171a10fc0d9814701be35ca0d9c5410a7e3acc6ab94d51d4d051ea6b85f10fb60e0203ac00b26ce01d404fcd571ae60204698407587c201d41f680df013e36a40a38d9681bf3bfc0a38ebe813f150429f808108623acc3c4817d1056145203ac00b0b5a10fc8f4801b00ea3acc6d480811dfd01d621f800b08b2113403a80df0caa4a2c0b784a9013e0eac9f68081198105be75680811dd5037e75380811da9027e74f80811d0d01d60058ca71b4636741d58655251612a46c840579d723c340408dae80a700d41ea80350022014c75f800b26ce355c1f08eb302fa01a402b8cc101ae027c3af8789293a365a02bc00b26ce355c1f08eb302fa4f845c6843f1d4e16c46cb405380164d9c02b83e100a635ca02bc00b0a8a0f8402b843f08ee051c76694d110121fcc3048efe80af002c1f0936727c2014c0d98cda80a7002c2a285410a7e182404087f51a6236a4414817d028e145c21f86c3046500d60298e750022015c0b78dc91cf601d465a8d8b1cf652743c087890e861d5c01a407580d233fc72a83ef0fca1e2c6c582232791015e02981d51ce900d66e483ef1caa037c67f8057196a00d406b822900e907562e28113a5d6002a02cc70305d9014e0ea8e5b1cf6014c08980110c76089465a83ab01ae08d472a83f905f6001c6e480590b72098416b8df9051e13b2112c15500a5075608992f2836701a41804095889a5342029c1131cde004473383a71caa39ec0058d8b012a0bec6e482270f5a1e24415805305e638d20b7c3e90227044c73d41518b521904098c1d50bd1044e1698010812b020472d407da9ae4814a1140538a8214fc0c086d10a2d00ee32780f9050900460088ce700630bd400540119a4a00ec6808045006210fc005887f0fa22014a688d0f08da34541d68d1f007634040228031087e0ebc1d08c9d0022341201dc031087e002c23b8d0f29a220243f983d51a16536c6924031801600c468c803b1a3e08cc3618d25007e34041ea8ced1a16168430386370bd500fe2a0853f08c601142cf9474807700ec682803f0746340201fc00b27c20eac64e403b8076327401b83b11a020f546858ced1a4a536c034807c807700ec0188d190016150c29f93e11a02118c33087d1100a534468784a9192e100462d403b9a2a00ec680830b1a2a00ec68080450062346422c803f00220e84682403f9a2a00ec68083af1939004667f80108077002c9f085ad193a0ea468291e9002e0ecc68f85c32512100c2f1403180620f8468040318062002c228845d1a1e345432a855b0076347c2d482330db21b7437184d703aa08f4255832e8077156c1d18d050952135a018c3e11a0201141eb80119a16016c692400b807e0044018800b07c23462005c03f006200ec6738d250022002c23294a907aa342a01dc031007e00ec6878d250022) (ReplayFast.packedGroup 6 0x16e5c9805b075e0ea48174083a0ca0e848334081874a42b203ec7870ade1d3203cc03928dd01d6334821714fe140c542406f80d2103c20580b9147228c42808b7e80cb035c7e4405b9e660e8479a4057a162429c1d28f5280a317c48ba404f8eea0b2c44a4041845e08a47fe403f9e2a030c12382868027348c611400d881e16441f8400ba94600540de800b05d22514092800d069e528c00a853901fa4d6c0d1825f002500361a7800c800300049eb403b80021de201ac0010ef500c600088408047488430640138eaa3c52008ca3305962c2a006c1250169002e1a78078800f160435f833b0336414a002c5a903de0efa000c00b000a16a400085c3002200c42f1800701020032008c013006a3bac0008005002600d42e1800b0b5200442f1863700d2008c14b403581020014000800b0b52170c2f18007001b001420785910002170c00585a9002215142a0853f07b2102c20185e1189900060008d910002004401a8001002200141f18e55008e004c7478e9f001600ec7458655001a11b4a808e870d8600fca098d5104fa0bdc71c403b800200441f18e55001603743e88805013e00ec6a882ef1c3500160008011000a0144000800500ae3a62002c04f0016010401880051cea362c04082f51cde352c0038e61012a31cc40740078102002c32a846d09520f0400384350042042497482650739001600280108083013c0098041001615142a1808105ea015c77c8d6d08c6016c768846d09520f0461d810907fa09b202dcdaf013e202c3ea80dc80af0ec4027c00b0a8214fc0278057194e020417a8ccf1942118c04287d5105214540bf82f31961015e02b82bf0021015e009800102aa3a3a027c03102aa00c4008800b018a32d2020c3b11dc900c6009801107c6399a009c0130082013c02d803119a901061d68040809f0044024806f0027000402d8cbb002201041d68e990e2e002c2d480e30b220124009845d06ee043c25c814f009e075c05985750bd611cc0a8835109d6015a02dc3af008300040088051002201f402082bf1969010603e83b31cea00c62e18112802700440098031008101461f18e54802700c4009403587ca3a4a009c011006a004c0008d5100220124a56403581c6004e1d78ca08003000403e80110026399c02887f10fba0fbc0328dc8802700441ec800100261f7c3f983a11dd6536c756401380020e941f783a100690006041800b000211b403a82330d8600442a0853f07ca024c02d8eff1c4a052c6f48d7307de118c00987e0812700441f28083074a002c000846d00ea08cc361800d03aa024c1f787df0fe6536c6608eb3029600fc6ab4093995a377c0a5803f1a6d020e00580750b5201f402887f10fba0fbc95b8dc880eb055403a83a3074a335203ac07d082d016e03e8e7b074a336a000c07d000200440058e6107463b447128ed51baa0fbc3ef87f329b60f64753405180220f640418e7a801b0f64008400180220f8c000400580a208ac0054001800a00040068d4a8003016c00294d1101e201c3b687dd07de37242a2854303aa39d42db80010721016e0028011001a016c226807481030f94008400d801a00140a68e66801b0014008800d08820f8c03ac3e51cdd0036002800d100e1f7403a407d87c6004203ac01107c60fbc6e4801100cb0ea438b8cb4801b0014008800b0a8a15042a194d10842107c007800d0ade15b41c887df0fe60f2c02d93670285016e008804187c6352a002c3a100220014224804107ca3b82020c00508921144020803b100e1f7402d4041802201041f2800b05de389a020c01107ca35a2002c0050fa21d0c40283a507de534403240058a82150c0208421083e00142b4837a8083201c3ee83a507de0104032c03500b70e8c1f7800b00b6540c712814b1a6d016e1f783a5195a07541d18cd48083201c3ee83ef074a002c1d1804119aa38946564041808a201c3ee83ef00221c5c43f8de8806b004466487171bb1004604083d700b60044049854508021034205807d006a01646078a6305a2310201ac05b081601d2008c093002200d42a0853f01be0104032817d0a2a209441488050faa02546f280811d3e001c76a4065806200d40058d5100ca32841d88d6d00a716a49554041802200d4018800b00a601046b68d731bca059c3e84041802200d402085450a82150c29f817d0a2a209441688290e861db43ea8e6d0aca0e44006811881bf024c01a801101be019474983a31df205bc3a187d11bca3bfa032c05b0abe020400583f900ca482464b922f066a07bc2678c3d0d661a0a06fcccf1b5200d42d380df01260044318803481bf002c01a80df1df216a495b823b1bbd037e00884311dfd024e01a80df020a118c2288ee11d9a051c7498227006a041423180df1dc2114476681471d260044112816f01261f920b7c00b07de38946ef410581be00c401a800b1ad2358c2248d5d028e35440298d6d020a20940b3c74307de389469b4147800e0202082c00b006200d46b4843f06ee150429f82330d86145c0c082751a89037e018803508ba11546b44081810206ca04fc45129a1020602d851b00fb016c2a28541080210342058a67189e0b3c5a6405b80b6150429f8545189a10140a38a7c80b7004400586630df615140da86f70a7e06bc27e83d70a42149c02d932300fa020461f8c6b02ce)) (q (ReplayFast.packedGroup 6 0xa34411811f0d8e043405b8768801b001473885750c6e0a34143800d00ee02dc1f183e502aa16a417a805302a24adc35a8ded051e06e407586c304b6008c0168057047e0a543c2884b0c1a0dcc231821e80af12cc0fe806d0f0243a46f991708047015c2599065214e426c01187ea80af020402b81310b3e3cb40f98f468263015c1d2859f211a07cc801408181023d3a006c0051ce215d439c800b081e0a3414380770b524bac0068131256e0c4c35a814f023e37b20a7c14f0c5602cc0ba819483f33cb42338f5481f34dec30580f9056d07de0fb8b4116ce0b4450e41f780b229e20f8c6470b3a1524913861d109200c4402868f0845026e287861f013609420f7d43b000907ae11a82311ea5078e155805e83ab478402f419192ca06449ce41c987a6476a0d9c7370d4d00d601a883c82cf0bc41b6412f802a3b22089c4d1022501e62c181b2807b04bc01e405d8906059a01cc03900b900b60238078804f00b401341c58aee094a02cc4cf00b106f600a8590832718a40c941b98dca18620d9c573061102460488262823b047482d90370892413a08ed4b708c6415a06ec1b301ba102c5b740dd837203745bb811d166e040454f825b1236245c0d98637081e4d1c511411d823a06cc207879a823b03745bb82470366047496e40dd836a040454f8b47037a071459b832b01b907160de81b90d6a0d1c29a41bd8a9e36840dc8b4702022a7c5ac850d259e20cc3b88919069a114c13c81bd166e066467441bd869a090c35a81a70ce905be0b787ba837301a458741019cb2001206ec5cb16de498c2078a23009e172c5b784b916c6100c7c58b6f020211ec40b8b77267e0372080c1390066531402085bb020104765a3811d153e102c0548b6e823b033c0e68005123204741a59386836b005454341b396e62d1c1688015144506be1a594588343284c59782d11669065e67880b080cb01947a74185a0a647448628dfd2309060614e8e012072117c8cb403d8e363f0c01e900082e32db45a29079257d05be41c93bc82d711b497582331cf20c4c2f54167a5d6170c2e0826506c251ca0a3c2bb01b22b2a093c20708250316a3287fd1b7102f60238820808b011402193b680b3146402c404183ca049c10540199ce216ac95b92bd0bd218fc32081310e1a102c24f86e7081e47ac25c83d507c20f8c1bb85d3000a096c1468289064e08dc18b80c523d2135ca3980190036071414f934f0626382428f82a7017a051c32b8041095a059c2328621076e3b24039817d1729059e35088730f8641bc1179414828f103c3de86f301f61e0c0b2866b0f322dc2062c28d05120c5c1bf848308d6051c0b681710189051ea5086c082830bcc09dc28d0009046e77d82f8819b048c6f640cb84d217ca053c4470ab1028608d920281070f8c14640618b4a167486740338c520a3c31b814901a2022c002825b00c20c9c05384090066012473882e506960bcc5f68ab5015e050405080cd010608143c0878d019640bca639012819708143c2884b019610fc393839b08be0a048cb922722f5020e057909b214e47b4041908121520da42de81f101de192422f811705b61d94365883f214617c41eb909c819b070c1d0823f210642cc18c9002814302bc12d828f019a04ec10287810f121e343eb837b081610fc14e862f030a051c0038c0b0142119c8234147a1f6531c8d3413ba00e432c18c9084819b45ac85090e50d6e0852065c2050f021e243c6876b282203bc86b94c7222d029e20780b280c30014314833300920a32014c0151411007e182805e802307ac02f4005802a01840148a271e2a00440de80a70aea007c00281510b8a1ad49f5401f814e15d478a8011144e007c55a819724d24fac06680ca803f029c2ba8f150022289c0308017003e008440d825701970d0c0d040a780223c540de830280233c540348011055a01a40088b9d027601a45cd80691456078458085df0195004609d8069014e2c3c588866b00d228340ef838b002213240dc883510da08e457e40a7828e059c09d8069036a029c4378010814f062c6d880a6827701a40d784bb036a04ec0b5814702ce0b2c517816f0022062c05383870bbe1314a27416f83c61a920b5c13b035e06d403484bb02d628345878b11160e077c099816f014e062c0938011098632942ac92630cc620d419387b124e20be20b7cf1500d202a40ad80110f92101c40a932f160504ee03481af02d63c540d980a702760604588413b9e2a01a409d816e836b01a457e82cb145106ce2688f15144e00a409381e52a12493c0cf819724d243d49a980cd29921c3440b825d00920aba09dc4d10856289c03081670152029c09381e52a12493c0cf808b032e43d409d8823038e38120d7c0691e2a0ab40348b9b14562c041b28b82830302a40b7c40b0021059e03481f91739051e0348a3705962e6a065c4c9019501060208f2d04463cba0a1c7150391046639b87290d3d00ee9b4803a822700542c886bd0b861472084c31f0b9a287a082c73b264d038e0fb805e81bf0b7420940dd8a022da206bc33f05c20be2062c769269d0246048832480df103c0378074816b43243a99188813f401c23390ca812b01a42ae875322ea46243c88f808027025426084cd002629ec15c8be2812b02542628be6812b004c53b82b917c1024e7b2880d10bd) (ReplayFast.packedGroup 6 0x5403a403f802a00fa084c015021106f60de838c845300541b54227802a0b7a112c01510e9074e00a81d2844700543bf421f802a1c0210bc0150c41036600a80d8805f00540174215802a2de207fc01501fd084e0de8506835300540d440bb802a02ea108c0151435083e00a8a0e840f00545084205802a27e2100c015142907fe00a8a2a83fb005452741f9802a29320fbc015142507ce0de83be83e300544fe41eb802a28ea0ebc015148d074600a8a3c8387005452041b9802a285a0dbc01514a506ce00a8a82835f005453b41ad802a28620d3c01514a9068e00a8a5c833b005450f4195802a29120c4c0151449061e00a8a8a82ef00545244171802a28020b5c015140d05a600a8a8882bf005452b4151802a296a0a7c01514bd048600a8a848217005453040c7802a2872042c01514b1011e0858b6b04d62d92004cf79008e00e42ca80851ed6054479080690c763d1c00487851096489c1ea8f6e810b3d1c034804702420ddc0a88f21008e00e406387890f161f5c3a9802b235e053c7ba83d70ab63de40428f6e829f054479082111ca6118c0a7415182a20f8c7b541519e8e011c01c823100d23de41ac878510960f64a4d8f6e829f3dec0c383eb1ee1011e7a385eb0c6e3de40348005051a0f8c7b5804707b218447b74121807208c47a340c78b36351c0638f208227156ca39400d87ca003491c803b294d003639c840f0b2212940068642807300e404b813a807300e47ee40858b3e1fe4428811280730f8c89e91650b3e0f948af83770072459c0908151243e053a01cc06907ca457c01c8187041e425a01cd09722ca167c1f28377007200ac0a581d08073457c1bb80390f121f5c04290f108aa0fac8ac403980720afc7bb415180d20f941ec915f229a50bc8b2414f810a425a09ec6ab033904d630a8ebc826323c463e83b11265044e00a89e4821b027c04a822f021a3e24799845f1f01027e04f8155012a044c118811b8e42070c5ee41138226070c9608fd48227044c960901682274b04875409f8446027a086c1c30f1d027e04a81550452043204ac095013e4282086c1f91e91042e26c910d04d6140c55040f79536192c5a140f383d64eca067c5d90bba0372059c5ab256d02b60e383070555027631d800a812b070c800845f215101be04e857d25a501ae05981d70c5605d2029c02d0409008e11f8370802717ac00d809500ba014c00682f505d20bcc00a85a90aea4adc1198113087e01a4002806b051a1e5c0118259002604241b39507015a01bc19e850f067102b6862912720a60e3c936409585e64f2c002405385e6014c0f2800d05ea0bcc00d85a904264a6c0d1927502d217a411980d104e20d7a02ec73d264d014e29b81a6808b0114800401b8036017400a8591097216a433185d300a64bac2ba85eb1ce216fc0db82f5012a1b1c179840b0806001409d80230e821e5c05b80ad021206cc15d8559106a21b4350804f109d0256189809506dd026e54a82b51401017600282f3050d006e115805d003605aa04ac00d07ca5284002403b80760012006c1510db6003201dc34d00190076034945c801f169c13f921904921e24007875f26a1002e00e8b5700762a740c58b6d012a2d9c27f8015144207845a2800b16ea037472184c90cd620d443682391655002e01d800a812b00ec54e8169012a14a4109409580762a741a58004807700745ab80151442244c48781d900762d8406e84bf012a2cd40678b6d0a1a390c419877101362dd45a28ce9000a025c5f640cf81ba2d143988177012a41e459a803b16c21a2c00e8b57097e005451081d906c61d9c10687cb16ea198c3f68201027a2d9a061c34d0009025604a8b7500762d8406e868b003a2d5c25f8767168902560028015012902060ec84a1249a026a01dc0dd002a28840ec8b4500762dd400e8b570a2219ac19b86990df2132c106403b826a2db400e8b570076132406e403b807602045ba4095a8ce030a040cb6d003a2d5c0348b0d069a143400a8177007e05c201dcb6d0076128441e87cd02b62d1201dcb6d003a131c5ab401d803a2db406e84cd010200ec5ba8b45003a3fec5b64081800a2a74013c537004d00ee3498004803b20045a28015144200742008b5101822dd448981df03162a7428481f701ba03d4595401d83f6062c54e8801003a0012013c0b9035d007612d8b4516ea0cdc395843f06ae005451081d9121e02545b3815f0d5200741e4824503121dbc40e930728ca10045a880c103e203cc01d401d8a56025c2008b5101022d8426784010a564b5471e87050e0e173c1508027003a33ec1bf83e88103127404040958a5601642008b6116a20206091838509aa037426291a08017002c54e40779c0e0a549e9903680d70a1c002405780ae053402b81550046001414683e3050e091c006806b07ca0f6405b807724021da40e3808102160be2040c3f509ea12641be86f501da437203bc005050e091c08d92b680d70b240024057800a0a3405c8005001a008c146828707c6015c13b8033048e100ca6283e5000e01da02bc033000a0a1c123828d07c639c4011862900d6003409283d908060f94a629495081e18dc02b84b500ee110c43b8645157a078424540778dea06b202bc0c9251a03dc04a86f50711008e00682e90b5218a40358005256e480417a81c7019e))) (q (q (ReplayFast.packedGroup 6 0x1a1424593791835001e02b8081069a0bc4201840b006a012412d800d07ae0f3c1e887ab0c52008432094c50076001c25c802307ea4d7c1be8341091604ba011c43309560c72003c25b00920bc420194c500761904006803d069a0b942058035000e01ac019938527ce1c34097822f013e008a01dc40b001a135c064803303d24f9c02d81850822010417e4021801a0f3c1e887ab05120f5c02b8081069a0bc4024825b081616bc01084d70192048c003806b078e08c42a94021a94e0f441eb82e50816003409c81c52542008401d81552482017c0354021837a008410c876881030bc4024800d0a4209ec24d816707d2055405f842f079e015418387aa80af00341464049801a1972015cf9d0152026c8d44025801a07bc01680178522073a006c00d00921c5c1718088801b00c400680050c82005c01282830325005e006840b00ad0036205800d002e0f8c0ea80b0801b005c1f283e30202003401591af00d70bc4179800709360df2015c00d00d5005e080800d002e00ac035c291014200b6a2380308057005c1f1814d005a0f9431b806b00d20a8c0a180f308c6020200bc14d07ca0f8c00b812100560012035c7f7026100ae12d802d0c6e0bcc151848f01e611140cd806a802f05140a9808707ca0f8c080801702621c2401580bb05060a84018402b816e001200bc40307b20f941f18101001a011c07d816d25f2134401880d1002e02dc1cc835300550346006830704da4b7426e80d081af173c02f40d1805602d6091803080a318dc05a80d1047e014419140d18aaa428205fc4ef04d902b655b896f17e502a61d983a71f19029605281510366171c0d740a59f16053c240815e81373e941d491cc81131da4018401f81a2007a020c6cb08ca0102040c6d107b9017602e85eb239901f62699326804b009496c4079866204f203ac5a31109019e0df80ac809f186c0854045866e03c2020c5a1243201f4981403b8252015201ac0d9057601140a3403183f6013c01d840b021200c415982b5058605da018c0050062010403a81fb08160424027828702c6205c01d835d01d208ac15c80bf03c22c9493b811100f233c49ec819700ce4d4c25c826d03be22640ac8133006901e601d807503f603a415c80810c4a102c08485730afe084c391804f102e17441c184cd277220d441888150ff6029403c8ee881030014018807503f6013c146809702c6529c01d821d00be03a411582b90e4a2c94040808928aa541c1908205168205640dd8509031e0424921810f006207ec03a8163000a08ac28480e903b2013c392803b017e0a3404b835b24ee0b1c0ef811100e2082a044c005006201d40fd8163007603a415c828d050e08dc205810901720232040c03b00ea07ec10e805f01d20ae40188163000a01041158287046e529c16a82e9020e16bc32f808909f62d043548081043e102c0b08109062207840b740818d7209340f940758bd6020401d8031000a0a1c146800d0136052420580a9056a15d46f6928700e902a60028031051a0034054407587ca0f6497c80750cad027e2e993490c7e1a140d5409b800a004c0188287051a0be416a800d046e174c04d8111013e172c054c081040a08ac02785d3021213347fd822327de2c9204fc04f00760acc15a822902ee1c9410482ff0f661ebc3cf8869053202ac0db84cd080e042204dc5750c7e013c002801300620a1c1468ded01ae0be418d92870102174c020864103561a14072809b040a4cb4119409b813e1944255810c809f00ec06e804f0566053a040c00500620b22020c0050062020a01dc08103f6070c04081fb0062010401d81d6808302040ca84cd0e5e01042ef8031000a07ac0558873051a20e425080b903e102060fd808100820b2c0188005009e100c5e780c100e606645ca4081831e0422020c09b151e02041158b17041e063c58e81e101ba13349dd8835107a20543d887cd03ca049458993ad24ee0cb41cf8b1501f2064402081de813702041158b17031e02a458e408183f600c401dc03b02c500c604d803103f602042058b1c8103026c0028031069a08ac0d488ed11d2083c11a821501020372018c215046a074401882b9000a0d341144235813600141a58204842b026c002833f043d074604d8031057a0ae406e88f711e60744040810883a3026c01882bd0816002a018c09b01ba0c9c002834b067e0d341028201043e08ac398803103b61f149d6418f881607ea018c0dd00621a34103409b800a063c0d4834b067e0d3404d81d10596013c5598229178e0854119c40b021108564a9894f0103133404041d1813600141a6834b031e07c40e881d702b6076c3e5883908164d1408441c38816070a04dc00506960acc04d833f056a07e41a68229029e1c940c7832702ee1a34018883110f604f410a85cb0212133425040318d560d743db803105264cea102ca8f152a0ae4102422b96922c8c15c8188843f2cbc58a82b903ed077e2978210830f0f5412580da82d7002c10282d1152904860048235007103de07b8b70817b042c0c38327017a4c5c09040bd81fe102c0b4404583be05aa016c0bd005a01120e9c1d3043e30ba0e7c2bb257e524c5a48a95039e2cba035c2a3091e1b2c1ee4015802a01aa04dc0150135064600a8190834300540d04147802a051a06fc01501bd049e00a812680eb) (ReplayFast.packedGroup 6 0x8c02793cf0d1604fa001c007002a134c7cf91d504ca009c20092168003007459f800b00a2015c0008b49002a2d0c2668201057a2c5c0348b010a5a20d43f480070032000c1c1839507260fe41da81b106ee51a40f9822126fd0076028805700022d2400a8b4304020784240400180020144100800b003a132c2628b3d167e062c01393bf00b22a541c18705168210047848b3b082a031200ec00100ca01ac59f800b003a1814580805100ae1cb4100818b152a135459e866b0a224f3c439886b10321fb4430809300f20af45a08b2f162e146c03e406b80ae001c20086ad00cf02d48d140658016000400e86050402014402b800709a6100459d8027070636e43ff87e910da0ed41bb82a9078d009e26981ed027212d471e90f50d2a146c29581e6803b0804005805100ae001c39684011676185c31e885510b6205440182b11b722cfc00e84d323a500761c1805100ae001c26583a1167a01fc8c940019686002c0288057099a080415e8b1700d22c040f086c300da20d4436872d00023b9c37e861300321a7406992db00ca4c6411b8027011900060348b010002396454a40019686002c02884cd04020af458b806916020784361806d106621843b8883111ee0004a238b2e8003143c301800128be00740ee400381ba0264100854f099a023c0039397057a20d44188b170fd2207406980690496019c1dc83bb000601ac5a08095013610fc268886481372cf427f91cd0bda0d140a58b2f054a047432a8e48812b3e7c04a8fa4813308042a78071000e0af458b8067000601ac5a080b10262025626884ff1679024e34584bf069101f612382c4803b1a243438ebc80031edc39982510d560c3483180010662517c369927b0c9204d200dc68d0bb6193200ac531000a030c400873b03160d8412a8e3b05161bac07e86b1020a158403e8203050e06341f480b7019a006c00a814d00aa00740e5408f8bbe021a045c11b0c760602044c401036d021e067800a8007000c0c3400b8006002a040c003034101b600180a680d7000c06f40678006049a01fc003007d0196001822680c3000c112405b8006074a02bc0030de10156001809880a3000c0da404f80064ab2026c00303f901260018c14808f000c0d14029800600a2020c003159900f60018bf08077000c61a4033800630aa012c00302d1008e0018c248043000c61b401d8006402408e82310139006600180da801b003400bc003002e2b341658028802f0b3c1668170801b000c0b540078bd6000e0068141000e005c05983d507c2107413c80210202102c0068019003a053409d82e5004603cc222848f0d9612b407680bd0bbe13640398e9b00063e52011c019003a12e4003801701660f8420e827900420404205800d01ba088c07d80a302ca01a444b866b004a2dc200ec007002e02cc1f0841d04f2205c8f080210202102c9c280c9085a03ec7ce4019800e005c05983e1083a09e440b94a723c20084080840b02564d4c00c92750b2600ac438842d008d006601880170256001c1bf800d01660f8409d82e508d6006413694a707aa13cc0a98145097210fc20e827923c20084080840b25ba0074127808f04b605d407580230446011c0e4806500c24fcc4174023801a3c7431b80f3088a123c0a180e10d960bac0bc82db0bbe448a00cc1c70bae019a00bc021000e003401886292402047c0e381cd0032008c00b837f08d61da41f3813a804700340a04019801a2fb40024017801a04ec01880210c52047c25c8101000e102c006801901ba088c07d80a307c20594002866b067e005c5b8401980620084314811f000e006402f4021800e0b8c182804d0111000e31b80e1244e21243ed80d50bee000c0068637244e17c4426832310a63efc7e78fc90cb63eba003c007000900761278352800f0404024800d080600ec21f812b092200c4314803d0046001c01980b1102e017c171808b26a608843d040078806001c006828919f600f4011821b06de13f4146833f064e00ec21f8021081600d412d86370972134402081191f16155c027883510da00742ef80ab0159007656789ab003a2ffa020c00d051a0c9c201840b0082224c0d940418bbe2fdc9bc80a517de304c611807315fd00f6006800705120dbc27e828d067e00ec0108403081600d406e803d0972134400b822316be242c5948b4f1686030407a403d81ba100c003800d051233ec01d812b007a10fc010804904b6102c24b841500a2133407b403b800e0084205800d0a760dbc1444021801a2fb2003c00d000e0fa427e805701020d34178804904b6102c31b8021007604340c0809501ba3684012806d16522a6c1378b4280770d3417882e50806096c205837d004600c401988170aa64e14118823f0192461a019c4030046096c006803301260bf49f3805b01de08fc11783551e45008e00691e100be15d4a628795251100860068289000e0fa402b8081069a0cfc1788049081612e40aa84d700aa008c1be8217068200841c18487025d008e0a984b909fa008c06e801716522a6c5a1826f16e1008e011843309d2069401840239e6e08bc3744021801a0a240a28153011e055425c800707d2015c040834d067e0bc4193840b006a012412d837d042e0d0403985df00423cf478787cf1bfa0a8a010c4b9081615d431f864104b2008421281128043)) (q (ReplayFast.packedGroup 5 0x143cb8287288e00841ed829b23c2099c136810302ea01ec2af801880430004174801b020201a40a680770f021e3425c8031051e511ca06802100aa003c26a86930445008680a87e71a9e3cda00ec08f00a1006e002801b0202000e00080dd001600c4006800f010e511c0ed820703ee1a34195932d275a000c0ce401b803a08dc00d8001000a0b2c16681ef051a0cfc5f68010803b006c144800480371c5c0114015869a528409682f8802300a402680250f72011a007c2cb05a2002a001c01503121f2443681db011e171c1548211008a06b402c80c680030144001800100b6003c0008365002200f2007c14f0202011c0018151099a000401a8f5f106a21b400d81768007000403480150006003c038818b03da00742ee80730216069c0b881ff0a22001c0a784cb0cd600840af83bd10e621ac40c87ed10c2024c03c808503f205cc60081e2804319ac0f684d3027251ec8ea401d803a015c00384d50316003c00a800100e600ec0a7805902be0224262838500cd00760078001000e1354038852b005610042e7822c801f003c001814f00230b3c000400f803a0554008801d00420ddc07380410066003c02c852b004e01bc1f4400f803a008400880410066015c0038003000201a400784cb059e069a007d0c720aa3fc48e98dfd23aa0bcc01c817b001d01061718057000e01a40208c19218e41546fe91d5286a09048e14041887e001c0348401192e109a008c01d000e00040258010803b01040a6801c80830074003804100020ddc058840101ad007600e8057000e01247d28f9f03da4f1c2958c188093001c02b8f9f1e7a001400081ed261a055c024813702fa05fc79480090506038a024c18b03da4f1c2628ac68083001c010801d00ae3e7c2658f851f560f847d2801526ce3eb4365812b184100ee08580850a1205c2010c001003e015c00381ed003a00048c3814900423064927805e80670afc0134021829207b4010924f0047001c02f4021800e017c0a482e300c61c5c1108141087900760aa80030002177400e855b000e3e9200ec0010006005400380ff0bba3eac36886cb02420bcc7d64003800600cc20080490a36011c0008073002a00840c58041000e015c00e84d309aa008c02a83850a2246a464b8fa4803b000c019851b00ae001c01d818b008210040248047000201cc00a8021003a015402c8023098a0e147cf8c972345007628884cb00b9000e02b800700760054010818b00821424001805509aa1364023800100e614ac02e8fa5080213140738023004e070490b82bf0afa4d52001c0150042141421f84d9008e0004039803b00ae1c9433584cb0006) (q (ReplayFast.packedGroup 4 0x841f2831500a9000e00382e506960d3400080030046014400e8061001a004400c800b002a005c33586cb02b600dc07787cb0f8a1dcc3db8b7d022e33a499d8de70ec9000e1a5800702aa067c00d801f00050026041800880470a3c018400980120242010c0090dd1006e00485528033002484340178012434200ac0091ea10046004900a8017434c004c0050032006c0058011051a02e4018822f022a0024009c001001a003c166832b00990046193800b00360d2c19f834d0002005c030800f059a076c445804d00221f2c0ae82370ee60a2404b81830086032c00380f2801700640058023051a0a1c05c823700021cd400982f5007e003401080150101004e011828d050e08dc05c801900360be400983e3004a00c401f80b100424784292811e804b008c146801905f2198c06e8001017212e401f800d001e02040ed820706561a341064023804602e4141834d067e037400580010e6a00c4030800d0102003c96d815b040e06e40fa87c480470a2411b8bed28760cfc010c00100c200343dc8080803300641f182e502750066003803100325034a2380048033006c00c82a305ca048407982e9088a1b341738069015e014c3c3885300ea08bc1188f988033001c172800b00320b9c174803f0116503424b802e803300c417281530202) (ReplayFast.packedGroup 1 0x5003a000c00382f3005a00e40008101001e004c006832b03ed000e0038003029a052417880088007000c14683e300060be4016940d051a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31395 : (runProg 6 (evenMask 217) (s31395,get4 s31395 0) p31395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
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
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h104 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R Z7043 u82 82),(R u1 Z3 1)⟩,⟨Z887,(R Z4757 u96 96),Z887,Z887⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5662 u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2755,Z6330,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z201 1),Z3876,(R Z7217 u82 82),(R u1 Z201 1)⟩,⟨Z1096,Z4898,Z1096,Z1096⟩,⟨Z2175,(R Z5862 u124 124),Z2175,Z2175⟩,⟨(R u90 Z3011 90),Z6567,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4229 u84 84),Z7396,(R u65 Z441 65)⟩,⟨(R Z1364 u28 28),(R (R Z5197 u84 84) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2351,Z6063,Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z6696 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z691,(R Z4456 u91 91),Z7756,Z691⟩,⟨(R Z1762 u100 100),Z5324,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2532 113),(R Z6176 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z6843,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,Z7118,(R u65 Z25 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4781 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2105,(R Z5737 u96 96),Z2105,Z2105⟩,⟨(R u63 Z2826 63),Z6430,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3990,(R Z7252 u82 82),(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),(R Z5072 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2203,Z5959,Z2203,Z2203⟩,⟨(R Z3095 u28 28),(R Z6596 u118 118),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u90 Z491 90),Z4254,Z7611,(R u90 Z491 90)⟩,⟨Z1496,(R (R Z5220 u84 84) u124 124),Z1496,Z1496⟩,⟨(R u102 Z2379 102),Z6092,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3263 127),Z6720,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,(R Z4532 u96 96),Z7787,Z719⟩,⟨(R u36 Z1820 36),Z5394,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2548 49),(R Z6214 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3546,(R Z6876 u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,Z7142,(R u1 Z42 1)⟩,⟨Z1045,Z4809,Z1045,Z1045⟩,⟨Z2137,Z5820,Z2137,Z2137⟩,⟨(R u104 Z2902 104),Z6516,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4044 u124 124),(R (R Z7281 u82 82) u118 118),(R u15 Z309 15)⟩,⟨(R u24 Z1194 24),(R Z5136 u124 124),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u36 Z2247 36),Z5999,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3175,(R Z6624 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4304,Z7696,(R u92 (R u76 Z599 76) 92)⟩,⟨(R u90 Z1532 90),(R (R Z5263 u84 84) u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6120,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z6747,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),Z4648,Z7833,(R u79 Z745 79)⟩,⟨Z1891,Z5416,Z1891,Z1891⟩,⟨(R u113 Z2622 113),Z6242,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3602,(R Z6906 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R Z7172 u118 118),(R u65 Z116 65)⟩,⟨(R u24 Z1079 24),(R Z4858 u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2153,Z5843,Z2153,Z2153⟩,⟨Z2961,Z6547,Z2961,Z2961⟩⟩,⟨⟨Z390,Z4180,(R Z7351 u118 118),Z390⟩,⟨(R u90 Z1268 90),Z5178,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z6027,Z2318,Z2318⟩,⟨Z3219,Z6675,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z634 15),Z4356,(R Z7728 u118 118),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5300 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u104 Z2498 104),Z6150,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3380,(R Z6791 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z767 15),Z4696,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5495,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2669,Z6280,Z2669,Z2669⟩,⟨Z3647,Z6992,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3701,(R Z7049 u82 82),(R u1 Z7 1)⟩,⟨Z922,Z4765,Z922,Z922⟩,⟨(R u104 Z2066 104),Z5704,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2775,Z6338,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R Z7226 u82 82),(R u65 Z225 65)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z4902,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2179,Z5867,Z2179,Z2179⟩,⟨(R u63 Z3023 63),Z6572,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4236 u84 84),(R Z7459 u118 118),(R u65 Z450 65)⟩,⟨Z1453,(R Z5203 u84 84),Z1453,Z1453⟩,⟨Z2358,Z6070,Z2358,Z2358⟩,⟨(R u127 Z3251 127),Z6700,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,Z4482,(R Z7761 u118 118),Z695⟩,⟨(R u36 Z1772 36),Z5356,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2536 113),(R Z6194 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,Z6847,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,Z7124,(R u65 Z29 65)⟩,⟨(R u24 Z976 24),(R Z4786 u91 91),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2110,(R Z5742 u96 96),Z2110,Z2110⟩,⟨(R u127 Z2841 127),Z6436,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4004,(R Z7256 u82 82),(R u102 Z282 102)⟩,⟨Z1181,Z5083,Z1181,Z1181⟩,⟨Z2217,(R Z5964 u82 82),Z2217,Z2217⟩,⟨(R u63 Z3127 63),Z6608,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4268,Z7624,(R u90 (R u76 Z499 76) 90)⟩,⟨Z1502,(R (R Z5243 u84 84) u91 91),Z1502,Z1502⟩,⟨(R u102 Z2383 102),Z6098,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3267 63),Z6728,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z723,(R Z4544 u96 96),Z7791,Z723⟩,⟨(R u36 Z1827 36),(R Z5401 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2569 113),(R Z6219 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3557,Z6880,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,Z7151,(R u65 Z62 65)⟩,⟨Z1052,(R (R Z4827 u91 91) u96 96),Z1052,Z1052⟩,⟨Z2141,Z5825,Z2141,Z2141⟩,⟨(R u49 Z2921 49),(R Z6526 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4130,(R (R Z7285 u82 82) u118 118),(R u79 Z334 79)⟩,⟨(R u24 Z1198 24),(R Z5143 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2254,Z6011,Z2254,Z2254⟩,⟨Z3189,Z6654,Z3189,Z3189⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4320 u91 91),(R Z7703 u118 118),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1536,(R (R Z5267 u84 84) u96 96),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6130,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3322,(R Z6754 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z749 79),Z4664,Z7839,(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),Z5447,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2633 113),Z6255,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3616,(R Z6913 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R Z7180 u82 82),(R u65 Z127 65)⟩,⟨Z1083,Z4879,Z1083,Z1083⟩,⟨Z2163,(R Z5848 u124 124),Z2163,Z2163⟩,⟨Z2976,Z6552,Z2976,Z2976⟩⟩,⟨⟨(R Z400 u88 88),(R Z4193 u84 84),(R Z7360 u118 118),(R Z400 u88 88)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5184,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2328,Z6032,Z2328,Z2328⟩,⟨Z3226,(R Z6682 u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z648 79),Z4366,Z7733,(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5305 u84 84) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),Z6155,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,Z6817,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z788 79),Z4708,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5505,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z6287 u118 118),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3654,(R Z6999 u118 118),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z7057,(R u1 Z13 1)⟩,⟨Z935,(R (R Z4771 u84 84) u91 91),Z935,Z935⟩,⟨(R u104 Z2076 104),(R Z5726 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2779 u38 38),Z6346,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R Z7242 u82 82),(R u65 Z237 65)⟩,⟨(R u24 Z1130 24),(R (R Z5060 u84 84) u91 91),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2183,(R Z5871 u124 124),Z2183,Z2183⟩,⟨(R u63 Z3036 63),Z6584,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4242 u84 84),Z7485,(R (R Z480 u12 12) u26 26)⟩,⟨Z1473,(R Z5207 u84 84),Z1473,Z1473⟩,⟨Z2367,Z6080,Z2367,Z2367⟩,⟨(R u127 Z3255 127),Z6705,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z706,Z4496,Z7765,Z706⟩,⟨Z1791,(R Z5366 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2540 113),(R Z6199 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3501,(R Z6854 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,Z7131,(R u65 Z34 65)⟩,⟨(R u24 Z983 24),Z4794,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2121,(R (R Z5748 u96 96) u124 124),Z2121,Z2121⟩,⟨(R u127 Z2850 127),Z6448,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4020,(R (R Z7263 u82 82) u118 118),(R u102 Z288 102)⟩,⟨(R u24 Z1186 24),Z5090,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2237,Z5987,Z2237,Z2237⟩,⟨(R u127 Z3152 127),Z6614,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4286,Z7631,(R u15 Z525 15)⟩,⟨Z1510,(R Z5251 u84 84),Z1510,Z1510⟩,⟨(R u102 Z2388 102),(R Z6103 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3271 63),Z6737,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4622,Z7795,(R u15 Z731 15)⟩,⟨(R u36 Z1834 36),(R Z5406 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2594,(R Z6224 u82 82),Z2594,Z2594⟩,⟨Z3575,Z6890,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,Z7162,(R u65 Z68 65)⟩,⟨Z1070,Z4848,Z1070,Z1070⟩,⟨Z2145,Z5831,Z2145,Z2145⟩,⟨(R u113 Z2940 113),Z6532,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4144,(R (R Z7290 u82 82) u118 118),(R u79 Z344 79)⟩,⟨(R u24 Z1202 24),(R Z5147 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u76 Z2272 76),Z6016,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3197,Z6663,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z609 76),(R Z4326 u96 96),Z7719,(R u76 Z609 76)⟩,⟨Z1546,(R Z5289 u84 84),Z1546,Z1546⟩,⟨(R Z2475 u40 40),Z6135,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3326,(R Z6761 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z753 79),Z4676,Z7845,(R u79 Z753 79)⟩,⟨(R u102 Z1906 102),(R Z5457 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2645,Z6264,Z2645,Z2645⟩,⟨Z3632,Z6929,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R (R Z7186 u82 82) u118 118),Z141⟩,⟨(R u24 Z1088 24),Z4886,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2167,Z5853,Z2167,Z2167⟩,⟨(R Z2989 u26 26),Z6556,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4204 u84 84) u91 91),Z7374,(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5188 u124 124),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2340,Z6038,Z2340,Z2340⟩,⟨(R u63 Z3232 63),Z6686,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4428 u91 91) u96 96),(R Z7739 u118 118),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5309 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6162 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z6833,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4720,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1993,(R (R Z5605 u91 91) u96 96),Z1993,Z1993⟩,⟨(R u49 Z2706 49),Z6292,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3663,Z7028,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7065,(R u65 Z20 65)⟩,⟨Z962,(R Z4777 u84 84),Z962,Z962⟩,⟨Z2089,(R Z5732 u96 96),Z2089,Z2089⟩,⟨(R u63 Z2815 63),Z6412,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z258,Z3980,(R (R Z7246 u82 82) u118 118),Z258⟩,⟨Z1155,(R Z5068 u84 84),Z1155,Z1155⟩,⟨Z2187,Z5934,Z2187,Z2187⟩,⟨(R (R Z3068 u91 91) u124 124),Z6591,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4246 u84 84) u124 124),Z7592,(R Z484 u26 26)⟩,⟨Z1490,(R Z5215 u84 84),Z1490,Z1490⟩,⟨Z2375,Z6087,Z2375,Z2375⟩,⟨(R u127 Z3259 127),(R Z6711 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z714,Z4512,Z7771,Z714⟩,⟨(R Z1813 u100 100),(R Z5370 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2544 49),(R Z6204 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,Z6871,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7135 u118 118),(R u1 Z38 1)⟩,⟨Z1025,Z4798,Z1025,Z1025⟩,⟨Z2133,(R (R Z5752 u96 96) u124 124),Z2133,Z2133⟩,⟨(R u24 Z2866 24),Z6499,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u102 Z293 102),Z4032,(R (R Z7270 u82 82) u118 118),(R u102 Z293 102)⟩,⟨(R u24 Z1190 24),(R Z5127 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2242,Z5994,Z2242,Z2242⟩,⟨(R u127 Z3163 127),Z6619,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4296,Z7692,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1520,(R Z5257 u84 84),Z1520,Z1520⟩,⟨(R u102 Z2394 102),Z6108,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3292 127),Z6743,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4632,Z7812,(R u15 Z741 15)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5412,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u49 Z2598 49),(R Z6230 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,Z6900,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z7166,(R u1 Z91 1)⟩,⟨Z1075,(R Z4854 u96 96),Z1075,Z1075⟩,⟨Z2149,Z5838,Z2149,Z2149⟩,⟨(R u113 Z2953 113),Z6538,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z375 u40 40),Z4164,Z7329,(R Z375 u40 40)⟩,⟨(R Z1256 u26 26),Z5173,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2295,(R Z6022 u118 118),Z2295,Z2295⟩,⟨Z3209,Z6670,Z3209,Z3209⟩⟩,⟨⟨Z618,Z4343,Z7724,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5296 u84 84) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2479 u40 40),Z6140,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3372,Z6769,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z760 15),Z4684,(R Z7849 u118 118),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5463 u96 96),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u36 Z2664 36),Z6275,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3641,Z6970,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3868,(R Z7197 u82 82),(R u76 Z178 76)⟩,⟨(R u24 Z1092 24),Z4891,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2171,(R Z5858 u124 124),Z2171,Z2171⟩,⟨(R u90 Z3001 90),(R Z6562 u118 118),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4212 u84 84) u96 96),Z7389,(R u1 Z426 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5192 u124 124),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2345,Z6050,Z2345,Z2345⟩,⟨(R u63 Z3237 63),Z6691,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z683,(R Z4444 u91 91),(R Z7746 u118 118),Z683⟩,⟨(R u36 Z1726 36),Z5315,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2528 113),Z6168,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3462,(R Z6837 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4751 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2004 104),(R Z5656 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2739 113),Z6311,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,Z7033,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R Z7044 u82 82),(R u1 Z4 1)⟩,⟨(R Z888 u26 26),Z4761,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5689,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2764,Z6332,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z211 1),Z3877,(R Z7218 u82 82),(R u1 Z211 1)⟩,⟨Z1110,(R Z4899 u124 124),Z1110,Z1110⟩,⟨Z2176,Z5863,Z2176,Z2176⟩,⟨(R Z3012 u124 124),Z6568,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4230 u84 84),Z7422,(R u65 Z446 65)⟩,⟨(R Z1366 u28 28),(R Z5200 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2352,Z6064,Z2352,Z2352⟩,⟨(R u127 Z3248 127),Z6697,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z692,(R Z4460 u91 91),Z7758,Z692⟩,⟨Z1765,(R (R Z5341 u91 91) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2533 113),(R Z6182 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z6844,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,Z7119,(R u65 Z26 65)⟩,⟨(R u24 Z971 24),(R (R Z4782 u84 84) u124 124),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2107,(R Z5739 u96 96),Z2107,Z2107⟩,⟨(R u127 Z2834 127),Z6432,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3992,(R Z7253 u82 82),(R Z273 u38 38)⟩,⟨(R Z1177 u88 88),Z5076,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2204,Z5960,Z2204,Z2204⟩,⟨(R Z3096 u28 28),Z6599,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u76 Z496 76),Z4255,Z7620,(R u76 Z496 76)⟩,⟨Z1497,(R Z5221 u84 84),Z1497,Z1497⟩,⟨Z2380,(R Z6094 u118 118),Z2380,Z2380⟩,⟨Z3264,Z6721,Z3264,Z3264⟩⟩,⟨⟨Z720,(R Z4536 u96 96),Z7788,Z720⟩,⟨(R u36 Z1821 36),Z5398,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2549 49),(R Z6215 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3547,Z6877,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R Z7143 u118 118),(R u1 Z43 1)⟩,⟨Z1046,Z4810,Z1046,Z1046⟩,⟨Z2138,Z5822,Z2138,Z2138⟩,⟨(R (R Z2907 u88 88) u118 118),Z6518,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4048,(R Z7282 u82 82),(R u15 Z320 15)⟩,⟨(R u24 Z1195 24),Z5137,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2248,Z6000,Z2248,Z2248⟩,⟨Z3177,Z6626,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z600 76),(R Z4306 u124 124),Z7700,(R u76 Z600 76)⟩,⟨(R u90 Z1533 90),(R (R Z5264 u84 84) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6126,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R Z6748 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),Z4652,Z7834,(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),(R Z5417 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2623 113),Z6244,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3613,(R Z6907 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R Z7177 u82 82),(R u65 Z117 65)⟩,⟨(R u24 Z1080 24),Z4876,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2154,(R Z5845 u124 124),Z2154,Z2154⟩,⟨Z2965,Z6548,Z2965,Z2965⟩⟩,⟨⟨(R u104 Z392 104),(R Z4184 u124 124),Z7356,(R u104 Z392 104)⟩,⟨(R Z1287 u91 91),Z5179,(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2319,Z6028,Z2319,Z2319⟩,⟨Z3222,Z6676,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z645 79),Z4358,Z7729,(R u79 Z645 79)⟩,⟨(R Z1629 u28 28),(R (R Z5301 u84 84) u124 124),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2503,Z6151,Z2503,Z2503⟩,⟨Z3395,Z6808,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z768 15),Z4700,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5497 u124 124),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6282,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3649,Z6995,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R Z7050 u82 82),(R u1 Z8 1)⟩,⟨Z925,Z4767,Z925,Z925⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5706,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R Z2776 u38 38),Z6340,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R Z7238 u82 82),(R u65 Z226 65)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z4903 u124 124),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2180,(R Z5868 u124 124),Z2180,Z2180⟩,⟨(R u63 Z3024 63),Z6579,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4239 u84 84),Z7479,(R u65 Z452 65)⟩,⟨Z1464,(R Z5204 u84 84),Z1464,Z1464⟩,⟨Z2360,Z6071,Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R Z6702 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,Z4484,Z7762,Z697⟩,⟨(R u36 Z1773 36),Z5360,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2537 113),(R Z6195 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,Z6851,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,Z7125,(R u65 Z30 65)⟩,⟨(R u24 Z977 24),(R Z4788 u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2112,(R Z5744 u96 96),Z2112,Z2112⟩,⟨(R u127 Z2846 127),Z6440,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,(R Z4006 u96 96),(R Z7260 u82 82),Z284⟩,⟨(R u24 Z1183 24),Z5084,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2218,Z5966,Z2218,Z2218⟩,⟨(R u63 Z3128 63),Z6610,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4270 u96 96),Z7626,(R u90 (R u76 Z501 76) 90)⟩,⟨Z1503,(R (R Z5244 u84 84) u91 91),Z1503,Z1503⟩,⟨(R u102 Z2385 102),Z6099,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u63 Z3268 63),(R Z6729 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4545 u96 96) u124 124),(R Z7792 u118 118),(R u15 Z727 15)⟩,⟨(R u36 Z1828 36),Z5402,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2570 113),(R Z6220 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3560,(R Z6881 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,Z7158,(R u65 Z63 65)⟩,⟨Z1053,(R (R Z4836 u91 91) u124 124),Z1053,Z1053⟩,⟨Z2142,Z5827,Z2142,Z2142⟩,⟨(R u49 Z2927 49),(R Z6527 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4132,(R Z7286 u82 82),(R u79 Z335 79)⟩,⟨(R u24 Z1199 24),(R Z5144 u96 96),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u36 Z2256 36),Z6012,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3194,Z6656,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z606 76),Z4322,Z7707,(R u76 Z606 76)⟩,⟨(R u90 Z1543 90),(R Z5286 u84 84),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6131,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3323,(R Z6755 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z750 79),(R Z4665 u124 124),Z7841,(R u79 Z750 79)⟩,⟨Z1897,(R Z5452 u124 124),Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z6256,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,(R Z6914 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R Z7183 u82 82),(R u65 Z128 65)⟩,⟨Z1085,(R Z4881 u124 124),Z1085,Z1085⟩,⟨Z2164,Z5849,Z2164,Z2164⟩,⟨Z2977,Z6553,Z2977,Z2977⟩⟩,⟨⟨Z406,(R Z4194 u84 84),Z7361,Z406⟩,⟨(R u90 Z1320 90),(R Z5185 u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2331,(R Z6034 u82 82),Z2331,Z2331⟩,⟨(R Z3227 u118 118),(R Z6683 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4368,Z7736,(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5306 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),Z6156,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,Z6829,Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4712,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1977,(R Z5506 u124 124),Z1977,Z1977⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),(R Z6288 u118 118),(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3656,Z7004,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,Z7058,(R u1 Z15 1)⟩,⟨Z937,(R Z4772 u84 84),Z937,Z937⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5728 u96 96),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2806,Z6348,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),(R Z3930 u96 96),(R Z7243 u82 82),(R u65 Z238 65)⟩,⟨(R u24 Z1133 24),(R Z5061 u84 84),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2184,(R Z5872 u124 124),Z2184,Z2184⟩,⟨(R u63 Z3037 63),Z6587,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4243 u84 84),(R Z7486 u118 118),(R Z481 u12 12)⟩,⟨Z1478,(R (R Z5209 u84 84) u91 91),Z1478,Z1478⟩,⟨(R Z2369 u38 38),Z6082,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3256 127),Z6707,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z707,Z4500,(R Z7766 u118 118),Z707⟩,⟨Z1808,(R Z5367 u96 96),Z1808,Z1808⟩,⟨Z2541,(R Z6200 u82 82),Z2541,Z2541⟩,⟨Z3505,Z6855,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z7132,Z35⟩,⟨Z986,Z4795,Z986,Z986⟩,⟨Z2122,(R Z5749 u96 96),Z2122,Z2122⟩,⟨(R u127 Z2852 127),Z6494,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4024,(R Z7264 u82 82),(R u102 Z289 102)⟩,⟨(R u24 Z1187 24),(R Z5091 u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2238,Z5990,Z2238,Z2238⟩,⟨(R u127 Z3153 127),Z6615,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4288,(R Z7632 u118 118),(R u15 Z531 15)⟩,⟨Z1514,(R Z5254 u84 84),Z1514,Z1514⟩,⟨(R u102 Z2389 102),(R Z6104 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3272 63),Z6738,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4624,(R Z7796 u118 118),(R u15 Z732 15)⟩,⟨(R u36 Z1838 36),Z5408,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2595 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3577,Z6891,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7163,(R u65 Z70 65)⟩,⟨Z1071,(R Z4851 u96 96),Z1071,Z1071⟩,⟨Z2146,(R Z5833 u124 124),Z2146,Z2146⟩,⟨(R u113 Z2943 113),Z6534,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4148 u96 96),(R Z7291 u82 82),(R u79 Z346 79)⟩,⟨(R u24 Z1205 24),Z5167,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u76 Z2275 76),Z6018,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3198,Z6664,Z3198,Z3198⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z4327 u96 96),Z7720,(R u92 (R u76 Z610 76) 92)⟩,⟨(R Z1550 u96 96),(R Z5292 u84 84),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2476 u40 40),Z6136,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3327,(R (R Z6762 u82 82) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z754 79),Z4678,(R Z7846 u118 118),(R u79 Z754 79)⟩,⟨Z1923,(R Z5460 u96 96),Z1923,Z1923⟩,⟨Z2647,Z6270,Z2647,Z2647⟩,⟨Z3635,(R Z6930 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3863,(R Z7187 u82 82),(R u36 Z160 36)⟩,⟨(R u24 Z1089 24),(R Z4887 u124 124),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2168,(R Z5855 u124 124),Z2168,Z2168⟩,⟨(R Z2990 u26 26),Z6558,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4209 u84 84) u96 96),Z7385,(R u1 Z421 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5189,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨(R u63 Z3233 63),Z6687,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4438 u91 91),Z7740,(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5310 u84 84) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6163 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z6834,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4724 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1999 u40 40),(R (R Z5607 u91 91) u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2707 49),Z6298,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,(R Z7029 u118 118),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,Z7067,(R u65 Z21 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4778 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2095,(R Z5734 u96 96),Z2095,Z2095⟩,⟨(R u63 Z2820 63),Z6415,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z261,(R Z3982 u84 84),(R Z7248 u82 82),Z261⟩,⟨Z1167,(R Z5069 u84 84),Z1167,Z1167⟩,⟨Z2188,Z5954,Z2188,Z2188⟩,⟨Z3085,Z6592,Z3085,Z3085⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4247 u84 84) u124 124),Z7596,(R (R Z485 u12 12) u26 26)⟩,⟨Z1491,(R Z5216 u84 84),Z1491,Z1491⟩,⟨(R u102 Z2376 102),Z6088,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3260 127),(R Z6712 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z715,(R Z4524 u96 96),Z7782,Z715⟩,⟨(R Z1814 u100 100),(R (R Z5371 u96 96) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2545 49),(R Z6210 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,Z6873,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7136,(R u1 Z39 1)⟩,⟨Z1031,(R Z4800 u91 91),Z1031,Z1031⟩,⟨Z2134,Z5817,Z2134,Z2134⟩,⟨(R u24 Z2872 24),Z6502,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z294,Z4036,(R Z7278 u82 82),Z294⟩,⟨(R u24 Z1191 24),Z5131,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2243,Z5995,Z2243,Z2243⟩,⟨(R u127 Z3164 127),Z6620,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4298,Z7693,(R u79 Z551 79)⟩,⟨(R Z1522 u26 26),(R (R Z5260 u84 84) u96 96),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2397,Z6110,Z2397,Z2397⟩,⟨(R u127 Z3293 127),Z6744,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4636,Z7814,(R u79 Z742 79)⟩,⟨Z1871,(R Z5413 u124 124),Z1871,Z1871⟩,⟨(R u49 Z2608 49),(R Z6231 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3595,(R Z6901 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,Z7167,(R u1 Z92 1)⟩,⟨Z1076,(R Z4855 u96 96),Z1076,Z1076⟩,⟨Z2150,Z5839,Z2150,Z2150⟩,⟨(R u113 Z2955 113),Z6539,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,Z4168,Z7331,Z380⟩,⟨(R Z1257 u26 26),Z5174,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2300,(R Z6023 u118 118),Z2300,Z2300⟩,⟨Z3210,Z6671,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z620 15),Z4344,(R Z7725 u118 118),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5297 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u104 Z2491 104),Z6146,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3375,Z6775,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z761 15),(R Z4686 u124 124),Z7850,(R u15 Z761 15)⟩,⟨(R u102 Z1955 102),Z5490,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2665,Z6276,Z2665,Z2665⟩,⟨Z3642,Z6987,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3873,(R Z7198 u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨Z1093,(R Z4892 u124 124),Z1093,Z1093⟩,⟨Z2172,Z5859,Z2172,Z2172⟩,⟨Z3008,(R Z6563 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z434 65),(R Z4224 u84 84),Z7391,(R u65 Z434 65)⟩,⟨Z1355,(R Z5193 u84 84),Z1355,Z1355⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z6692,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,(R Z4448 u91 91),Z7747,Z688⟩,⟨(R Z1737 u38 38),(R Z5316 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2529 113),(R Z6170 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,Z6838,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4752,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R Z5659 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2744 113),Z6312,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3680,(R Z7034 u118 118),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R Z7047 u82 82),(R u1 Z5 1)⟩,⟨(R Z889 u26 26),Z4763,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5692,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2768,Z6334,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z3878,(R Z7222 u82 82),(R u1 Z213 1)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4900,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2177,(R Z5864 u124 124),Z2177,Z2177⟩,⟨Z3018,Z6570,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R Z4231 u84 84),(R Z7442 u118 118),(R u65 Z447 65)⟩,⟨Z1447,(R Z5201 u84 84),Z1447,Z1447⟩,⟨Z2354,Z6067,Z2354,Z2354⟩,⟨(R u127 Z3249 127),Z6698,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z693,(R Z4468 u91 91),Z7759,Z693⟩,⟨(R u36 Z1770 36),(R Z5349 u91 91),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2534 113),(R Z6184 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,Z6845,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3742,Z7120,(R u65 Z27 65)⟩,⟨Z973,(R Z4783 u84 84),Z973,Z973⟩,⟨Z2108,(R Z5740 u96 96),Z2108,Z2108⟩,⟨(R u127 Z2837 127),Z6434,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z275,(R Z3998 u91 91),(R Z7254 u82 82),Z275⟩,⟨(R Z1179 u88 88),(R Z5077 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2212,(R Z5962 u82 82),Z2212,Z2212⟩,⟨(R Z3097 u28 28),Z6600,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4262 u91 91),Z7622,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1499,(R (R (R Z5236 u84 84) u91 91) u96 96),Z1499,Z1499⟩,⟨Z2381,(R Z6095 u118 118),Z2381,Z2381⟩,⟨(R u63 Z3265 63),Z6722,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z721,(R Z4540 u96 96),(R Z7789 u118 118),Z721⟩,⟨(R u36 Z1822 36),Z5399,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2550 49),(R Z6216 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3553,Z6878,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,Z7144,(R u1 Z44 1)⟩,⟨Z1048,(R Z4811 u124 124),Z1048,Z1048⟩,⟨Z2139,Z5823,Z2139,Z2139⟩,⟨Z2912,Z6519,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),(R Z4124 u84 84),(R Z7283 u82 82),(R u79 Z328 79)⟩,⟨(R u24 Z1196 24),(R Z5141 u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u36 Z2250 36),Z6008,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3183,Z6627,Z3183,Z3183⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),(R Z4308 u124 124),Z7701,(R u92 (R u76 Z601 76) 92)⟩,⟨Z1534,(R (R Z5265 u84 84) u96 96),Z1534,Z1534⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6127,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z6749 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z4656,Z7836,(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R Z5436 u91 91),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2624 113),Z6250,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3614,(R Z6908 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R Z7178 u82 82),(R u65 Z118 65)⟩,⟨Z1081,Z4877,Z1081,Z1081⟩,⟨Z2155,Z5846,Z2155,Z2155⟩,⟨Z2966,Z6550,Z2966,Z2966⟩⟩,⟨⟨(R u104 Z394 104),Z4188,Z7357,(R u104 Z394 104)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5182,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2326,Z6030,Z2326,Z2326⟩,⟨(R Z3224 u118 118),Z6679,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z4360,(R Z7730 u118 118),(R u79 Z646 79)⟩,⟨Z1659,(R Z5303 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2509 49),Z6152,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,Z6809,Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4701 u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5503,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6284,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3651,Z6996,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3704,(R (R Z7051 u82 82) u118 118),(R u1 Z9 1)⟩,⟨Z926,(R Z4768 u84 84),Z926,Z926⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5707 u124 124),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2777 u38 38),(R Z6342 u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,(R Z7239 u82 82),(R u65 Z227 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z5057 u84 84),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2181,(R Z5869 u124 124),Z2181,Z2181⟩,⟨(R u63 Z3025 63),Z6580,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,(R Z4240 u84 84),(R Z7481 u118 118),Z455⟩,⟨Z1470,(R Z5205 u84 84),Z1470,Z1470⟩,⟨Z2361,Z6072,Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R Z6703 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,Z4488,Z7763,Z702⟩,⟨(R u36 Z1774 36),Z5362,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2538 113),(R Z6196 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,Z6852,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R Z7126 u118 118),(R u65 Z31 65)⟩,⟨Z980,Z4792,Z980,Z980⟩,⟨Z2113,(R Z5746 u96 96),Z2113,Z2113⟩,⟨(R u127 Z2847 127),(R Z6444 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4008 u96 96),(R Z7261 u82 82),(R u102 Z286 102)⟩,⟨(R u24 Z1184 24),Z5085,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2224,Z5967,Z2224,Z2224⟩,⟨(R u63 Z3136 63),Z6611,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4272 u96 96),Z7627,(R u90 Z504 90)⟩,⟨Z1504,(R (R Z5246 u84 84) u91 91),Z1504,Z1504⟩,⟨Z2386,Z6100,Z2386,Z2386⟩,⟨(R u63 Z3269 63),(R Z6731 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4548 u96 96) u124 124),Z7793,(R u15 Z728 15)⟩,⟨(R u36 Z1832 36),Z5404,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2575 113),(R Z6222 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3561,Z6882,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,Z7159,(R u65 Z65 65)⟩,⟨Z1058,(R Z4838 u96 96),Z1058,Z1058⟩,⟨Z2143,Z5828,Z2143,Z2143⟩,⟨(R u49 Z2930 49),(R Z6528 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4138 u91 91),(R Z7287 u82 82),(R u79 Z340 79)⟩,⟨(R u24 Z1200 24),(R Z5145 u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u36 Z2259 36),Z6014,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3195,Z6659,Z3195,Z3195⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4324,Z7709,(R u92 (R u76 Z607 76) 92)⟩,⟨(R u90 Z1544 90),(R Z5287 u84 84),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6132,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z6759 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),(R Z4668 u124 124),Z7843,(R u79 Z751 79)⟩,⟨(R u102 Z1899 102),Z5453,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2635 113),Z6260,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,(R (R Z6915 u82 82) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R Z7184 u82 82),(R u65 Z129 65)⟩,⟨Z1086,Z4883,Z1086,Z1086⟩,⟨Z2165,(R Z5850 u124 124),Z2165,Z2165⟩,⟨Z2979,Z6554,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),(R Z4195 u84 84),Z7367,(R u1 Z408 1)⟩,⟨(R u90 Z1321 90),Z5186,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2338,(R Z6035 u82 82),Z2338,Z2338⟩,⟨(R Z3228 u118 118),(R Z6684 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4424 u91 91),Z7737,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),Z6159,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,Z6830,Z3420,Z3420⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4714 u124 124),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1989,(R (R Z5587 u91 91) u96 96),Z1989,Z1989⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6290,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3658,Z7006,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7062,(R u1 Z18 1)⟩,⟨Z939,(R (R Z4773 u84 84) u96 96),Z939,Z939⟩,⟨Z2083,(R Z5729 u96 96),Z2083,Z2083⟩,⟨(R u63 Z2811 63),Z6408,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3946,(R Z7244 u82 82),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z5062 u84 84) u96 96),Z1141,Z1141⟩,⟨Z2185,Z5879,Z2185,Z2185⟩,⟨(R u127 Z3056 127),Z6588,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4244 u84 84),Z7587,(R (R Z482 u12 12) u26 26)⟩,⟨Z1481,(R Z5210 u84 84),Z1481,Z1481⟩,⟨(R Z2370 u38 38),Z6083,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3257 127),Z6708,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,Z4504,Z7767,Z708⟩,⟨Z1809,(R Z5368 u96 96),Z1809,Z1809⟩,⟨(R u49 Z2542 49),(R Z6202 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,Z6860,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,Z7133,(R u1 Z36 1)⟩,⟨(R u24 Z989 24),Z4796,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2130,(R (R Z5750 u96 96) u124 124),Z2130,Z2130⟩,⟨Z2855,Z6495,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z291 102),Z4026,(R Z7267 u82 82),(R u102 Z291 102)⟩,⟨(R u24 Z1188 24),Z5095,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2240,Z5991,Z2240,Z2240⟩,⟨(R u127 Z3154 127),Z6616,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4290,Z7688,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1515,(R Z5255 u84 84),Z1515,Z1515⟩,⟨(R u102 Z2391 102),Z6106,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3273 63),Z6739,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4628,Z7809,(R u15 Z734 15)⟩,⟨(R (R u36 Z1839 36) u40 40),Z5409,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u49 Z2596 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3579,Z6896,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3828,Z7164,(R Z87 u82 82)⟩,⟨Z1072,(R Z4852 u96 96),Z1072,Z1072⟩,⟨Z2147,Z5834,Z2147,Z2147⟩,⟨(R u113 Z2946 113),Z6535,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z4158,(R (R Z7292 u82 82) u118 118),Z353⟩,⟨Z1235,Z5168,Z1235,Z1235⟩,⟨(R u76 Z2281 76),Z6019,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3200,(R Z6667 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z4328 u96 96),(R Z7721 u118 118),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1553,(R Z5294 u84 84),Z1553,Z1553⟩,⟨Z2477,Z6138,Z2477,Z2477⟩,⟨Z3352,(R Z6763 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),Z4680,Z7847,(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5461 u96 96),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u36 Z2655 36),Z6271,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3637,Z6941,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3864,(R Z7191 u82 82),(R Z162 u12 12)⟩,⟨(R u24 Z1090 24),Z4888,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2169,Z5856,Z2169,Z2169⟩,⟨(R Z2991 u26 26),Z6559,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4210 u84 84) u96 96),Z7387,(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5190 u124 124),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2343,Z6042,Z2343,Z2343⟩,⟨(R u63 Z3234 63),Z6688,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,(R Z4440 u91 91),Z7743,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6164 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,Z6835,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4728,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5628 u91 91),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2712 49),Z6306,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3666,Z7030,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7081,(R u65 Z23 65)⟩,⟨(R (R Z965 u84 84) u91 91),(R Z4779 u84 84),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2096,(R Z5735 u96 96),Z2096,Z2096⟩,⟨(R u63 Z2823 63),Z6416,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3984 u84 84),(R Z7249 u82 82),(R Z270 u38 38)⟩,⟨Z1168,(R Z5070 u84 84),Z1168,Z1168⟩,⟨Z2189,Z5955,Z2189,Z2189⟩,⟨Z3092,(R Z6594 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4248 u84 84) u124 124),Z7600,(R u76 Z486 76)⟩,⟨Z1494,(R Z5218 u84 84),Z1494,Z1494⟩,⟨Z2377,Z6090,Z2377,Z2377⟩,⟨(R u127 Z3261 127),Z6713,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z716,(R Z4528 u96 96),Z7783,Z716⟩,⟨(R Z1815 u100 100),(R Z5372 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2546 49),(R Z6211 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3525,Z6874,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,Z7140,(R u1 Z40 1)⟩,⟨Z1032,(R Z4802 u96 96),Z1032,Z1032⟩,⟨Z2135,Z5818,Z2135,Z2135⟩,⟨(R Z2880 u40 40),Z6510,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,Z4038,(R Z7279 u82 82),Z300⟩,⟨(R u24 Z1192 24),Z5134,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u36 Z2244 36),Z5996,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3165 127),(R Z6622 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4300,Z7694,(R u79 Z556 79)⟩,⟨(R Z1525 u26 26),(R (R Z5261 u84 84) u96 96),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2401,Z6112,Z2401,Z2401⟩,⟨(R u127 Z3298 127),Z6745,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4640,Z7816,(R u79 Z743 79)⟩,⟨Z1885,Z5414,Z1885,Z1885⟩,⟨(R u49 Z2610 49),(R Z6232 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3596,(R Z6902 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,Z7169,(R u1 Z104 1)⟩,⟨(R u24 Z1077 24),(R Z4856 u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2151,Z5840,Z2151,Z2151⟩,⟨(R u113 Z2956 113),Z6540,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4172,Z7349,(R u104 Z383 104)⟩,⟨(R Z1259 u26 26),(R Z5176 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2312,(R Z6024 u118 118),Z2312,Z2312⟩,⟨Z3215,Z6672,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z621 15),Z4348,Z7726,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5298 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u104 Z2494 104),Z6147,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3376,Z6776,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z762 15),(R Z4688 u124 124),(R Z7851 u118 118),(R u15 Z762 15)⟩,⟨(R u102 Z1957 102),Z5491,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u36 Z2666 36),Z6278,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3644,Z6989,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z3874,(R Z7199 u82 82),Z194⟩,⟨Z1094,Z4894,Z1094,Z1094⟩,⟨Z2173,(R Z5860 u124 124),Z2173,Z2173⟩,⟨(R u90 Z3009 90),(R Z6564 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4225 u84 84),Z7392,(R u65 Z437 65)⟩,⟨(R Z1362 u28 28),(R (R Z5195 u84 84) u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2348,Z6059,Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R Z6694 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,(R Z4450 u91 91),Z7754,Z689⟩,⟨(R u102 Z1755 102),Z5320,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2530 113),(R Z6172 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,Z6839,Z3465,Z3465⟩⟩,⟨⟨(R Z885 u26 26),Z4753,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z2010 104),(R Z5660 u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2745 113),Z6314,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3682,(R Z7037 u82 82),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3699,(R Z7048 u82 82),(R u1 Z6 1)⟩,⟨Z917,Z4764,Z917,Z917⟩,⟨(R u104 Z2064 104),Z5701,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2774 u38 38),Z6336,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R Z7224 u82 82),(R u65 Z221 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z4901 u124 124),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2178,Z5865,Z2178,Z2178⟩,⟨(R u63 Z3019 63),Z6571,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4232 u84 84),(R Z7451 u118 118),(R u65 Z449 65)⟩,⟨Z1452,(R Z5202 u84 84),Z1452,Z1452⟩,⟨Z2355,Z6068,Z2355,Z2355⟩,⟨(R u127 Z3250 127),Z6699,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,(R Z4472 u96 96),Z7760,Z694⟩,⟨(R u36 Z1771 36),(R Z5352 u96 96),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2535 113),(R Z6190 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R Z6846 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,Z7123,(R u65 Z28 65)⟩,⟨Z974,Z4784,Z974,Z974⟩,⟨Z2109,(R (R Z5741 u96 96) u124 124),Z2109,Z2109⟩,⟨(R u127 Z2840 127),Z6435,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4000 u91 91),(R (R Z7255 u82 82) u118 118),(R u102 Z277 102)⟩,⟨(R Z1180 u88 88),Z5081,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2214,(R Z5963 u82 82),Z2214,Z2214⟩,⟨Z3124,Z6607,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z498 76),(R Z4264 u91 91),Z7623,(R u76 Z498 76)⟩,⟨Z1500,(R (R Z5241 u84 84) u91 91),Z1500,Z1500⟩,⟨(R u102 Z2382 102),(R Z6096 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3266 63),Z6726,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z722,(R Z4542 u96 96),Z7790,Z722⟩,⟨(R u36 Z1826 36),Z5400,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2551 49),(R Z6218 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3555,(R Z6879 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,Z7147,(R u1 Z45 1)⟩,⟨Z1051,Z4812,Z1051,Z1051⟩,⟨Z2140,Z5824,Z2140,Z2140⟩,⟨(R u49 Z2920 49),Z6524,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4128,(R Z7284 u82 82),(R u79 Z331 79)⟩,⟨(R u24 Z1197 24),(R Z5142 u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u36 Z2253 36),Z6010,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3185,Z6628,Z3185,Z3185⟩⟩,⟨⟨(R u76 Z604 76),Z4312,Z7702,(R u76 Z604 76)⟩,⟨Z1535,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6128,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3321,(R Z6753 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z748 79),Z4660,Z7837,(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R Z5443 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2632 113),Z6254,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,(R Z6912 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R Z7179 u82 82),(R u65 Z126 65)⟩,⟨Z1082,Z4878,Z1082,Z1082⟩,⟨Z2156,Z5847,Z2156,Z2156⟩,⟨Z2971,Z6551,Z2971,Z2971⟩⟩,⟨⟨(R u104 Z397 104),(R Z4190 u84 84),Z7359,(R u104 Z397 104)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5183,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2327,Z6031,Z2327,Z2327⟩,⟨(R Z3225 u118 118),Z6680,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4364 u124 124),Z7731,(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5304 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),Z6154,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3415,Z6813,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z786 79),(R Z4704 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1968 102),(R Z5504 u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6286 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3652,Z6998,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3706,(R Z7052 u82 82),(R u1 Z12 1)⟩,⟨Z934,(R Z4769 u84 84),Z934,Z934⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5725 u96 96),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2778 u38 38),(R Z6344 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7240 u82 82),(R u65 Z232 65)⟩,⟨Z1129,(R Z5058 u84 84),Z1129,Z1129⟩,⟨Z2182,Z5870,Z2182,Z2182⟩,⟨(R u63 Z3035 63),Z6583,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z459,(R Z4241 u84 84),(R Z7484 u118 118),Z459⟩,⟨Z1471,(R (R Z5206 u84 84) u124 124),Z1471,Z1471⟩,⟨Z2364,Z6079,Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z6704 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,Z4492,(R Z7764 u118 118),Z705⟩,⟨Z1782,(R Z5365 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2539 113),(R Z6198 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3500,Z6853,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7128,(R u65 Z32 65)⟩,⟨(R u24 Z982 24),Z4793,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2116,(R Z5747 u96 96),Z2116,Z2116⟩,⟨(R u127 Z2849 127),Z6446,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z287,Z4018,(R Z7262 u82 82),Z287⟩,⟨(R u24 Z1185 24),Z5087,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2236,Z5968,Z2236,Z2236⟩,⟨(R u63 Z3140 63),Z6612,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4282,Z7629,Z512⟩,⟨Z1508,(R (R Z5247 u84 84) u96 96),Z1508,Z1508⟩,⟨Z2387,(R Z6102 u82 82),Z2387,Z2387⟩,⟨(R u63 Z3270 63),Z6732,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4552 u96 96),(R Z7794 u118 118),(R u15 Z730 15)⟩,⟨(R u36 Z1833 36),Z5405,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6223 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3572,(R Z6884 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,Z7160,(R u65 Z66 65)⟩,⟨Z1063,Z4846,Z1063,Z1063⟩,⟨Z2144,Z5829,Z2144,Z2144⟩,⟨(R u49 Z2932 49),Z6530,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4140 u91 91),(R (R Z7288 u82 82) u118 118),(R u79 Z343 79)⟩,⟨(R u24 Z1201 24),(R (R Z5146 u96 96) u124 124),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2269,Z6015,Z2269,Z2269⟩,⟨Z3196,Z6660,Z3196,Z3196⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4325 u96 96),Z7718,(R u92 (R u76 Z608 76) 92)⟩,⟨(R u90 Z1545 90),(R Z5288 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2454,Z6134,Z2454,Z2454⟩,⟨Z3325,(R Z6760 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z752 79),Z4672,(R Z7844 u118 118),(R u79 Z752 79)⟩,⟨(R u102 Z1905 102),(R Z5456 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2636 113),Z6262,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R Z6916 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R Z7185 u82 82),(R u65 Z130 65)⟩,⟨(R u24 Z1087 24),Z4885,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2166,(R Z5852 u124 124),Z2166,Z2166⟩,⟨Z2986,Z6555,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),(R Z4196 u84 84),(R Z7368 u118 118),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),Z5187,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2339,(R Z6036 u82 82),Z2339,Z2339⟩,⟨(R Z3229 u118 118),Z6685,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4425 u91 91) u96 96),Z7738,(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5308 u84 84) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),Z6160,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z6831,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4716 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1990,(R (R Z5604 u91 91) u96 96),Z1990,Z1990⟩,⟨Z2700,Z6291,Z2700,Z2700⟩,⟨Z3661,(R Z7007 u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,Z7063,(R u65 Z19 65)⟩,⟨Z940,(R Z4776 u84 84),Z940,Z940⟩,⟨Z2084,(R Z5731 u96 96),Z2084,Z2084⟩,⟨(R u63 Z2814 63),Z6410,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z247,Z3970,(R Z7245 u82 82),Z247⟩,⟨Z1142,(R Z5066 u84 84),Z1142,Z1142⟩,⟨Z2186,Z5915,Z2186,Z2186⟩,⟨(R u127 Z3061 127),Z6590,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4245 u84 84) u124 124),Z7588,(R (R Z483 u12 12) u26 26)⟩,⟨Z1482,(R (R Z5211 u84 84) u96 96),Z1482,Z1482⟩,⟨(R Z2372 u38 38),Z6084,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3258 127),(R Z6710 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z711,(R Z4508 u124 124),(R Z7768 u118 118),Z711⟩,⟨(R Z1812 u100 100),(R Z5369 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2543 49),(R Z6203 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3519,Z6870,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,Z7134,(R u1 Z37 1)⟩,⟨Z1023,(R Z4797 u124 124),Z1023,Z1023⟩,⟨Z2131,(R Z5751 u96 96),Z2131,Z2131⟩,⟨Z2859,Z6496,Z2859,Z2859⟩⟩,⟨⟨(R u102 Z292 102),Z4028,(R Z7269 u82 82),(R u102 Z292 102)⟩,⟨(R u24 Z1189 24),(R (R Z5116 u91 91) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z6618,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4292,Z7689,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1516,(R (R Z5256 u84 84) u124 124),Z1516,Z1516⟩,⟨(R u102 Z2392 102),Z6107,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3274 63),Z6742,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4630,Z7811,(R u15 Z735 15)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5411,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u49 Z2597 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,Z6897,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7165 u118 118),Z88⟩,⟨Z1074,(R Z4853 u96 96),Z1074,Z1074⟩,⟨Z2148,Z5836,Z2148,Z2148⟩,⟨(R u113 Z2952 113),Z6536,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4160,Z7322,(R u24 Z365 24)⟩,⟨Z1248,Z5171,Z1248,Z1248⟩,⟨(R (R Z2289 u100 100) u124 124),Z6020,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3201,(R Z6668 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z613 76),Z4340,Z7723,(R u76 Z613 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5295 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2478 u40 40),Z6139,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3357,Z6768,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z757 79),Z4682,(R Z7848 u118 118),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5462 u96 96) u124 124),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u36 Z2661 36),Z6272,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3639,(R Z6944 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3866,(R Z7193 u82 82),(R u76 Z172 76)⟩,⟨(R u24 Z1091 24),Z4890,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2170,Z5857,Z2170,Z2170⟩,⟨(R u90 Z2998 90),Z6560,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4211 u84 84) u96 96),Z7388,(R u1 Z424 1)⟩,⟨(R u90 Z1333 90),Z5191,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2344,Z6044,Z2344,Z2344⟩,⟨(R u63 Z3235 63),Z6690,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,(R Z4442 u91 91),Z7744,Z671⟩,⟨Z1712,(R (R Z5312 u84 84) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2527 113),Z6166,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z6836,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4732 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),(R Z5639 u91 91),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2719 49),Z6310,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3668,Z7031,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,Z7106,(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z4780 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2104,(R (R Z5736 u96 96) u124 124),Z2104,Z2104⟩,⟨(R u63 Z2824 63),Z6428,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3988,(R Z7251 u82 82),(R Z271 u38 38)⟩,⟨Z1174,(R (R Z5071 u84 84) u124 124),Z1174,Z1174⟩,⟨Z2191,Z5956,Z2191,Z2191⟩,⟨(R Z3094 u28 28),(R Z6595 u118 118),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4252 u84 84),Z7604,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1495,(R Z5219 u84 84),Z1495,Z1495⟩,⟨Z2378,Z6091,Z2378,Z2378⟩,⟨(R u127 Z3262 127),(R Z6714 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z718,(R Z4530 u96 96),Z7784,Z718⟩,⟨Z1817,Z5393,Z1817,Z1817⟩,⟨(R u49 Z2547 49),(R Z6212 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3540,Z6875,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,Z7141,(R u1 Z41 1)⟩,⟨Z1044,Z4806,Z1044,Z1044⟩,⟨Z2136,Z5819,Z2136,Z2136⟩,⟨(R u104 Z2891 104),Z6514,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4040,(R Z7280 u82 82),(R u15 Z308 15)⟩,⟨(R u24 Z1193 24),Z5135,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2245,Z5998,Z2245,Z2245⟩,⟨(R u127 Z3166 127),(R Z6623 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4302,(R Z7695 u118 118),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u90 Z1531 90),(R (R Z5262 u84 84) u96 96),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6118,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z6746 u118 118),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4644 u124 124),(R Z7817 u118 118),(R u79 Z744 79)⟩,⟨Z1886,(R Z5415 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2621 113),Z6234,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3601,(R Z6904 u82 82),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3845,Z7171,(R u65 Z115 65)⟩,⟨(R u24 Z1078 24),(R (R Z4857 u96 96) u124 124),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2152,(R Z5841 u124 124),Z2152,Z2152⟩,⟨(R u113 Z2958 113),Z6546,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4176,Z7350,(R u104 Z386 104)⟩,⟨(R Z1260 u26 26),Z5177,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2316,Z6026,Z2316,Z2316⟩,⟨Z3216,Z6674,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z622 15),Z4354,Z7727,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5299 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u104 Z2497 104),Z6148,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3378,(R Z6777 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z766 15),Z4692,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),Z5493,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u36 Z2667 36),Z6279,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3645,(R Z6990 u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3875,(R (R Z7200 u82 82) u118 118),(R u1 Z200 1)⟩,⟨Z1095,Z4897,Z1095,Z1095⟩,⟨Z2174,Z5861,Z2174,Z2174⟩,⟨(R u90 Z3010 90),Z6566,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4227 u84 84),(R Z7395 u118 118),(R u65 Z440 65)⟩,⟨(R Z1363 u28 28),(R Z5196 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2349,Z6062,Z2349,Z2349⟩,⟨(R u63 Z3244 63),(R Z6695 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z690,(R Z4452 u91 91),Z7755,Z690⟩,⟨(R u102 Z1756 102),Z5323,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2531 113),(R Z6174 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z6842,Z3467,Z3467⟩⟩,⟨⟨(R Z886 u26 26),Z4756,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2029,(R (R Z5661 u96 96) u124 124),Z2029,Z2029⟩,⟨(R Z2750 u118 118),Z6316,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3683,(R Z7042 u82 82),Z3683,Z3683⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31395 ok31395)
