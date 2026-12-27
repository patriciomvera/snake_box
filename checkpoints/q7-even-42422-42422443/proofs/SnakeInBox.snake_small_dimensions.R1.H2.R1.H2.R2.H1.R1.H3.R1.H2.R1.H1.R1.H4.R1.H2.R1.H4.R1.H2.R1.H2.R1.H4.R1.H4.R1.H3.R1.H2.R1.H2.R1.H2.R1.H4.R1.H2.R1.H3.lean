import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s35948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 6936714436824497684488) (lf 57349)) (node (lf 6509830161) (lf 927848737299611694) (lf 972870984175124522) (lf 6509830161)) (node (lf 1663117) (lf 927836086473162792) (lf 1663117) (lf 1663117)) (node (lf 109412288176133265261412394) (lf 1004418174752014344) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9731907719) (lf 3162451) (lf 738667310877016076) (lf 9731907719)) (node (lf 8633913991695816810658) (lf 13087211584) (lf 972875382221635634) (lf 8633913991695816810658)) (node (lf 51133264076821) (lf 8264925065921484406828) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192107241) (lf 1044916484390510612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 3441021) (lf 111060607123476) (lf 79724190736521)) (node (lf 1548453) (lf 8855139796094808195088) (lf 1044943972181180486) (lf 1548453)) (node (lf 67626072694859) (lf 1080959576134516782) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255266907) (lf 13154902084) (lf 8255266907) (lf 8255266907))) (node (node (lf 1269787) (lf 954870333855924252) (lf 7305757420083579682852) (lf 1269787)) (node (lf 516155) (lf 981870486713860124) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 8043735292514105196622) (lf 1990819) (lf 1990819)) (node (lf 2105473) (lf 1099000917779185732) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335431) (lf 3277107) (lf 111059801817096) (lf 1335431)) (node (lf 1351717) (lf 13086752822) (lf 12617220156) (lf 1351717)) (node (lf 13893165199) (lf 102258474139688) (lf 13893165199) (lf 13893165199)) (node (lf 13429788193594314408036) (lf 860280996711710732) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 3277149) (lf 127552744914956) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 963886879429279828) (lf 9002902924058358759484) (lf 103915460059301)) (node (lf 134704738771093) (lf 1008900880973955116) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880275) (lf 1004413778584485924) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 119859854393379) (lf 846758099980615700) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 8264916043329066860560) (lf 8560262143176444936274) (lf 11437512784544503480342)) (node (lf 68725718605909) (lf 1008926169741606966) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558109) (lf 1826908) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1286173) (lf 10939269160) (lf 9002920925262728740900) (lf 1286173)) (node (lf 1630403) (lf 9297933718055750565916) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 8855419056655101018196) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 111057050501194) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3309885) (lf 8707709954294892953608) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 927843788759089210) (lf 134153707094086) (lf 88859811084653856798556166)) (node (lf 63228026216531) (lf 123151745286184) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104127590573) (lf 945832893937762316) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537279629) (lf 3506539) (lf 882782498953134092) (lf 10537279629)) (node (lf 1433647) (lf 1080981569252753494) (lf 1062952873400959036) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 8265105209906579554348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250566740) (lf 1004410480183771174) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537312389) (lf 89619861864464) (lf 8560199058696801173524) (lf 10537312389)) (node (lf 138001260044443) (lf 927820693310537744) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 9298140900131284402234) (lf 1843423) (lf 1843423)) (node (lf 139104664527037) (lf 122607492628530) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 846764701413228692) (lf 138551552344104) (lf 103365233573926) (lf 846764701413228692)) (node (lf 963883583311200390) (lf 1008892084880932892) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040927463) (lf 8855446081551400173658) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 1062968266563772504) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 1062924286098636808) (lf 4765048839)) (node (lf 32438747504683) (lf 113262784528448) (lf 15570108508) (lf 32438747504683)) (node (lf 8929188018558074372242) (lf 1008923970718318632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194319) (lf 14966489108) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 3277173) (lf 90169885884436) (lf 9731956871)) (node (lf 32439284424723) (lf 123156242038880) (lf 1044942872669552708) (lf 32439284424723)) (node (lf 66526963769431) (lf 954858784151830574) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 882798991828877354) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 1134996725959720976) (lf 9002758795676143108132) (lf 10134659209)) (node (lf 68723570745373) (lf 9298122862643030704144) (lf 68723570745373) (lf 68723570745373)) (node (lf 942183) (lf 116556286296128) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 1099000917242314812) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319063) (lf 1008913530458210348) (lf 1044926379995136038) (lf 1319063)) (node (lf 1477237858288320520) (lf 963856090218020892) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 66528037642281) (lf 738665112055087112) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 6936606350433440595976) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 8560027915313891016712) (lf 155655)) (node (lf 15100813469) (lf 981880387217866798) (lf 107764085456946) (lf 15100813469)) (node (lf 1941701) (lf 1008900880973791272) (lf 1941701) (lf 1941701)) (node (lf 16040943819) (lf 122604674056200) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3342675) (lf 6567788564747913576460) (lf 5033271307)) (node (lf 1417261) (lf 954876383787122766) (lf 1062947375842820146) (lf 1417261)) (node (lf 64327672045637) (lf 954857684640120876) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952557) (lf 1004393987374891044) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940489) (lf 3359103) (lf 127553281785876) (lf 9731940489)) (node (lf 2007205) (lf 79169132494864) (lf 9003074066341757288518) (lf 2007205)) (node (lf 138003407855819) (lf 1008908577555300406) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 13288333382) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644171) (lf 981891931620196380) (lf 7969876235535350530084) (lf 3959644171)) (node (lf 1564847) (lf 1134992876326158364) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 8265105228598277226574) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 972886377069330495) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597579) (lf 3408183) (lf 127552476479496) (lf 1597579)) (node (lf 10773348923201055662114) (lf 116561319460918) (lf 108864805060676) (lf 10773348923201055662114)) (node (lf 1695889) (lf 123151745204264) (lf 1695889) (lf 1695889)) (node (lf 13429788191944845590572) (lf 14966423564) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944059559941) (lf 3375457) (lf 7748434228663000907788) (lf 15944059559941)) (node (lf 130304812884139) (lf 1008922871206674467) (lf 8560199080687033729084) (lf 130304812884139)) (node (lf 1098997070630109332) (lf 7822347323339725979692) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16309182643) (lf 1004421475165995044) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 138549404860483) (lf 7969876226739257507860) (lf 14161436819)) (node (lf 32439015923739) (lf 783705504295010320) (lf 9003056058540317540434) (lf 32439015923739)) (node (lf 53332555767837) (lf 1008908577555349562) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 15838576735) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 119857706909736) (lf 972867685640241188) (lf 51131384569877)) (node (lf 11953940565910645915652) (lf 8855220867485170778140) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 1008922872817385556) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 1062972121162809418) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 882780299929878536) (lf 10000343173)) (node (lf 126455515504802) (lf 963872585778118714) (lf 127556905664586) (lf 126455515504802)) (node (lf 102158438002440724053245970) (lf 954876376337989672) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1957999) (lf 105012756447244) (lf 1957999) (lf 1957999))) (node (node (lf 11611119757) (lf 3309933) (lf 7748542315054057996300) (lf 11611119757)) (node (lf 11142328850567594852390) (lf 1135024764781297750) (lf 7969885260326791331908) (lf 11142328850567594852390)) (node (lf 135804116164807) (lf 8265123224305089069100) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461525) (lf 1004418176765280294) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1745045) (lf 927848735286345744) (lf 8560262109091584475156) (lf 1745045)) (node (lf 9224227824150619963546) (lf 1008885487811166224) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 9298239979323086733370) (lf 1843297) (lf 1843297)) (node (lf 1153060609606910140) (lf 1004410481660166204) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 270363) (lf 837764099630121004) (lf 118758396592166) (lf 270363)) (node (lf 5973270597) (lf 7822347314543632957468) (lf 5973270597) (lf 5973270597)) (node (lf 16040911047) (lf 1135026961187274842) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 127550328922204) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3457353) (lf 6051198665889813790732) (lf 13355786375)) (node (lf 58827831894059) (lf 117660831105088) (lf 134155988795496) (lf 58827831894059)) (node (lf 51133264076883) (lf 1008926169741606952) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911055) (lf 882786897200971796) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 3375481) (lf 738671708923527188) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 131954482544752) (lf 9003056050843736145988) (lf 11289920815357025861650)) (node (lf 8120901717) (lf 8265069182209072152622) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077785) (lf 1004418177033715754) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563860617) (lf 774708756574732316) (lf 765702102780821540) (lf 14563860617)) (node (lf 12685107357) (lf 1008885489422041104) (lf 12685107357) (lf 12685107357)) (node (lf 1925349) (lf 117655797940288) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 1004413780731969604) (lf 2105567) (lf 2105567))) (node (node (lf 1269911) (lf 107213927415852) (lf 107763548586026) (lf 1269911)) (node (lf 12175328519692063694914) (lf 981870488727535644) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 131957033582820) (lf 12818907144) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178789) (lf 8707493781512778776584) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 7969741112153366380552) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1080959579020197934) (lf 11946131506) (lf 303139)) (node (lf 129755929673868) (lf 95661806960680) (lf 129755929673868) (lf 129755929673868)) (node (lf 15772246187) (lf 1099000913752653832) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3490135) (lf 97865930522636) (lf 10403029131)) (node (lf 33538124898317) (lf 981897981551394894) (lf 8560172059089269456956) (lf 33538124898317)) (node (lf 119311307530437) (lf 837764092986343468) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679251) (lf 14966620196) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 3506559) (lf 7231925398996240449556) (lf 1543675923)) (node (lf 16443023509) (lf 1008885487810969616) (lf 972888576361168970) (lf 16443023509)) (node (lf 1126021967331868874) (lf 131948912050230) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846315707) (lf 14966931530) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 1080971123422527516) (lf 9002893903664964468772) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 774704902110019612) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852630117) (lf 8855419053356566134862) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 1044943972181205062) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3522871) (lf 801715506637062152) (lf 1089541)) (node (lf 15369347237) (lf 123156241842230) (lf 13154091076) (lf 15369347237)) (node (lf 1843345) (lf 1008908577555300392) (lf 1843345) (lf 1843345)) (node (lf 16980484331) (lf 1004406080392364044) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652997286160605194) (lf 3490145) (lf 7453331359479384997900) (lf 9887652997286160605194)) (node (lf 130303739076749) (lf 1080980469741125716) (lf 945859282015502396) (lf 130303739076749)) (node (lf 1761367) (lf 9298086849239174463532) (lf 1761367) (lf 1761367)) (node (lf 68727597867109) (lf 1044925280483532836) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981046450943836164) (lf 774708755769425936) (lf 7969885233938512265236) (lf 10182981046450943836164)) (node (lf 94905178124557991190806554) (lf 8855220860888101011472) (lf 8707908156658962727000) (lf 94905178124557991190806554)) (node (lf 12839366271999406669852) (lf 8265069188806141919290) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672121417788) (lf 16376389748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280076) (lf 131948911853603) (lf 1062939679261425700) (lf 85837127663781805736280076)) (node (lf 1026937276495052932) (lf 837755296893321244) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074085041038983332) (lf 1135023662652391508) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 122609640112210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 891787499184635912) (lf 11074117765)) (node (lf 57727112241189) (lf 1008908582051905594) (lf 14093615186) (lf 57727112241189)) (node (lf 133605092925651) (lf 1080977167783411752) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584210991) (lf 1062926485121916940) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973575) (lf 3408241) (lf 972854491500707852) (lf 1140973575)) (node (lf 131403384971431) (lf 1080983768276009050) (lf 9002902928456405270596) (lf 131403384971431)) (node (lf 9076798002144061571222) (lf 8855446056262632734764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980628) (lf 122606687322150) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691175955) (lf 963877532305375248) (lf 8707908119275567382548) (lf 3691175955)) (node (lf 35738222026781) (lf 8265069165716397735952) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695200) (lf 981897974504865856) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 1004418178241675324) (lf 1056887) (lf 1056887))) (node (node (lf 221207) (lf 927836092177694764) (lf 134151559610406) (lf 221207)) (node (lf 5973270537) (lf 9298086840443081441308) (lf 5973270537) (lf 5973270537)) (node (lf 15503777959) (lf 1135039055815180400) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 134148203970623) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 7748299120674179547148) (lf 13355901063)) (node (lf 102816082665643) (lf 123156241842240) (lf 7453331380370105925682) (lf 102816082665643)) (node (lf 51132995625029) (lf 1080987063388209192) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974385) (lf 909808494965243924) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 6567788569145960087572) (lf 7600842263877932630150)) (node (lf 1548467) (lf 702640709391581200) (lf 7969939304621831503942) (lf 1548467)) (node (lf 15101272279) (lf 8265096203806836424750) (lf 15101272279) (lf 15101272279)) (node (lf 13872496543863466164312) (lf 122606955757610) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220745) (lf 107212853133340) (lf 108862657576996) (lf 1220745)) (node (lf 139100906021021) (lf 774704900767809564) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1135026961187029056) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 1004421477313478724) (lf 2056415) (lf 2056415))) (node (node (lf 1237135) (lf 1135014320024813612) (lf 118758665027626) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 9298167905236374257692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16108036324) (lf 1004400582565707784) (lf 16108036324) (lf 16108036324)) (node (lf 3309861) (lf 6936642379230459625480) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 97865662087176) (lf 1335429)) (node (lf 1351843) (lf 1135014320159031342) (lf 107764756545596) (lf 1351843)) (node (lf 12322920488879339945998) (lf 1008901980485435432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930661) (lf 738667311078342668) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3440987) (lf 111060070252556) (lf 13624270987)) (node (lf 59927477723173) (lf 1080977173353726030) (lf 7969885255928744820796) (lf 59927477723173)) (node (lf 117112149942421) (lf 927836086473326636) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 1004410480049553444) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 102265520676922) (lf 7969795161945964691476) (lf 3422773267)) (node (lf 65424633258007) (lf 6420241635954756255760) (lf 1098989367538188362) (lf 65424633258007)) (node (lf 9224371956382669815962) (lf 1008922871206674486) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 14496292952) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 94568939094056) (lf 8707755005684329529380) (lf 12550627467)) (node (lf 581699) (lf 8043555121041219354652) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 8043744303011894837332) (lf 7852564517) (lf 7852564517)) (node (lf 17249050849) (lf 945866978798223434) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 7453331357280361742344) (lf 4630585349)) (node (lf 56628003282983) (lf 138549404860470) (lf 118760544075846) (lf 56628003282983)) (node (lf 1728595) (lf 113254932676648) (lf 1728595) (lf 1728595)) (node (lf 16980517101) (lf 891789698409218060) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731940491) (lf 3228003) (lf 8560136003903971360780) (lf 9731940491)) (node (lf 1062944631225090188) (lf 981902377450422358) (lf 8560262131081817030716) (lf 1062944631225090188)) (node (lf 65426781003847) (lf 8855392013067104190508) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250681444) (lf 12819152934) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243039678521843716) (lf 89619861782544) (lf 9002902902068126203924) (lf 1243039678521843716)) (node (lf 138001394393259) (lf 1134986279256506384) (lf 1099005860212703324) (lf 138001394393259)) (node (lf 794719) (lf 9298113878533520130106) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 1004413779524010034) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914654638221) (lf 10939727912) (lf 9003074047650059616292) (lf 103914654638221)) (node (lf 98531217821735768159698950) (lf 837755300651417628) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274567) (lf 8855446079352376918102) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 1099000918718709842) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 945830694713180168) (lf 7231862348606289805445)) (node (lf 1333122667058085924) (lf 107214866939962) (lf 14496268376) (lf 1333122667058085924)) (node (lf 133605361377491) (lf 1008922871206674472) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449927727) (lf 1004393986301149204) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301723147) (lf 3506545) (lf 1062926485121892364) (lf 5301723147)) (node (lf 1071961176664260750) (lf 1135026963804553306) (lf 9002956971651933814852) (lf 1071961176664260750)) (node (lf 53332287348821) (lf 9298239971626505338924) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 1062972118746890278) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237127) (lf 1008885487811190800) (lf 6936723459416915230756) (lf 1237127)) (node (lf 68723570860061) (lf 954842293893496848) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564909216) (lf 963886874261880896) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1007727) (lf 122608163717180) (lf 1007727) (lf 1007727))) (node (node (lf 778263) (lf 963877534184423468) (lf 8707745999584586399782) (lf 778263)) (node (lf 7046995977) (lf 954848890963263516) (lf 7046995977) (lf 7046995977)) (node (lf 8121032807) (lf 630578720997998600) (lf 8121032807) (lf 8121032807)) (node (lf 3490077) (lf 1099008066416705644) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1140924423) (lf 3359055) (lf 6272631652368769122316) (lf 1140924423)) (node (lf 129205167038635) (lf 131954482479168) (lf 882803389674061874) (lf 129205167038635)) (node (lf 46734814781461) (lf 1135039055815114792) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662171752) (lf 972858889748545556) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224988445433233416) (lf 3219847) (lf 97866467393556) (lf 1224988445433233416)) (node (lf 12685041829) (lf 702640711002193936) (lf 972886377337913414) (lf 12685041829)) (node (lf 51133398278219) (lf 8265105211006091182126) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 12819251250) (lf 8389615707) (lf 8389615707))) (node (node (lf 14563942537) (lf 107212853215260) (lf 11006607396) (lf 14563942537)) (node (lf 139100905906333) (lf 85766202261532) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990891) (lf 131949449314368) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 1044942872669577284) (lf 1958111) (lf 1958111))) (node (node (lf 2214830097) (lf 878304193596047406) (lf 134151828045866) (lf 2214830097)) (node (lf 14698504331) (lf 783720896249823272) (lf 14698504331) (lf 14698504331)) (node (lf 7315742763) (lf 1004410478170505224) (lf 7315742763) (lf 7315742763)) (node (lf 3227943) (lf 666607517815701512) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3506473) (lf 7231862342004387381256) (lf 90117)) (node (lf 6510092321) (lf 954858789453594670) (lf 1062942977796309034) (lf 6510092321)) (node (lf 15906463941) (lf 954857684640038952) (lf 15906463941) (lf 15906463941)) (node (lf 16040960235) (lf 972852292678778888) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907717) (lf 3195219) (lf 9002749775282748817420) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 138549404860480) (lf 8560262125584258891826) (lf 8633859947400709554314)) (node (lf 64327403610181) (lf 8855220876281263800364) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194349) (lf 1062930883168428052) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 3473789) (lf 115458653700116) (lf 9731956877)) (node (lf 1548437) (lf 9297861653864642740240) (lf 1062958370959097926) (lf 1548437)) (node (lf 104576584825608357357961242) (lf 9298239972726016966702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255266875) (lf 13154115652) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946378259) (lf 963859940924637212) (lf 846766896073637924) (lf 1946378259)) (node (lf 516151) (lf 1008892084880736284) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 8265096221399022469198) (lf 1597603) (lf 1597603)) (node (lf 8658067577) (lf 909835982755938374) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597575) (lf 3309875) (lf 115457848393736) (lf 1597575)) (node (lf 24741763391493) (lf 113260637044790) (lf 127555966140476) (lf 24741763391493)) (node (lf 8781650092016033906830) (lf 4295409704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630956) (lf 1004396184787566604) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3293533) (lf 129751768203276) (lf 1155085)) (node (lf 95119232770189) (lf 963886881576763476) (lf 7748542341442337062972) (lf 95119232770189)) (node (lf 134704470204565) (lf 1080958476085624876) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 945846088077295652) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 119857706909763) (lf 7305793440084505690132) (lf 14161207443)) (node (lf 1531963) (lf 8855211853688846254096) (lf 9002984000946279481426) (lf 1531963)) (node (lf 51133398294557) (lf 123153356161078) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 15570821224) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537319477269) (lf 4496818216) (lf 7969939285930133831716) (lf 33537319477269)) (node (lf 1663171) (lf 7600842270470639566876) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 981901275053113428) (lf 15638241445) (lf 15638241445)) (node (lf 3195139) (lf 122609103241290) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 9002857859474782650376) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 927848738104918074) (lf 115462277578826) (lf 88859811120682653817520134)) (node (lf 50033618214931) (lf 131948912050216) (lf 50033618214931) (lf 50033618214931)) (node (lf 15906676909) (lf 1004418175020449804) (lf 15906676909) (lf 15906676909))) (node (node (lf 11611021453) (lf 3178861) (lf 7969885229540465754124) (lf 11611021453)) (node (lf 25841409253391) (lf 1080981571400237142) (lf 1098981670956793916) (lf 25841409253391)) (node (lf 119311441748167) (lf 8855401020266358947884) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576213) (lf 1004411579695415334) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1286293) (lf 79169334018064) (lf 7969939277134040809492) (lf 1286293)) (node (lf 7010609527555859234970) (lf 954842291477413904) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 8855446063959214129210) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975724) (lf 1062972119552196658) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 846764701413228684) (lf 783720904101576748) (lf 107763280150566) (lf 846764701413228684)) (node (lf 1035941177349128326) (lf 1080949679992602652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577798375) (lf 1008926171352268890) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 1062972122102333528) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 1098953083654471688) (lf 9597689991)) (node (lf 58827026571307) (lf 116559171977280) (lf 15838576732) (lf 58827026571307)) (node (lf 8929206032956583854226) (lf 1080981565829988392) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194287) (lf 1004400583371014164) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 3309941) (lf 7231862348601457147924) (lf 11745239183)) (node (lf 63225878470707) (lf 123158389522528) (lf 1062957271447470148) (lf 63225878470707)) (node (lf 8120901719) (lf 1008901980485582894) (lf 8120901719) (lf 8120901719)) (node (lf 16577880279) (lf 1004410480452206634) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237141) (lf 1135014318145765392) (lf 93469494558756) (lf 1237141)) (node (lf 11658900734477227884572) (lf 8265123208911926280208) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 942187) (lf 1135023662652096576) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 891820484734795844) (lf 2105595) (lf 2105595))) (node (node (lf 1319055) (lf 1080958479508570156) (lf 9003056034351061729318) (lf 1319055)) (node (lf 1477237858288304136) (lf 9298122869240100470812) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 7584161833) (lf 1004392885984198664) (lf 7584161833) (lf 7584161833)) (node (lf 3473695) (lf 7453115184498247565320) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3260715) (lf 8707601867903835865096) (lf 155659)) (node (lf 1319057) (lf 981891932828155950) (lf 108863597101106) (lf 1319057)) (node (lf 1613965) (lf 1080958476085461032) (lf 1613965) (lf 1613965)) (node (lf 16040943787) (lf 1044909887320743944) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3359063) (lf 9002758782482003574796) (lf 2885902347)) (node (lf 33538124898341) (lf 963883580894396494) (lf 7305793462074738245692) (lf 33538124898341)) (node (lf 51132995510293) (lf 1008900880973873196) (lf 51132995510293) (lf 51132995510293)) (node (lf 17248952553) (lf 1004396186398179364) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715081) (lf 3383707) (lf 129752305074196) (lf 10805715081)) (node (lf 2007189) (lf 954842291477217296) (lf 7969939306820854759498) (lf 2007189)) (node (lf 120410684874907) (lf 113254932676662) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 14966898758) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 1008895937198424092) (lf 882795693092667428) (lf 6107389979)) (node (lf 1441187619047702560) (lf 6420241642551826022428) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7852597349) (lf 8855401038958056620110) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 1004421477447696454) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335443) (lf 3424567) (lf 129751499767816) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 117660831105078) (lf 111063828348996) (lf 88255274378863047984037892)) (node (lf 16175079631) (lf 131948911968296) (lf 16175079631) (lf 16175079631)) (node (lf 13429788193594314358828) (lf 860285394758287372) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740152582149) (lf 3408225) (lf 7969795157547918180364) (lf 24740152582149)) (node (lf 130303739125901) (lf 1008922875703066708) (lf 8707773033276978577468) (lf 130303739125901)) (node (lf 9002984002601856041108) (lf 8265069181109560524844) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 105014367060004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 734172510832263184) (lf 882786896999645204) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 7600842263873569800208) (lf 1044953867785830488) (lf 67623924949035)) (node (lf 68725987057693) (lf 1080966172667019322) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 15839518828) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569869) (lf 123156241842216) (lf 8560262117887677497380) (lf 51131384569869)) (node (lf 15369674949) (lf 954848888547098652) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 9298167936022699835476) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 1099000918181838922) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 8560172030501967134728) (lf 11074084997)) (node (lf 1035923583015338118) (lf 963877535123947578) (lf 129755928952906) (lf 1035923583015338118)) (node (lf 102158438020455122562727954) (lf 963883575726948392) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584211051) (lf 76972190040076) (lf 7584211051) (lf 7584211051))) (node (node (lf 6346382602072256233604) (lf 3342701) (lf 909804096717406220) (lf 6346382602072256233604)) (node (lf 11142328850567594852366) (lf 1135024766928781398) (lf 891820484533469252) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 8855419034664868462636) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549861) (lf 972868785353195558) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108525670533) (lf 954852740864573456) (lf 1044916484390486036) (lf 117108525670533)) (node (lf 9224227823600260169882) (lf 1080943082922835984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695256) (lf 1135009369001230394) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1139548161054703804) (lf 1004411581171810364) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 270359) (lf 878304193461829676) (lf 11140825126) (lf 270359)) (node (lf 7047012421) (lf 7896134290838605381660) (lf 7047012421) (lf 7047012421)) (node (lf 16040911015) (lf 1080987063925211232) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 127558314950748) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208351879) (lf 3490121) (lf 81373255860236) (lf 11208351879)) (node (lf 90068884532267570048622626) (lf 119857706909760) (lf 134156257230956) (lf 90068884532267570048622626)) (node (lf 48933972369477) (lf 1080983764853276712) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040911023) (lf 1004410478975811604) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 3408249) (lf 8560027921910960783380) (lf 11745222791)) (node (lf 12550824083) (lf 1135039058432458864) (lf 9003074065242245660740) (lf 12550824083)) (node (lf 8120967257) (lf 8855364992568851546158) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950943320) (lf 1004421475568648234) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1777815) (lf 783715955829489692) (lf 97867541135396) (lf 1777815)) (node (lf 16980091067) (lf 9298167898639304491024) (lf 16980091067) (lf 16980091067)) (node (lf 1990885) (lf 1008926169741606976) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 945863680263340100) (lf 2105535) (lf 2105535))) (node (node (lf 1269903) (lf 1135001672419213347) (lf 108863060230186) (lf 1269903)) (node (lf 12175256455500754599946) (lf 9298140883638609985564) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957033582820) (lf 9127583752) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195173) (lf 6051198663690790535176) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 747672311108517896) (lf 1106053)) (node (lf 319523) (lf 95668451344430) (lf 127555295051826) (lf 319523)) (node (lf 1695823) (lf 927837185984806952) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 860268902083624972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3539287) (lf 103363488743436) (lf 11476770955)) (node (lf 59927477723179) (lf 1008919577168183374) (lf 8707746011679214305340) (lf 59927477723179)) (node (lf 134704738771155) (lf 7822257251347178405932) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852679219) (lf 1004400584444756004) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 3539327) (lf 7305712375291212873748) (lf 3422724115)) (node (lf 1098981675118133396) (lf 1080943082922639376) (lf 8560262138778398425162) (lf 1098981675118133396)) (node (lf 999919527894007962) (lf 8053588022) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250203) (lf 14094426194) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 107212853674012) (lf 7969885242734605287460) (lf 14698127515)) (node (lf 1441222253865320480) (lf 7600833263271384809500) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693637) (lf 9298140911126400680014) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 1062958370959122502) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 872488965) (lf 3359035) (lf 8560090965708674318344) (lf 872488965)) (node (lf 1026915284114751620) (lf 123158389325878) (lf 127556503011396) (lf 1026915284114751620)) (node (lf 1974417) (lf 1080966172666970152) (lf 1974417) (lf 1974417)) (node (lf 139104127639725) (lf 882810539720867852) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 7748479264659274694668) (lf 9887652997285959254020)) (node (lf 130304812884109) (lf 1080980471888609364) (lf 8707809062073997606972) (lf 130304812884109)) (node (lf 48934106587207) (lf 7896161321232462676012) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867093) (lf 1062939679261450276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243039678521843730) (lf 878296495001272336) (lf 891794096254402580) (lf 1243039678521843730)) (node (lf 103916399648939) (lf 9297942718657935556624) (lf 9003056061838852423768) (lf 103916399648939)) (node (lf 12839492374438441861148) (lf 8265096210403906191418) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792886373586534460) (lf 1004406082942500914) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86322065875085) (lf 131952334995496) (lf 1098968476817260580) (lf 86322065875085)) (node (lf 1630279) (lf 7822257242551085383708) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8265123247394833252438) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 1044950569250971730) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 8560181037701221892104) (lf 13221601413)) (node (lf 57727112241161) (lf 1008913531397734458) (lf 127557442535506) (lf 57727112241161)) (node (lf 118211795902611) (lf 113257751363624) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449960527) (lf 1062972117002059788) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154255887) (lf 3441009) (lf 8560262104693537964044) (lf 3154255887)) (node (lf 131403384971407) (lf 1080983770423492698) (lf 909834883042984004) (lf 131403384971407)) (node (lf 9076798002144061472918) (lf 1008900882584829996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1044926379995160614) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 981874338628845584) (lf 9003056024455457079316) (lf 5838659603)) (node (lf 68723839311931) (lf 9298086833846011674640) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450662432) (lf 1008919572671742016) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 1004421476776607804) (lf 1056879) (lf 1056879))) (node (node (lf 221199) (lf 954857689941966892) (lf 7231970444888118886438) (lf 221199)) (node (lf 7047012361) (lf 8043735265026314502172) (lf 7047012361) (lf 7047012361)) (node (lf 9076870068535266164902) (lf 122610042732607) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 134155384815708) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 7969660049559096819724) (lf 13356032135)) (node (lf 96218878664843) (lf 123151745310784) (lf 7969840214434912895026) (lf 96218878664843)) (node (lf 64327672045651) (lf 123153356161064) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129856946281) (lf 1004413777510744084) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 3506553) (lf 93468420816916) (lf 1187857)) (node (lf 1466533) (lf 6346382602065745772560) (lf 945864779573641286) (lf 1466533)) (node (lf 15101272277) (lf 8855392014166615818286) (lf 15101272277) (lf 15101272277)) (node (lf 13872528070710259417176) (lf 1062942977796333610) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14563844233) (lf 837759151358033948) (lf 111061680865316) (lf 14563844233)) (node (lf 12684992669) (lf 783712100156768284) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 1080987063388209216) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 107758314094655) (lf 2056383) (lf 2056383))) (node (node (lf 1826967) (lf 95668450803758) (lf 11409260586) (lf 1826967)) (node (lf 14698537163) (lf 1080949680529866780) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 846751503112175624) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 7231790284410349322248) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 103363220307976) (lf 1597573)) (node (lf 1368227) (lf 102265520603190) (lf 108864268189756) (lf 1368227)) (node (lf 12322920488879339913230) (lf 1080959575597105192) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129722662957) (lf 1004392886252634124) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11476885643) (lf 3490139) (lf 115458116829196) (lf 11476885643)) (node (lf 59926403915789) (lf 113262784872526) (lf 891816086486958140) (lf 59926403915789)) (node (lf 134704470319253) (lf 954857684640202796) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846332147) (lf 891802892548751396) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 10939293760) (lf 801722103706828820) (lf 5570453523)) (node (lf 65424633159703) (lf 774698304369164304) (lf 9003056054142271029322) (lf 65424633159703)) (node (lf 53332555817045) (lf 1080980466318344246) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084829) (lf 14967046232) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698111115) (lf 95668450738216) (lf 9002902910864219226148) (lf 14698111115)) (node (lf 614467) (lf 8264916049926136627228) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 8265105231896812109908) (lf 6778560549) (lf 6778560549)) (node (lf 17248952545) (lf 1004418179181199434) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 7969840191345168711688) (lf 1409392645)) (node (lf 30239321546759) (lf 138551552344118) (lf 13288308806) (lf 30239321546759)) (node (lf 50033618231379) (lf 116553870213160) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104396091565) (lf 1004411577950584844) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537246859) (lf 3260771) (lf 8707709956493916209164) (lf 10537246859)) (node (lf 1062952877763674252) (lf 981902379597906006) (lf 8707836083671761879100) (lf 1062952877763674252)) (node (lf 47834326425623) (lf 954857687056285740) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250681428) (lf 14966636582) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537312403) (lf 107212047826960) (lf 7748542319452104507412) (lf 10537312403)) (node (lf 138001394393243) (lf 837748699823554576) (lf 9003074085033454960744) (lf 138001394393243)) (node (lf 778331) (lf 8265105217603160948794) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 1004418177570586674) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386137229) (lf 8053612584) (lf 93469628776486) (lf 103914386137229)) (node (lf 127008023109831) (lf 9297996768450533867548) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 1008923972329013334) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 118753631895640) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3342661) (lf 972852292477452296) (lf 1105927)) (node (lf 1333122667058085896) (lf 1135009371618508858) (lf 127557845188696) (lf 1333122667058085896)) (node (lf 120410953375891) (lf 1080980466318344232) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449731119) (lf 1004396185324437524) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3539313) (lf 1098955282677727244) (lf 5301723143)) (node (lf 1071961176664227982) (lf 1135026965952036954) (lf 972885277826285636) (lf 1071961176664227982)) (node (lf 5973401685) (lf 1135001672419835948) (lf 5973401685) (lf 5973401685)) (node (lf 7986896951) (lf 1099000915765919782) (lf 7986896951) (lf 7986896951))) (node (node (lf 1761431) (lf 1008913528579162128) (lf 7231871364596804927524) (lf 1761431)) (node (lf 35738221912093) (lf 9298113855443775946768) (lf 35738221912093) (lf 35738221912093)) (node (lf 843877) (lf 981901273039798336) (lf 843877) (lf 843877)) (node (lf 1007711) (lf 1044940129527726140) (lf 1007711) (lf 1007711))) (node (node (lf 778255) (lf 981879287706239020) (lf 909818390368567334) (lf 778255)) (node (lf 7047159817) (lf 9298113862040845713436) (lf 7047159817) (lf 7047159817)) (node (lf 66528037642341) (lf 1004379691844468744) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 5460866824533992112136) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2751537157) (lf 3440975) (lf 90169349013516) (lf 2751537157)) (node (lf 102816082649227) (lf 8053588003) (lf 891810588928819250) (lf 102816082649227)) (node (lf 64327135158293) (lf 138546787581992) (lf 64327135158293) (lf 64327135158293)) (node (lf 1657395039200723052) (lf 1004421474092253204) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784716) (lf 3375485) (lf 103364025614356) (lf 1224996691971784716)) (node (lf 16443220147) (lf 7822122127965194256400) (lf 8560262136579375169606) (lf 16443220147)) (node (lf 67626206978131) (lf 8855446057362144362542) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615675) (lf 14966734898) (lf 8389615675) (lf 8389615675))) (node (node (lf 1777825) (lf 927831143905607708) (lf 127554355527716) (lf 1777825)) (node (lf 1135011022429847708) (lf 927827290380107804) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925315) (lf 1135039055815114816) (lf 1925315) (lf 1925315)) (node (lf 1958079) (lf 1062957271447494724) (lf 1958079) (lf 1958079))) (node (node (lf 4362346525) (lf 95668450885678) (lf 882798991627550762) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 94561624227880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960523) (lf 1004411577682149384) (lf 7449960523) (lf 7449960523)) (node (lf 3326247) (lf 8559955857719852957704) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3522857) (lf 7969732104954111623176) (lf 155653)) (node (lf 1319069) (lf 954870335063883822) (lf 8707908131370195288106) (lf 1319069)) (node (lf 13624713357) (lf 963864884028997672) (lf 13624713357) (lf 13624713357)) (node (lf 16846266603) (lf 1004421473286946824) (lf 16846266603) (lf 16846266603))) (node (node (lf 79174032212100) (lf 3227987) (lf 6272640659568023879692) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 138551552344128) (lf 8707836078174203740210) (lf 8633913990596238000266)) (node (lf 48933972254741) (lf 9297942734051098345516) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194345) (lf 1062972117538930708) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956873) (lf 3506557) (lf 118757188632596) (lf 9731956873)) (node (lf 2007229) (lf 774698303698042896) (lf 1098987168514932806) (lf 2007229)) (node (lf 104576584825608357357895706) (lf 102258876825654) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 14966882372) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 7305793448880598712356) (lf 3959660571)) (node (lf 516143) (lf 1080949679992406044) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 8855392031758801862734) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 1004413780866187334) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204363) (lf 3326259) (lf 118756383326216) (lf 1204363)) (node (lf 55528357437477) (lf 113262784528438) (lf 129754989428796) (lf 55528357437477)) (node (lf 1843407) (lf 116553870131240) (lf 1843407) (lf 1843407)) (node (lf 13429734148749317144620) (lf 12818939916) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 15944059559947) (lf 3342685) (lf 134149814779916) (lf 15944059559947)) (node (lf 130303739125925) (lf 981901277938794580) (lf 7969903270327254335548) (lf 130303739125925)) (node (lf 1098997070630109380) (lf 94566053576748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846315731) (lf 1004418176631062564) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 13087211555) (lf 7453367392674450538516) (lf 12013756563)) (node (lf 33539064487979) (lf 774698308798349328) (lf 1044950569250947154) (lf 33539064487979)) (node (lf 68725718605853) (lf 1135030259721961526) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366077) (lf 15571083368) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 13086752808) (lf 945846087875969060) (lf 33537050976269)) (node (lf 1728707) (lf 7822203199355556839452) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 9298140914424935563348) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 1044946171204460618) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 7305793433487435923464) (lf 4630814725)) (node (lf 127005338427527) (lf 954865386523361338) (lf 118760812511306) (lf 127005338427527)) (node (lf 102158438020456222141603906) (lf 8053588008) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980484269) (lf 972854491702034444) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537246853) (lf 3244397) (lf 891789698207891468) (lf 10537246853)) (node (lf 61026049810471) (lf 117658683899990) (lf 8707908141265799938108) (lf 61026049810471)) (node (lf 135804250415315) (lf 963864886311043116) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549875) (lf 1004413778718703654) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295474325) (lf 107212047908880) (lf 945837291782946836) (lf 14295474325)) (node (lf 9224227824150620029098) (lf 963849490866372624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 1008908579166224442) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131196) (lf 1099000916571226162) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 846763051944411276) (lf 94568939175980) (lf 111061815083046) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 85769960554524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 9298167939321234718810) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 1099000919121363032) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 9003056017858387312648) (lf 10134560903)) (node (lf 32438613270539) (lf 116561319460928) (lf 16375513180) (lf 32438613270539)) (node (lf 8929206034056095482002) (lf 117655797940264) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943823) (lf 846758100181942292) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 3342709) (lf 7305649324896429572116) (lf 13892722831)) (node (lf 11289668611578869858322) (lf 1135030262339436640) (lf 1098986069003305028) (lf 11289668611578869858322)) (node (lf 6510288981) (lf 95665565204526) (lf 6510288981) (lf 6510288981)) (node (lf 16577781975) (lf 1004411579963850794) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563860629) (lf 89620666974236) (lf 6936741473815424745508) (lf 14563860629)) (node (lf 11658900736126696652828) (lf 981863891657768976) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 106994141370981130044981282) (lf 1008923970718318656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 1004411581708681284) (lf 2105591) (lf 2105591))) (node (node (lf 1564833) (lf 1080971124496269356) (lf 97867943788586) (lf 1564833)) (node (lf 1663051) (lf 8265123215508996046876) (lf 1663051) (lf 1663051)) (node (lf 8121032745) (lf 747672311309844488) (lf 8121032745) (lf 8121032745)) (node (lf 3490079) (lf 630578720796672008) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 9002749773083725561864) (lf 286739)) (node (lf 1843361) (lf 1008901984982138926) (lf 115460666966066) (lf 1843361)) (node (lf 1941645) (lf 94566053412904) (lf 1941645) (lf 1941645)) (node (lf 16846250187) (lf 1062924286098661384) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3408215) (lf 93467883945996) (lf 5033517067)) (node (lf 24741897609229) (lf 963883583041880142) (lf 7969876248729490063420) (lf 24741897609229)) (node (lf 64327672045589) (lf 1080958476085542956) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837160) (lf 12819136548) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 720655664502898824) (lf 3408255) (lf 134150351650836) (lf 720655664502898824)) (node (lf 16443220133) (lf 963849490866176016) (lf 945866978596896842) (lf 16443220133)) (node (lf 138003407855771) (lf 116553870213174) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 13557555274) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 8560172045895129923620) (lf 10537361555)) (node (lf 1441222253865320508) (lf 774704901438930972) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7047258181) (lf 9298122896727891165262) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 108858027245638) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597587) (lf 3473719) (lf 134149546344456) (lf 1597587)) (node (lf 10773348921001831055364) (lf 119857706909750) (lf 115461874925636) (lf 10773348921001831055364)) (node (lf 16174932113) (lf 102258876825640) (lf 16174932113) (lf 16174932113)) (node (lf 139104396091627) (lf 1004400582834143244) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740957921293) (lf 3440993) (lf 801717705660317708) (lf 24740957921293)) (node (lf 103915460010125) (lf 1008922871206674499) (lf 9002920938456868274236) (lf 103915460010125)) (node (lf 1098995421161226388) (lf 8855364991469339918380) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 90166329573412) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 878287698908119056) (lf 8560172037099036901396) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 7822203192758487072784) (lf 1062968266563747928) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 102262634971194) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 16376127604) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 123151745310760) (lf 9002983975657512042532) (lf 85835946946058649289785356)) (node (lf 14295801989) (lf 1008892084880850972) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 1080980466855444564) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 1004421478253002834) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 9002893888271801679880) (lf 13221568645)) (node (lf 126455045701766) (lf 981886984287633466) (lf 134153975529546) (lf 126455045701766)) (node (lf 102158438020456222074355730) (lf 981897974504865832) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211047) (lf 1044912086343999500) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 3285391) (lf 945832893736435724) (lf 1171471)) (node (lf 11142328850567594819598) (lf 1008926174237950042) (lf 8560181070686570725444) (lf 11142328850567594819598)) (node (lf 9076798002144061571270) (lf 981879284820557868) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549845) (lf 1004421475300212774) (lf 16980549845) (lf 16980549845))) (node (node (lf 14295474325) (lf 954870333050617872) (lf 1062930883168403476) (lf 14295474325)) (node (lf 1548349) (lf 79172890787856) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517664) (lf 954876376337989696) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153060609204256956) (lf 909830485197799484) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 270351) (lf 94568939257900) (lf 127554489745446) (lf 270351)) (node (lf 4765294601) (lf 8043708243428550230044) (lf 4765294601) (lf 4765294601)) (node (lf 16577781959) (lf 9298240000213807661152) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 129755190755420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 6567707499954620760076) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 119859854393408) (lf 7231970451485188653106) (lf 90068884478223274941366282)) (node (lf 64327403610195) (lf 119854821228584) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040714415) (lf 891794096455729172) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 3424633) (lf 9002749779680795328532) (lf 13892706439)) (node (lf 16308986035) (lf 1135039060579942512) (lf 7969903275824812474438) (lf 16308986035)) (node (lf 123709622509781) (lf 927837188803641390) (lf 123709622509781) (lf 123709622509781)) (node (lf 13872528070710259515496) (lf 105014769713194) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1319061) (lf 878297595318222876) (lf 103365099356196) (lf 1319061)) (node (lf 103916399599773) (lf 9298239956233342550032) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876163) (lf 1080983764853276736) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 1004418178778546244) (lf 2056439) (lf 2056439))) (node (node (lf 1564827) (lf 1135001675037114412) (lf 111062083518506) (lf 1564827)) (node (lf 12175328513094792527882) (lf 8855446047466539712540) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15638249700) (lf 14966390792) (lf 15638249700) (lf 15638249700)) (node (lf 3227941) (lf 81372987424776) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 9002758780282980319240) (lf 1138821)) (node (lf 352291) (lf 107214061633582) (lf 129754318340146) (lf 352291)) (node (lf 61028197556295) (lf 954858784151683112) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 666609717040283660) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3359067) (lf 107761535320076) (lf 13624254603)) (node (lf 59926403964941) (lf 1008919579315667022) (lf 9002893916859104002108) (lf 59926403964941)) (node (lf 119311307530389) (lf 8264979109117012951084) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986896947) (lf 1004406082002976804) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570207763) (lf 89620667195420) (lf 7453286327881157722132) (lf 5570207763)) (node (lf 30239992635415) (lf 79172890591248) (lf 1044946171204436042) (lf 30239992635415)) (node (lf 1126021967331868826) (lf 138546787123254) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846119099) (lf 14966997074) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 1134996726765027356) (lf 891802892347424804) (lf 12550627475)) (node (lf 1597507) (lf 7822194192156302082076) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1008919574282502222) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 1062972120894373958) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 7231970428395444469768) (lf 1409359877)) (node (lf 1368103) (lf 131952334995510) (lf 129755526299716) (lf 1368103)) (node (lf 16175079569) (lf 102262634922024) (lf 16175079569) (lf 16175079569)) (node (lf 15906726061) (lf 882782499154460684) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997286160605188) (lf 3539297) (lf 7969840193544191967244) (lf 9887652997286160605188)) (node (lf 846771849111306380) (lf 116561319755860) (lf 9002956967253887303740) (lf 846771849111306380)) (node (lf 65426915254343) (lf 8043735273822407524396) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306045013) (lf 1062972118612672548) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1243039678052057092) (lf 783715955024183312) (lf 8560181044298291658772) (lf 1243039678052057092)) (node (lf 103916399648923) (lf 79169132609552) (lf 9003074076237361938520) (lf 103916399648923)) (node (lf 12839492374438441811996) (lf 8855392020763685584954) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067245805) (lf 1004410480989077554) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186381) (lf 131948912074792) (lf 8707908128071660404772) (lf 103914386186381)) (node (lf 5839118407) (lf 8264979100320919928860) (lf 5839118407) (lf 5839118407)) (node (lf 7449944167) (lf 981902374564741206) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 1062964968028889170) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 9002902895471056437256) (lf 13221666949)) (node (lf 57727112224777) (lf 1080966176089964602) (lf 129756465823826) (lf 57727112224777)) (node (lf 133605361361107) (lf 1135020364117164072) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449960495) (lf 738671709124853780) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301739535) (lf 3457393) (lf 8707836057283482812428) (lf 5301739535)) (node (lf 855780147877691534) (lf 119854821228579) (lf 7969939303522319876164) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 9298167914032467279916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 1044957720237375526) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 981891930814890000) (lf 6272640672762163413028) (lf 5838921751)) (node (lf 33539064438813) (lf 8265096187314162008080) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821465) (lf 1080977167783411776) (lf 17248821465) (lf 17248821465)) (node (lf 1056863) (lf 105015977672764) (lf 1056863) (lf 1056863))) (node (node (lf 778267) (lf 954870334929666092) (lf 846767995585265702) (lf 778267)) (node (lf 7047159877) (lf 8265096193911231774748) (lf 7047159877) (lf 7047159877)) (node (lf 1908841) (lf 12818571356) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 1062977062656868447) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 666609716838957068) (lf 7305658333200028598407)) (node (lf 129204361732267) (lf 123158389325888) (lf 846774592655032370) (lf 129204361732267)) (node (lf 51132995624981) (lf 1135030259721961512) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323242088) (lf 945837291984273428) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 3539321) (lf 7231889370199221420052) (lf 10035172900632860393480)) (node (lf 1466517) (lf 6420169578360718196752) (lf 8560235114981610897478) (lf 1466517)) (node (lf 123159866687700) (lf 954858786567913518) (lf 123159866687700) (lf 123159866687700)) (node (lf 13872528070710125199448) (lf 1062972119015325738) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 1777813) (lf 878304192388087836) (lf 115459727441956) (lf 1777813)) (node (lf 16980091053) (lf 85765531172892) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 123153356161088) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 107758515617860) (lf 2023663) (lf 2023663))) (node (node (lf 1564815) (lf 107214061092910) (lf 127554758180906) (lf 1564815)) (node (lf 15772278987) (lf 9298239962830412316700) (lf 15772278987) (lf 15772278987)) (node (lf 8255283307) (lf 1004406080123928584) (lf 8255283307) (lf 8255283307)) (node (lf 3162407) (lf 7305577260705321746440) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 107761266884616) (lf 1138823)) (node (lf 1400995) (lf 107214866432054) (lf 115461338054716) (lf 1400995)) (node (lf 13893198023) (lf 95665565057064) (lf 13893198023) (lf 13893198023)) (node (lf 68727060930605) (lf 747674510333100044) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 3178845) (lf 118756651761676) (lf 13624369291)) (node (lf 59927477723149) (lf 1135020366734786638) (lf 8560181066288524214332) (lf 59927477723149)) (node (lf 134704738771141) (lf 963864884029161516) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 1004411579561197604) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 116561319460899) (lf 8560090972305744085012) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 774698305040252944) (lf 9003074068540780544074) (lf 11437512784544503578662)) (node (lf 68725987057755) (lf 1008923970718318646) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727732019293) (lf 1564764) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14698373275) (lf 10939187240) (lf 7969903257133114802212) (lf 14698373275)) (node (lf 680003) (lf 8855211860285916020764) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 963886876543598676) (lf 15906709733) (lf 15906709733)) (node (lf 141304157569248) (lf 972888576562495562) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2483134469) (lf 3178813) (lf 846751502910849032) (lf 2483134469)) (node (lf 56628540153895) (lf 102265520652346) (lf 127556637229126) (lf 56628540153895)) (node (lf 63228026200147) (lf 117653516058664) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175177901) (lf 909804096918732812) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940485) (lf 3309923) (lf 9002857861673805905932) (lf 9731940485)) (node (lf 8707709974640019669132) (lf 1008923975214694486) (lf 9002983988851651575868) (lf 8707709974640019669132)) (node (lf 65426780905495) (lf 9298113870836938735660) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724918087124272316500) (lf 1004400584578973734) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220755) (lf 837759150552727568) (lf 7969903248337021779988) (lf 1220755)) (node (lf 102816351084699) (lf 8264979093723850162192) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 963872582892437562) (lf 778327) (lf 778327)) (node (lf 141304224719037) (lf 1004421476105519154) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6936696433977169445004) (lf 13087211560) (lf 6936741474914936373286) (lf 6936696433977169445004)) (node (lf 118211393151111) (lf 954848888547180572) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 9298167937122211463254) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 122610042765400) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 8560262102494514708488) (lf 2617319431)) (node (lf 1333122667058069512) (lf 1135014320964337722) (lf 129756868477016) (lf 1333122667058069512)) (node (lf 8929206034056162730178) (lf 116556286296104) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194347) (lf 12819005460) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 3178869) (lf 8707908114877520871436) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 1080987066810892384) (lf 8560262135479863541828) (lf 8781505959233624260750)) (node (lf 66526426882133) (lf 954858784151748654) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 12819185706) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642899) (lf 1080953530431176720) (lf 7969741127546529169444) (lf 14429642899)) (node (lf 68723839311917) (lf 8265105194513416765456) (lf 68723839311917) (lf 68723839311917)) (node (lf 876645) (lf 1008922871206674496) (lf 876645) (lf 876645)) (node (lf 974959) (lf 1062952873400983612) (lf 974959) (lf 974959))) (node (node (lf 86441664369572614215221262) (lf 981891932693938220) (lf 8707773021182350671910) (lf 86441664369572614215221262)) (node (lf 1477237858288320580) (lf 8043744272225569259548) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 8121032805) (lf 666607518017028104) (lf 8121032805) (lf 8121032805)) (node (lf 3359007) (lf 6051162634893771505672) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2751602697) (lf 3457359) (lf 6567779557548658819084) (lf 2751602697)) (node (lf 129205167055019) (lf 10939727936) (lf 909824987438334002) (lf 129205167055019)) (node (lf 51133264076869) (lf 783720897457799212) (lf 51133264076869) (lf 51133264076869)) (node (lf 1657395039200723048) (lf 81370236551188) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784712) (lf 3391869) (lf 107762072190996) (lf 1224996691971784712)) (node (lf 16443138213) (lf 8043483056850111528976) (lf 8707836089169320017990) (lf 16443138213)) (node (lf 67626206978123) (lf 1008901982096457774) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332443) (lf 12819333180) (lf 8255332443) (lf 8255332443))) (node (node (lf 1777801) (lf 927848736091652124) (lf 129753378816036) (lf 1777801)) (node (lf 1564735) (lf 954848888546983964) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 138546787582016) (lf 1925283) (lf 1925283)) (node (lf 1827007) (lf 1062972120760156228) (lf 1827007) (lf 1827007))) (node (node (lf 6509830173) (lf 107214061174830) (lf 909820589391822890) (lf 6509830173)) (node (lf 1663173) (lf 837764092583575592) (lf 1663173) (lf 1663173)) (node (lf 7449960491) (lf 909801897895477256) (lf 7449960491) (lf 7449960491)) (node (lf 3375401) (lf 8707529810309797806088) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 738665111853760520) (lf 286725)) (node (lf 10805813393) (lf 963877534318641198) (lf 103366038880306) (lf 10805813393)) (node (lf 15906463885) (lf 981879282806915112) (lf 15906463885) (lf 15906463885)) (node (lf 15906726059) (lf 74773166784520) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3277139) (lf 91268860657676) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 954876381639639118) (lf 1044932977064902706) (lf 8633913991695749628042)) (node (lf 64327403610133) (lf 94562295398444) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175177961) (lf 1099000914557960212) (lf 16175177961) (lf 16175177961))) (node (node (lf 88520417976457) (lf 3539325) (lf 9932865556) (lf 88520417976457)) (node (lf 1351829) (lf 783705503087001616) (lf 9003056051943247773766) (lf 1351829)) (node (lf 104576584825607806998102042) (lf 954865381221548086) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599027) (lf 13289119814) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 981874339434151964) (lf 7748515306650433257508) (lf 6107144219)) (node (lf 1564859) (lf 85769960357916) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 9298113889528636407886) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 1004418178912763974) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335435) (lf 3359031) (lf 9127559176) (lf 1335435)) (node (lf 10773096719422698307588) (lf 116559171977270) (lf 134153036005436) (lf 10773096719422698307588)) (node (lf 1974479) (lf 117653515976744) (lf 1974479) (lf 1974479)) (node (lf 13429788193594314407980) (lf 9396019212) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 24740152582155) (lf 3318163) (lf 6936777489418304241676) (lf 24740152582155)) (node (lf 103915460059277) (lf 981901280086278228) (lf 909830484996472892) (lf 103915460059277)) (node (lf 972894631594852500) (lf 1135001672419377196) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16846315699) (lf 972867685841567780) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 138551552344099) (lf 7748515297854340235284) (lf 14161240211)) (node (lf 33539064487963) (lf 9297933711458680799248) (lf 1098993765584699474) (lf 33539064487963)) (node (lf 68725987057749) (lf 954865381221597242) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 15839256684) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 116559171977256) (lf 9002956954059747770404) (lf 51129237020685)) (node (lf 1613893) (lf 8264925057125391384604) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 8855446078252865290324) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 1062960569982378058) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 7969876220142187741192) (lf 9463472261)) (node (lf 95668720124038) (lf 954870335869190202) (lf 13556744266) (lf 95668720124038)) (node (lf 102157552558725185994768402) (lf 138546787123240) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9298240007368016167084) (lf 1004421473555382284) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988677) (lf 3260781) (lf 9002902897670079692812) (lf 11610988677)) (node (lf 11142112669538808283150) (lf 117660831383638) (lf 9003056046445689634876) (lf 11142112669538808283150)) (node (lf 119311441649815) (lf 9298122878036193493036) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662549) (lf 945847187588923430) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220741) (lf 927831143100301328) (lf 972858889547218964) (lf 1220741)) (node (lf 9224227824150620029082) (lf 981863889644290064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 9298167921729048674362) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975676) (lf 882808887433527356) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 846764701413179532) (lf 107213926875180) (lf 115459861659686) (lf 846764701413179532)) (node (lf 8486466157489704943750) (lf 1134992876326354972) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 9298239996915272777818) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 127556167467100) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 9003074032256896827400) (lf 11208302727)) (node (lf 58827831877675) (lf 117658683621440) (lf 129757942218856) (lf 58827831877675)) (node (lf 1744981) (lf 1135024762163740712) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 1004406080929234964) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 3252619) (lf 7748371182666264117268) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 1135030264486920288) (lf 8707908145663846449220) (lf 11289920813158002606098)) (node (lf 66526963769429) (lf 7822347324439237607470) (lf 66526963769429) (lf 66526963769429)) (node (lf 135805928259798) (lf 1004413778987139114) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1237129) (lf 107212853018652) (lf 7969759141945038684196) (lf 1237129)) (node (lf 12685107373) (lf 9298140877041540218896) (lf 12685107373) (lf 12685107373)) (node (lf 1892581) (lf 1080981565829988416) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 909834883244310596) (lf 2105583) (lf 2105583))) (node (node (lf 1826977) (lf 94568939716652) (lf 103365502009386) (lf 1826977)) (node (lf 58829979639883) (lf 8855419025868775440412) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033582820) (lf 1004393985495842824) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522847) (lf 8559919828922833928200) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3326251) (lf 91268592222216) (lf 548883)) (node (lf 1335331) (lf 1008913530592428078) (lf 118759201898546) (lf 1335331)) (node (lf 15906414733) (lf 1135001672419213352) (lf 15906414733) (lf 15906414733)) (node (lf 16846250155) (lf 1062972116733624328) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3424599) (lf 6936741460621285212172) (lf 9597722763)) (node (lf 59926403964965) (lf 981897979403911246) (lf 882808887232200764) (lf 59926403964965)) (node (lf 64327135043605) (lf 94566053494828) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 11006631972) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 3441023) (lf 6936777493816350752788) (lf 1204243)) (node (lf 16443220117) (lf 981863889644093456) (lf 8707809069770579001418) (lf 16443220117)) (node (lf 138003407790235) (lf 123151745286198) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 13556768842) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 1080953531236483100) (lf 8707745998485074772004) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 6862963500321660567580) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 8265123242996786741326) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 122608834805830) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 6936777487219280986120) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 119859854393398) (lf 118760409858116) (lf 10773348923200854310916)) (node (lf 1974497) (lf 954865381221548072) (lf 1974497) (lf 1974497)) (node (lf 16175177963) (lf 860290892316508172) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 7305757406889440149516) (lf 9887652990688889487364)) (node (lf 130304812884133) (lf 1008922877850550356) (lf 7969939299124273365052) (lf 130304812884133)) (node (lf 1098997070629994644) (lf 927836089292013612) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 68727597867123) (lf 122606553104420) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1243008891726479364) (lf 89619861667856) (lf 7453376399873705295892) (lf 1243008891726479364)) (node (lf 94905178124558541550600218) (lf 8264925050528321617936) (lf 1098997064119582808) (lf 94905178124558541550600218)) (node (lf 12839492374438441861204) (lf 1135009369000771642) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 16375513183) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 123158389325864) (lf 1044925280483508260) (lf 85837127663781805736280084)) (node (lf 15369543813) (lf 1134992876326273052) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 9298239993616737894484) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 115455097012306) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 7969885227341442498568) (lf 10000375941)) (node (lf 22542605918217) (lf 981891933633462330) (lf 118761349382226) (lf 22542605918217)) (node (lf 120410953392339) (lf 1008919572671741992) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211023) (lf 1062954524816015372) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973579) (lf 3375473) (lf 9002956940865608237068) (lf 1140973579)) (node (lf 96218744414351) (lf 1008926176385433690) (lf 8707755023276515573828) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 9298140892434703007788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547861) (lf 91265841201190) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 963859940119330832) (lf 1098959680724238356) (lf 1237015)) (node (lf 35738222026797) (lf 1134986279256588304) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095537184) (lf 963883575726948416) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056891) (lf 1004413780195098684) (lf 1056891) (lf 1056891))) (node (node (lf 778273) (lf 107213926957100) (lf 129753513033766) (lf 778273)) (node (lf 7047159879) (lf 8265069172313467502620) (lf 7047159879) (lf 7047159879)) (node (lf 16577781927) (lf 1135030259722158176) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 129749620613212) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 7453151215494289850380) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 123151745286179) (lf 7305757427780161077298) (lf 90068884532266470469812234)) (node (lf 48933972369429) (lf 1135026961187029032) (lf 48933972369429) (lf 48933972369429)) (node (lf 8855513644349823500462) (lf 1004411578487455764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 3449251) (lf 91269397528596) (lf 13892968591)) (node (lf 1089973376418857106) (lf 138551552344184) (lf 909835982554611782) (lf 1089973376418857106)) (node (lf 14564384981) (lf 9298086850338686091310) (lf 14564384981) (lf 14564384981)) (node (lf 13872528070710259515480) (lf 93464864456746) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14563942549) (lf 89620667088924) (lf 107763145932836) (lf 14563942549)) (node (lf 139100906021037) (lf 1134986279257047056) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876131) (lf 119854821228608) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 972885278027612228) (lf 2056431) (lf 2056431))) (node (node (lf 1826971) (lf 1135001672419401772) (lf 115460130095146) (lf 1826971)) (node (lf 12175328519691862294538) (lf 1008892086491807772) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16108036326) (lf 860285394489851912) (lf 16108036326) (lf 16108036326)) (node (lf 3260709) (lf 6567707497755597504520) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 93467615510536) (lf 1204357)) (node (lf 417827) (lf 1135002774548742190) (lf 134152364916786) (lf 417827)) (node (lf 43435743043599) (lf 981880382318559272) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930667) (lf 1004384090159480844) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3391835) (lf 108861046964236) (lf 11476787339)) (node (lf 33538124849165) (lf 1080977171206242382) (lf 7453376421863937851452) (lf 33538124849165)) (node (lf 134704470319301) (lf 837764096744439852) (lf 134704470319301) (lf 134704470319301)) (node (lf 7718199347) (lf 882795693293994020) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570224147) (lf 95668450910254) (lf 7748434233061047418900) (lf 5570224147)) (node (lf 65424633258023) (lf 1134986279256391696) (lf 1062960569982353482) (lf 65424633258023)) (node (lf 1126021967331803290) (lf 1008919572671742006) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9298289549712696230074) (lf 14497079384) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 8560181053094384680996) (lf 14698111123)) (node (lf 565315) (lf 7895981168451274506268) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 9298167932724164952142) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 1099000917913403462) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 7305757404690416893960) (lf 2483101701)) (node (lf 30239724216359) (lf 131954482479158) (lf 134153572876356) (lf 30239724216359)) (node (lf 131956429406352) (lf 1135009369000722472) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175177957) (lf 1004410478438940684) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720907) (lf 3162467) (lf 846753701934104588) (lf 86321394720907)) (node (lf 1062952877763674276) (lf 1135023667417153620) (lf 972880879779774524) (lf 1062952877763674276)) (node (lf 48934106488855) (lf 8265096202707324796972) (lf 48934106488855) (lf 48934106488855)) (node (lf 112434676557187077582389332) (lf 1099000915631702052) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046450943836164) (lf 878297594512916496) (lf 8707754996888236507156) (lf 10182981046450943836164)) (node (lf 103916399583387) (lf 1008885487811084304) (lf 1062977062656868444) (lf 103916399583387)) (node (lf 1826911) (lf 954865383637680186) (lf 1826911) (lf 1826911)) (node (lf 139105067245757) (lf 1004411580500721714) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88521223348365) (lf 8053391395) (lf 9003056033251550101540) (lf 88521223348365)) (node (lf 47834057990151) (lf 8855274910680699322396) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986815079) (lf 9298140915524447191126) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 1062972121699680338) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 8560199052099731406856) (lf 13221798021)) (node (lf 1333088032240467976) (lf 1080971125435793466) (lf 134154512400466) (lf 1333088032240467976)) (node (lf 120410819158163) (lf 963886874261880872) (lf 120410819158163) (lf 120410819158163)) (node (lf 7449927759) (lf 747678908379611156) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154239499) (lf 3482023) (lf 1044912086343974924) (lf 3154239499)) (node (lf 1071961176664260774) (lf 119859854639194) (lf 945863680062013508) (lf 1071961176664260774)) (node (lf 1777753) (lf 1080958476622889004) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 1062940778773078054) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237139) (lf 1008895936393117712) (lf 91270471270436) (lf 1237139)) (node (lf 68723570860077) (lf 8855391997673941401616) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272225) (lf 113257751363648) (lf 15101272225) (lf 15101272225)) (node (lf 1007735) (lf 103360469106748) (lf 1007735) (lf 1007735))) (node (node (lf 188431) (lf 963864889196724268) (lf 8707709970787567370278) (lf 188431)) (node (lf 5973254153) (lf 8855392004271011168284) (lf 5973254153) (lf 5973254153)) (node (lf 66528037642343) (lf 129757338239039) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 1099005860212703295) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3342667) (lf 6125057699778824273932) (lf 1122313)) (node (lf 102815948431499) (lf 131952334995520) (lf 8560136024794692288562) (lf 102815948431499)) (node (lf 64327135158341) (lf 131949449314344) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323242088) (lf 1004418175557320724) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 3187075) (lf 765693306687799316) (lf 10035172900632860393480)) (node (lf 2007219) (lf 6862891436130552741904) (lf 9002956972751445442630) (lf 2007219)) (node (lf 1794139) (lf 9298113871936450363438) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 1099000916034355242) (lf 2056315) (lf 2056315))) (node (node (lf 1319049) (lf 89620667170844) (lf 118758262374436) (lf 1319049)) (node (lf 16980091037) (lf 837755296490520604) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 1135030259721961536) (lf 1892515) (lf 1892515)) (node (lf 2023615) (lf 122608700588100) (lf 2023615) (lf 2023615))) (node (node (lf 8191210140627507527822) (lf 837765199141748782) (lf 129753781469226) (lf 8191210140627507527822)) (node (lf 15772377291) (lf 1134992876326813724) (lf 15772377291) (lf 15772377291)) (node (lf 7315742795) (lf 882780300131205128) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 7453151213295266594824) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 108860778528776) (lf 1204359)) (node (lf 1466531) (lf 10939269174) (lf 118759872987196) (lf 1466531)) (node (lf 16040714439) (lf 1135002771930857512) (lf 16040714439) (lf 16040714439)) (node (lf 68726792429613) (lf 1004393985764278284) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624500363) (lf 3244381) (lf 9395994636) (lf 13624500363)) (node (lf 11068532865973856010252) (lf 1135020368882270286) (lf 8707755018878469062716) (lf 11068532865973856010252)) (node (lf 119311307415701) (lf 981879282807078956) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 909817291058266148) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 117660831105059) (lf 7969840197942238478356) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 7600833256674315042832) (lf 972892974407680082) (lf 11437512784544503578646)) (node (lf 53332555816989) (lf 117655797940278) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732019261) (lf 778332) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8043618171440365453450) (lf 102265520603176) (lf 909817290856939556) (lf 8043618171440365453450)) (node (lf 1614019) (lf 774704905868115996) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 8265123246295321624660) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 1004421477716131914) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 8560136001704948105224) (lf 4630618117)) (node (lf 56628540137479) (lf 107214866481210) (lf 129755660517446) (lf 56628540137479)) (node (lf 50033483997203) (lf 119852807749672) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980484325) (lf 1004413776973873164) (lf 16980484325) (lf 16980484325))) (node (node (lf 95118293082253) (lf 3342691) (lf 7969876222341210996748) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 1008923977362178134) (lf 1044938474623041596) (lf 1062952877763625100)) (node (lf 103367511432038939215151126) (lf 8043744281021662281772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724936101522781798484) (lf 882796792805621798) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537312403) (lf 878304191582781456) (lf 909808494763917332) (lf 10537312403)) (node (lf 138001260109995) (lf 9297996761853464100880) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 981886981401952314) (lf 778319) (lf 778319)) (node (lf 141304224653501) (lf 97862910967858) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 720662262378037388) (lf 138549404860456) (lf 97867675353126) (lf 720662262378037388)) (node (lf 1035945575865442498) (lf 981870486714056732) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6912794663) (lf 1135024762164019286) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 1044953867785855064) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1044909887320719368) (lf 4764803079)) (node (lf 1400875) (lf 113260637044800) (lf 134154915053656) (lf 1400875)) (node (lf 8043744303020015894674) (lf 1135023662652096552) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194343) (lf 9932890132) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 3228021) (lf 9003056020057410568204) (lf 9731956875)) (node (lf 1466419) (lf 1080987068958376032) (lf 9002983993249698086980) (lf 1466419)) (node (lf 6510288983) (lf 7822257252446690033710) (lf 6510288983) (lf 6510288983)) (node (lf 7986798647) (lf 1004400584847409194) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 107212048367632) (lf 747687704271306788) (lf 14429642887)) (node (lf 68723839311901) (lf 963849493148254224) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 1080980466318344256) (lf 942181) (lf 942181)) (node (lf 909407) (lf 1062972120223285308) (lf 909407) (lf 909407))) (node (node (lf 1319067) (lf 1008900885470511148) (lf 8560262118987189125158) (lf 1319067)) (node (lf 1477237857080344584) (lf 8265105201110486532124) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 8121098345) (lf 1004384089891045384) (lf 8121098345) (lf 8121098345)) (node (lf 3408159) (lf 76974940848136) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740061023700435124228) (lf 3490127) (lf 6936714439023520940044) (lf 9740061023700435124228)) (node (lf 6862972516324592599178) (lf 8053612608) (lf 945853784457363506) (lf 6862972516324592599178)) (node (lf 64327672078421) (lf 7822203208151649861676) (lf 64327672078421) (lf 64327672078421)) (node (lf 1657395039200706664) (lf 122605479362580) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971768328) (lf 3416479) (lf 108861583835156) (lf 1224996691971768328)) (node (lf 16443138197) (lf 8264843985735028801552) (lf 9002983994349209714758) (lf 16443138197)) (node (lf 51133398212635) (lf 9298167915131978907694) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332411) (lf 12617244732) (lf 8255332411) (lf 8255332411))) (node (node (lf 972865490509791368) (lf 954852741669879836) (lf 134151425392676) (lf 972865490509791368)) (node (lf 532543) (lf 963856087935942684) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 7896161339924160348238) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 1098986074036666436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 927837191689322542) (lf 9002920928561263624234) (lf 4362346513)) (node (lf 1941707) (lf 94562295316520) (lf 1941707) (lf 1941707)) (node (lf 7181262891) (lf 1004413776705437704) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 90169080578056) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p35948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151426644cf8a8a133a28cc5430a3114562a185148a27150c28945178a86145a1e3c3a1078d0ac62d482b0a83b0e94a0e5405843a50122c1c5832855189e10d862685b3091c12685cb05b11f7e3ef81dc8f9f229c3e781348fff23bc3ff545782b650cc0bf5455905e22464598890905723bc4155361a6c20b9aa29c6630d1951460c881bca89f2164471544da7d2238a1e3c0730ba20f1aa25c0eb01ce00baa24c01b0ada08caa23c5390f2a153aa22d1072442069484f5143a28611b42438483224d510e1a89440a287450c23d84772251450e8a1848f25a911861d28460a88314a4a17543f8712038c9ba543d830a06baa1dc19b01be07da3edc8510fb550be101942ea827062c382843b0a05462e3868344a30f504c8c390e308ea462a2a9c5390aa50ec602683b0a87315142a084f4a86f171c2f6465d8cbe19742c24ff9915a23b647788ec9fcf14e40fe85290a9d3f867f08d5e9fcb40fc7f381a51ff53f866b3843b1ad93f6e7f08fe5035206ac7ed4fe59ff206947f24ff18b8e17a27f0cff11fc2069c81e53518b5e4d428a7d14f25ca11e499354358eca1db43a144618d521182a19c5450ff2507c37284d2a86348dc886847924ad11860948460a85f14e43ca854f27664d3aa16c3a30c221612158c051056208caa15c575004609321a3c387068d50a62fc80870aca09b445f880f9086203aa13c20503d20702a12c11f08c5508ea0d941ea84350842388469231150868d1847d230d507e033824ca83b150c2a2845ca837173c2e5877e85cf085c1735419853a41eaa0bc3a5023e1182a0ac70d068d504ea0990e708e243a2a09c48b08f24692a08c5f9042a0a4c9ca45598f2e1562a07c3a508c150361d085c50785217e10d85c70491204e42f88128d2b034c16645bd8b7a1a5418b856504861ec445f540b840e0dc4a034349870e0d22a04c3870e1a0d22a03c19103855016308809f05090b6e1c482daa807423484982932145500616b93ff8cd6199c2c253fd842a021c13753fba7f64b741e992c8a7f70f641e692faa7f31e1439753f782b613429b3c39b0bfe4d9c9f853f5807e4fba9f9c1df03d205fa9f8c215011a09ba9f7c593075121664538858a7db0454020847b26fe4fae9bc8134a7d3229c3e753e7872e069c9c188f927cb216c3e8c8430fa14d4602b8232a0b341648318477209120262b885730e2d1fe62e893508f87139c2a746db84021e4429c8651070a034c19188a9115e242c46b87dd102624243e188d527c60b3407d80fd0cf619f412f85bb00ba021c01985f90b1209bc4068809114e239c3d588b90ff200442b2824302a21b6c0ee876103021bdc1a453e38ca20e1406982ca91a323f447f88d087231e1c1bf820306ba0e429f0c6510c3a19ea1c7c789071d4f7e29c87910aa14ea62c8803727514db62c8936ca7bb16542fc8215010e4e1c13693dba6de1fa29ecc693090e044c09a82e727af20743e453d58742151c2a283c6a7a70234136481d91ee20729e8d3d10b32165497553d1a31e16448c853cfa2de093c8e153cd8252119218fc383063d4f2e2d18232a75f0dfc9d753c98b464f1e15193c580a208ca9d8c37f0f224ec49db88452787242c40953c1a1c2093c87753bf91561f5647f87d48e0f1c24383858484670864119424b8436092a9a8c21b26a14ef63858748a777061c28253b98ca219f29dbc651046e0b329dac53904064ebc2a893b3909a22c645988b0a7630e0c9d7c20307254eb6382818b0659156632e877e838f15042ac41c5838a077c0e353958aca4e5431448f9891e044c09b47eb8b1e08b23d9c7eb11f21eca9d5c10901094ea610893a7853208ba9d2c70d0efd4e8e3cb8742a74323143f6539f84220954116539d84aa08aa9cdc7230c514e662b6856707854e5e2b29395918623dc45b53938e46123435f5387842200f49c353918bee18920dbc211051608ba0d9c0cb036606dc0fb538f8fea230a9c6c855118b239c462538b8372041c06553898e4a1afa3d4c7a911c21afa9c3c29b045d21b643688f710a54e1643688f70fd14e0e2cb8043091e0ea29c0c47b022a04da9bfc599045d4df60fe81dd0a9e1f7448588a8a6f704dc9bcc7ef0f9b23343e647b590da23dc3da5377834e02d29bac66305b518ae04980ca8c4f171c037824c8abb18ac2ae8626a6e717dc3145361903a23dc46e516987120b623fdc5470cda108a3a6c29322d11d2e3a587630e991ec63d887fa900f4d8440353718ec219f4484885f9216233a42ec8f710d91e863d0885c800f001c002885ea6df23dc403536d8e4a18a29b5c15b03ed221e3d4888690bf0c9434982e890431ea441047a58f4a217a9b4c6e921494d9e1f693658f5a20329b1c62910da4d8647b88c290eb102415d47f791f21fda16ac38905a91eb63d68874a6bf127c9ae47f591ee1fd29aec39f07614d6e40f88e710114d6607f9357915e057e46b87c282bb05740af802ea6ab05640ab802ea6a7034c07e535180e609329a7c37f07214d3605680f4a697423414d91f6a69341ec8be829522c54d1e14d90a4a68b07840f481c2a09f0f2c1ec83d5209d08ae108822aa6871dac3b18191068d4d06035806f03ed4516235847d22893f767ee9341006600dc83453419fba3fac01e8fda9fbb00d401d80411fb94cfe14e829321194cf6149829922c5) (ReplayFast.packedGroup 6 0x514a0a0c869115d04ee0a0813b005d5416130832eaa0721fc45f5501917a53fe44784c0a907520c33d54fd8c2a10420a5c0c5029606faa32c79128ca5162a7bc0ad29ed53763c994dca9f70b5416d8667050953e69ab8552a9ef034c13080fb27c653d69e187bea9e708340e3461384ea184aa78c0dd083553be38a8518a9db0ed4a75c6e102aa130236fc6fb030a0e04295878703fa14e445488ab10661f54470832f065a06bc0d887310e5e4f4c04385f90d26044c31288c326de207445b826d05ce1b7c32c88baa9d3082c08654938c9e524aa73c0d508360f4c33e54e581a6538e9a794a301f5538632894dca9bf038c1389168a9bb529ca42867aa9b7067428b54d98fb6241aa6bc18b0e0a0cbaa6ac24f01e9534e0d887d701f553460c58504a99f0a1c15c54cd84be0ae2a65c1e303e205faa64c3f30a25531ea328550a98b528c9a754c38326145aa60c44f0a2152fe03e80fca97b061c29294bb8df21412a5cc3f30a2d52de3a084aea96b165414d938729674e8431454b1840a05140df549da93a1062a57c1d3295b0a3419754aba7860b2aa54c3f30cff067438a85168cf319fc3a98678a94f07eca52c793269d528e3e2884ca943038c8b4549f8f2a4d3aa4ec3e50821526e31f86c90e8552660d39108a92f4efc0d854958f2a4d3c9d98550a927035420c54918b3e17b2a47c8d50cf952360c281b0a9171c2c28b54898c9e0ed420d54878e9e4d3aa42c84f11b5520ea3d8552a903515c042547f830e1be421d8502a8fb1544a3dc8b111b151e643c87bea8ef198c8b454758cda45a2a39c20d28e313cc0e3546f8cb60b32a36c5a128d717142f65143a28650c23e3c0fd0f8e19f23ebc15f0fad51a64438856a8cf1be428148d191a21cc2a32c73128c723844555461a8b2517e9ab80fca8bb094c8bd545780c601940fb543b8f561f929acd35928b150ce0ee88bea85303ec33d87c78f8e236aa11c0bb005d239e37c88e6a833035407e5413a2de165c8bf54018f0e14ac2a753ef88ee43f29f6c8d50cf54f9e33182d6a7c320ec45a53dd84be0cba9ecd02b0b2640729e9c72f0b221cc236dc3870db506ce02781b2a7770854a14537d8a724df216cc21b05b14ed610d94568b7b084c2de53ab871250029cdc21b28454e4e10b93d8a717086ca1947c38f1a1f0a9bfc78527c14dde01d9376a6cf16449c9534d8b224e6a489c37f276924460fc934c921f150ca1d490d8a76504a2acc7090ab1242e046936692130a64a0c4695870a1a521c7c37f071d23fe10893ec91fb0e5c9f748f985364f7247bc04327cd23be2ff93d291cf14ec9dd48d780824dfa0dbc599036d1fae10887ea9167011c9c548a7808623e244dc04727550b9610b82e4844f0844113439386fe0e4a165c385059509ae10a826a84df0854137426d842a09b21f8c39b07e121460ff93528aa314e42a8432187060c82121c213048509061098240859b0e1416642c7870a0b1a1f6c39b07d90c761c1831c85930e14164422d842208b2114c211045108be108822e85d3085c174438d86fe0e321c5c37f07150ea61cb83a888930e7422443b987320ee2222c39d088911361ce844c888f0e7422345058a76141220cc53f08311f8642887e0909f2144427483b90a220ea418c8511061206e428881a900b214440247c790a21f1a0eec8b303b91f6645987d890ff22cc43f486b9166226a3e2c8b30f89210e459886a8023210c00847f390861fca3dec8430f79209642188248f57229c3d548a3914e228a3ddc8a70f75235646b88d490fb235c43e486991ae21a240bc8d7102d200646b8800911f23bc447486791de219a470c8ff11f9225e47f8896906b23fc41a481191fe204245dc90b11751ebe48587ae912b242c44a488b9216222a43cc90b10f120ce4858832904f242c41348cd919a2382450c8cd114120fe466883e913f239c44f487191ce21c23dbc8e70f6d22de47b88b68f3f23dc3cf488191ee22023b0c9130ec123064868760917f24443b048bd921e1d8245dc9090ec1180646086008acb22ec2b248b99172159245bc8b70ac91f9e45f85648fcb22f42b241dd8fca07723f1c7e303b91f863f381dc8fbb1f840ee47af8fba0772008c7af00211eae3d580108f4f1e9c00847a38f4600423cfc79f0021516e20e83faa74f08442c893a686630e04198432d87020cb2197c381065d141e29d85068a0714ec28144bf8a7a12fa260c53d0981106e29f841a87d70e6c1f543ef87360fba1f4c39b07d1112e1ce844a8a9f14e42a7454b8a72152a2a6c5390a9945162429144a88f080ca23518b870e462a1d8c39f0761507e10d941ea7ef15149fb542d843a50b2a0ac3872829502e060940aa84b0e94a12545984024f7a9d7c795275d4fc62ff93f0a79b1aa49e65383872e4e0a9c3c595270d50ae10481c6a73301a49cc53ad87024eb29bac38926e94d7e2d0935e85af0e2416b42dd87120b72211c547084509fe10e827e850708741414281843a0a02288c5430a210fee1d183fa88bb0e9422e434b870e0d2a1a2c38706890d0e1c38342849b086c126424984360922142c21d050911961d2846488bf0e9422f42478436091a1e2c3a1078913562a284d489a7151426944d18a8a1342177c21f05dd0a1e10e828687870e841e143bf87420efa1e0c3a10781118e1d28462899b)) (q (ReplayFast.packedGroup 6 0x1f3442b83a8ad1f165c021968f10b60ea2b47c1132d1d5a5e2b496958af21b42b49c4f9089554ce0ff9532ad231714b204f7f9efe0bcc746568f8fa204d2b46c79f0f915a2e462936cad1304d43e6885727055a0635e944d026d3dfeb40859b0b320bdc7bf5687808a59eab42c3a9271a1892b40cf0105ea5a02b41d639045559862ce9660ad033974712968105ee3cb2b40c0452c525a0c11796811e255a0e14496211dba0a2c1788efcad0311ec08a93eaa71311ec3489388acff0e1c1c49658acfb3cb423b8f12acf758e411656798d1e1af2b3bc479075158e6b1c87f0aceb0e1c1c486072cb159ce41587c0ace30a6c115566f8bf24d32b34c08909f20fbab24d3a10c494d6e1478edc9e0f0c949ad4eb9acd23c8c75c95f52c923c1c1e98de8aa7354e49b9566d8d3a503ab35c59f093a4d72b34ceb90712217ab33c7232c8559961c383892cc70afc15a8607050d598634385e6acbf004c1195645870e0e24140964504fd597634987270d7d596e42b8693119a1af2b2cc093050d595e1c383892cab184404f8286aca700dc3f55601ac024d9ab28c8dd26cd58d62c596348f671ecc115564f8a7e03740ee564d8226583ab1ac6932c69592e3b981ed092e1452b24c3892c8f1744039824aac8b15c400e824aac87165411793a126e55536aa681aeac630224b185641898658fe03483c4ac7b02342ff83eeac770224059563990b20ea2b1bd3eb045d58d637484870d7958ce0d0871906f558c63f887bb016558be3f788cd0d7158b634e86d0ac57010409a5629870e589e09486a905dd533605194cca6bf01549af5625918a18a2b0ad615015d4d6e001800504de4d6c174562390361d82b10c38707125842b0fc0570b5e4d72b0ec38707125442b0dd44d0269586609a944d0d79585e04380b2ac2b1edc3f6560580aa5812b09c5a126b95846049827eac1f04d49bc87eaac1b010409a93790459505e2619416ac1717141e256098d2e046c22456078b5612741d856058b565552b01c22f0d7a580646687eeabff01549ae55fd8b560ec2afdc6930d795156a2a84c0abf316841d855f7a6ae5712afac3892be7019c12355f18ca219eaaf7c3810df622eaaf6c79329c707fca7155eb909e1d82353c21d04360b5a351c6a70d4557a637d8730aacb00bca259564abcf010411355e5841a056c0e3876509a5578e36b84e30dd557863e48134aa5b0374a9655df82b605faaeec7650eea1a32aedc0c1040e070aaecc7b30459575e0ce87150a29518e3c39462abab037c070802eaba7063c0c695d18106020401755cfa9460e4aae6c1850df60cb2ae5c7990c8a0dbc3a455c98f0e14742a855c78f2a5712aa5c2012a9557161008552ab871b840aa8320ab8348f41e69232ab7f14ac62f55bd915a22bc47688d50de61d7433a55bb8a4a148c6d5549783fa061c28f94970a9d56e6850829b22f556de2ef8c70ab6b4be496d83cb265541ce0d481ab20e5333eada8ccf0a3e2e82adac51d0a562e62ad9c5df18f556c627584df1b6a14746df55afa2ee497414d909cab5b1be4a635347a2fe4d1c93555ab8dae1bbaad4c18d0379048e093812303ed569e81583cd247d56960c883690379568e1c3819103ed5686279935ca93f080c422949eab3f0a34746559da2da424c14691e6ab370d3caccc26129ad565e130834f0e0a062ca4f9595865e20d442355938c0e0a0aa04c37128115646101949eab1f1c14a6854078412501aac6c1ff27c61e4c9e18845072554fe056907a8be322eca9f45ef8bde159c2f8553783f21e442949536ab170fec2085589aa2e561e9ab80fa8fc71f8c07d5585808e032aac1c44f09a155ce3369572ab03183c142557fa8ea355aabec6f90e6155eea8a86da90fb21f4457557982b6134aab3c5272acd518e2a794630e5d531e3c394c6aaef512c16d5575874a0e8c289557381de0b6aab4c26127c655a41975423832207020a5c1e902b2055ca58814b284555c61fc95418336145aa7fc64f0f7e1f1443c88d92a8150a63c281f90c3a02b4a14487ba9fe21eaab7c19703ed55b627784d2aad753640d85569906a2052ab3c61d0f0e5164a3288af0eb24fb2027c04f019555961399168aac7174403983c4a8eb03bca3a55618f7a216a406c549086d1eae137805d0f562032aafc3ef10e21e9aaaed4630a9d460e81e91d5049e460aaadc35b2a9d55662e683c4a9731c2ca5c55578faa06c2aaac4a326b9554e1019494a9b70a0c13f861129b5554644b88aaaa9f4d3c0d8954d8fb22132aa5c0d501f555260ad84d4aa870614aa15547902619eaaa2c18d031e00baaa1c3592a25550620d83cf0cf91f8e0af87e2aa7f233c33d553d8bc601f43e3540983225022a94c65101a622a445793c302be23549f1952901f554ee3b2876d0e9154e63de88caaa6f5454a2c55358f321c343a455338f120d4ca71553184c2479aa97c6e30efd54b632d84188d471a8c3bf552b8cb60b2aa94c2950cf5549e3f48693116d5496a2d8410aa4721344588552aa4300fc059551f889e14543b684d0aa3b034c3289428aa370d7c1c746df83f2545c1ac86deaa33034c07d55178a561e1c2a85515915e23540af88a92786034c32893b90d2a094c07e55138df60cbaa88c6070501543e2d5935ca6d715149b5550d8f12542e9a787312a13238442355078baa) (q (ReplayFast.packedGroup 6 0xf0403483d91bfd3ba67d180a303ce07bc28e851f1dd22f6c0e1c30f03853ba605181e703de19143a0831103863d3c750829717293b9e05194fc9dbf16acaff4cb58a82150c76f8d9f196a14ac3228da49dbf15042a185290a5a33243228dc4997f32fc7304e2189f20b9265fcf2508ce128c24d84a1197e388404382151dbe3ef47d88fa31eee0e742ff858d007e0ea4429885b11020bfc7a0811b0d2e112400888b70966016c2d993d51f1d3b7e79284670946126c2508cbf1c42021c10a8edf1f363e7c7b4858d007e0ea4429885b11023b9c2b18ee91de30bfc79c4ee989363e6c1ce84a11f3e119c2a285470236112400884b300b60f047c24ee791020e74043821505fe3ce408d86970892004445b84b300b616cc9ea8f849dbf17fc76f8f6d09f259a4439888705ca0bfc79a4edf8bfe163401f83a910a62174b348f149c433b8c7738ee91de2163401f84f90752214c44082e505fe3b7a65fc4a30146104424d84a308ce3c9465f83111d323abc7528ea10b1a00fc1d484f910a6220417282ff1d2532fe250849b0946119c7928f591c420aa47e58cbf2dff0f5478d4cbf8a8215142a18f711eda3da427c8cc909be32fa710c4670946126c2508f59014615140f381ef0a86070c7108f711eda3da47bb8f4909f206acb7f8bdc9c4300f42c783a90b1e216c3f98e209eb300f42c78297061e3d247ac8f511e9e13e41d4885311020b9417f8f32aac30a54b0b956111f95c4e375971191da22f29c0c6912dde4e025e6c4f9179a0ed45ee47a78f4e21c49b15625ac4a237a7fccff90de51f7644787dcae1f1a4c35f570d90da23f2b85c7231b495c2622f941d002e15ac9ae5707892e5b42b82c5450a8e5b2ab81c7a910ad5c0605987b90f9a04e2b7fc5410a862f942708be8adfb1264b67566f852a59bab7dc57908c95be62a0854317b6369428f8daaadef150c2a396e3813e18441fd5689807604541ce84792dc64fd225dc0432d1112e625d84b9082e1054a1940db803a032a06cc0d901b61e7ab7ac5450a865b32b79c5450a86151c1df83c10ae200741fd5683808a5a0ab78c1352ddf513435f56ed8e920c143a1552b81ba54aab75c639086d5ba60fe96db0aa15b9e31c868cadcb15142a1851d0a562f72b71d3e502615b863c9864f03fe5b7ea478392adbb1e44a2c96dba8f619f2b6cc7930719523ea47884aadaf542439756d5823e1192b69c5450a86043c08a81131c8638b43548464ad9f15142a196ceada31a74a0e56cf823e117ab66c3a527995b2e03483c09f973ef47e583d51eed1cce3c38732ad931e64a1556c797b65b1628e8bd2ad871c540ce8348aa171e2437c950aad8317dcb42c5932d095afe29c85270d661f0c7fc86eead7b0daca0a56bb892e0ec29d2c79727494f5e0898693026a4f5c17456b98246124ca0756b786460a12b5ac06104815ace2e3824cad630a6c46b56af906a0cb2b56c56308955aae3e687b8ad374dec9c3567f8ce217aab3ac7f3270d58e614b822eac6f1c2c2885633850615c4125554f85720afc1b38286a80f05ec0b581f6a7fb064c28c536381120fb62fb83eca6b74e240d288e327d24e023fbc5f9052a4ff23d1c7f70f453f369f593869c5f1b2c3a24e2b811217dc9b183ec9c270dc4a03427784ee06641a1426782360ba4133822e9a0f0104192811304de202c9b788210fd20ba42af822e99bb51a41d442c38fe22164135c0450b360ea2045ce8d1efe022c2338f01008a166c66e8d071c56384c717826b022608bc3f893e9058604da683cefd0b36011423396392d5933767128e8d1e02166c022808b08ce3dfc75c8d07060a39742578cdd02fa37bc127967a99bb0c1466e8f2c9c931e3c9a796a70ddd337608982b31d721a4c66e824f02fa37a2683c4671e4e341c2cd80452c724d6c117408b81163c02133c81d0fd1099613382651dd9337602085991c9208b2045c08b1d1a3dfc66e8e249ddb084c11d823d2875337ea59822c99bb337472e848f19bd393e0fd954e99bb33746838edc9c930e1c3f887ef27d2233409b96330d7d341e153962099bb3be472e8cdd19bf0c147964cdd8226166c02283971d72084c1c383890d2658e446b822d0512337411d823d046e337c1328267287533761c383891a0e33741308c8885cb046c1724e338b363886022822e9bab166c1bec0452d550b9634b844a81173bf47468f7f011638cc7158e13008a166c135822f0fe24fa408982c3026e122c72442c383523922135c28905160a64710961d1c9d022e7468f7f1e020c4c77c9637011639720d1c00b05d1022e022859b2d5a1fb446287ef107e1fc49f487e9103a4dbc75c83870226122c776828b064a0b9417485630d1e09ac13782370586022c0d1969b186e0e1c097835f1859068e1be81a30da10df62d28fcc83471c641b181a31baa0df2776c48b008a166cb5687ed118a5abc77696752cfe17cc2b485791f9a18a438c86d09ddb122c77656af8512588477656ad845e0a2414596acac6f166c0228e5d2c6e58e411782892d5b588476e56378226166c022828b2c6d5aaeb1c822ead5317e431456a7909e23d26a0cd411a8e147c5dd56a5919a231ab51c2e9104a1f9ab50c78f0dde23d4427839286fb3ae41be8315046e07744268387185a30d4b4fc78f07255a7630a82b6ad371c643145699826e) (ReplayFast.packedGroup 6 0x4d862fb800c9fa73814a1c8ecc9f63381476684430f5a3d061e58ec09c0b0f3c2214bdf8a4a2f7a6fdc1130d264d84b1a4dd38422235c9ed88ee996b0f2c1e98df88833106478287218796110a20cc41908ce15aca0e85ab0e41106623383b108ce110c2a285430832119c1e98e0108de50e470247218e423f4c23d8fb08e43123423a8fb88833106422f45b5891a12047e244fb890211d47d64443ac1e110cb6a8cb509225c241cf96b709f61c84233939f1c1239846e98f411bf600d409a87c9103a220422482f30b6a0b9c0aa93ccadab3d041ed8dfaad6f4e7c70484432c1e3d04730812d03e6079c24e817eac1f4e7c704961f08873d046fd83d9088538262a285471c114e7e7a08dfb0baa4e7c6ef817507b632d29cfd60f08ce4e7ca1c8cb4ac1f3d046fd82551ba600dcb0744438a8a151c221545589265b429e6c69705ce1124ae186e128a9374e08a81131ba65c2435485b4a73f119c243846f2e313af61178e7f8fe24fa40974dd38a8a150c087811508ca5c22390c5450a861a443499709279a16d22ddc81d042e22dc17485f32d6d16d62a285471d79070e2dc85bb0baa374c65a817d1bf65c2c2dc85bb2e3a13ec6e98cb52e2e16d42ad85450a8600d40e18e7f273e1fc49f496d50e425c22b6ac11508f604d20e1c5b90b765c7427d85b31ba632d4b8b85b52daa3b0cb8a970908f6070ab8ac5450a86124422f9381803e09320e1c5bb0b7216ccb6a97152e3a13ec2ad81c303521c9c9c0571dae2e16d42dc85bb1ba632d4b8dc49d28715c6627d96d12e115c5e2dc85bb1ba632d41ec817d1bf55c561808f4aae1705d46ef4dd38b7216ec6e984fb0dd21754b8a970b1cc2377c73f814902e2317412a8dfaae1716e42dd84d70b6604b40f981e72e2e05fa6e9c5b90b76374cb8496d1092e5c2a6e9d7150b7216ec2ad85b306120c2c73f8dd30082045409a87cd0fde08b412a8dfb2e2f5c14a0f8ec2ae2b16e42dd97172e2a13eab8bc47f03855c5623385b90b765b44b84846903855c2e1ea85b49d7b3cdc1e38ebcae1315142a38ec9078e3e1ab7fc0c3010937ee2a285471bf60f1c6f356d58a8a151c1df565384aa594a73fc5450a8e39fab3cc40f1d31540604982829c2f12cc6da4ddf9e4a036470b8ddf081639aa71fc3cf07963dc2711ce232dee38fa9acc20126b153f67ec8fd30e523d82730c3071cc153e67d484f91f6d371e6e38bf4a7ab0a449cec1ab01653f2e39186b69f470c946a04f77864a1c9c6a04ddf9bbe0f2c73740d981b23ddc7924f8fadfe3c127bbcf772de63c2a7bbc3fd07963c126e3cdc70a3e37327acc29b051a3bd27a0d7051e153bc62d482329dd321749b14eaf8b1e4e7274ac607050939fe2dd85b91c133a241e38e9c997f080c3ca83932766511a0a9c671086d036679280d902a639fc7398cbf1cd638247378ddfae0a0f646ef4e09879639aa6e9c5450a8e16ec2dc8e59078e39ba6cccdd31b4532fe7438f25197e366473d4dd39b52147c5ec4d9987b60f3c6ef97051cdd32fe2c587ad1cee1a442398d991cde16e465f4d998a8a151c1df85b3197f003420485f71d091eb62a285430e431244b844419802e4d720a9c0d91e42106439087ad02ea5bf479281532dfa1fac27c83db079e2b5670097051f0d1fae2a085450a86370c29bc4df1b69054e29b85431ba63f147d684f915aa36640a947ad9e42036420c87212dfa3c943d687eb197e162c3748fad0d22119c79285d9001a36662fb84091f8532fe2a085450a863f147dc84f917a713ac2718db28fd715042a285430fd63f147dc846917a51fae79287710ed2150c3748fad08e613e420487432e163f0a3d6c5410a8a127c27a47219e4a1c840ba8f9e8e430f6c1e7871b9bfe5c147c2441982ea1062300c0d5040216dea7c80fc801b13e41cd966910e61eb444387e5001a112a2dac5450a8e16ec2dc84439d820f1c7b2415388e613e4348858b073659a443987ad119a221c3f286b7088a112c2da85b70b721c6c39081532a01106620c8171088513fe27f84fd2865110e7928f7107b637e220cc0d91e423c942c6803f0c020ea442d87f3088610643748cbf060e3aa412887ea997f3c9465a817107a6381265ac5450a8e3b341e38f8a8887110c7924bd389f2367c2708d988c03122423e8fc489f715142a38edb078e3e5a20cc41908870f547e244418a8a150cb6a4419807e16342a0854309120ea442b88cd083212946d18da90a3a1b0220cc4890b1a15142a1811f2cf211921dbc5a726b9070e2a285470b7616e476883c71f1d03667928cbf2da2398476f81c31f623ddc06c846b1f7a05cc1ec8e0881b332fc7928e611dbe03640e18f77007e163404483a910a60edcb688fb10736106408d82ff1e811066792879f08320f2c7c7441980b615142a383c0876f08441888eae8387070c1db84711e090edeb688f6d08fa3eb41ec81731c01070e06c96d1038613e478a41c38a86028c0f381ef076e070c5e943b78a82150c6cf80a308225b440d081ab196a14acb7c874106223d6474a42e5a8f619ea06cd6d11f363e8c7b4858d007e11c41d4885311023b9c06c82e51de103667d196d11f3611c47d4803f0b1a0ea4429839d0a8215142a384fb1dd2366c6c18aa90882110c06c8fcb1f0a16e41db88b70f3e194c043841910fe18027e5c5450a8e)))) (q (q (ReplayFast.packedGroup 6 0x32ac09c013002a03c29fdc06d0785130636b83b527f61302632cc7309be3192bbcd74d2ef1604604d81f6b01f136c6b04d599ad213a46ac580d8b02118ac05c2df27595f4ebe984aab013087410f8a6b2f0e28f260bc51d182d601e100904eb00b182c140580380a218aac00c35b17095ffe01083c28d57175405a445988b21aaabfec1fb06be0e3cb5397e0aff715cc2bc866eaff35c5426a57f783320a0abfad7b1164d5fce31c8742a9b314b4a6c57f1aea606fabf7c6c30e855fb63018646afd71dbc3b38746afd357bc37d835911f61cbaa3fc53d28fe1be444b88c0afcf177c37957e58b82179a332c6690cc91146277845085db0bb41a357e3973a0d7c66c57e18f061acc37757df899a1612beec1552ecd5f6e0c896bcafb30c243a257d78bbe02d2beac3030e895cfe180973e899b0e941d084ccafa7087c1d286a90b09279e4f389e90b0927864ef89e10b095f4643f9488af9f5f3c66984df19895f3e27584e319815f36be684e309b632eabe6ccb309d23312bb1c5df2ec51bd610e821b2ea9114622893f68de31bd43a886f0af97064c0df57c98d661cbabe3c1fd15f155b60ad956caf8b056c2779582af871b64bb4c78d2ed138fe71f854caf83025c14157bf81ba21ee0aa887aa9b31cbca6c81aeaabb5574af4487b876a1b8443d57bd822a3b42bddc35f17355ee62f283e2af6f1e342a957b582aa12fa71fd3bf1c7d1cce4708732af67077c28a487b90f6106abd8c52b06be50ba894d12922620f2c8a457af89da071aa46c1fd06aa5232bd6c5170a22065ca0757ab8f22154aaecc7910a954fee0eb841aa08f4fec823407fabb201fabd4c04507515e9e1eb95aeacf70114233967aaf171b3cbc5486990d20f8abd2c5bf07715e8e0ce819508c51ece02e87b28feb1fd4b5a57a1808a08b2bcfc78d040213ac2a9935701ed5ad62df96b4af3b209c190549d916221fc2a981cd29395e6e44b8846af330ff428b579781c653a2bcac1872ad655f2bc9d38507dd5e462478dd4af1f0f0c07582d4af1b01bc126578b875616c2bbec0912ef95e263c6975aaf0f06741a55785a69e5e0eb5386f2af03357cbbb8da6a09f1b64b5f5047a0ba413c823504da0aa41941e5904c898f01c426383c4aeff113c2525153a25a5c248a940db8026036abbec1b501955dee9c688fcaef305f40b384d2aeef080cbaf577589e255e28cdd19b20195db6bb68c00828305042a95773806a400abb8c6f310d321a4478576f866e0a12bb6c3b5180950ae279942aaed7080cbad576983fa5d6abb3c3b509815d9610184eb2ebd5d8e2f28c0aaec307c4086575f8f2a548cac8575d804a032abadc4eb1ff33fe42a9519b879a466a05ac6d90de502c605a800301615d66034940cae235c44379575791da234abaac0e305a919d645788d50ce95d06ba08c0a97fb2ffc607835317f95a36b468136aea7077c0f5810caea3081c0de574f988e0d5c616574d80d20f0aba5c81d05d15d26349811305d15d1e20f9714ae8b0f648315743988e0d845bc57418bbe3032b9fc2f3068d5cf609b800b01650b4616882809c5f1dbc3b38e2ead7315ac2b3824d003e0bba3d9c0370f65099e34b8266ad3700f4b4d4fcd807a3f32a2ad4552d7155963539564a7770a549dd4fbd8a363ef29eac08727a93f2e2c88fcaacef010cb3b56bf8f065afa9adc59126b556b628e95acac9b0104b26573bab72499a0a5c1e1029553863c994e0a9cb07fca72539babea4e6ab5bc1fd2d6d561e1009586a73f147c9cf5671807a59c2b9cc04104594dee23a937aa74b0e1c9d256b184225ac2b9bc03f07515cd62c99372ac9f0e14b2755bb8a3e56eab99c1ff2a3152561009494a8ff148ca3f47c38a721f0a9dbc385276d5ca614a9728ae630d6ca534eaf806e3abab5dc5ab2d75579627895e4ab9b0d64ae65417892a505aae5c70d2b955cbe0fd951aaa2f07f4a8b53f5872e4fd2477c21511dd235e10888d6ae5b012c9e54ed5825a398220cc4191da95caeb95972d14b60d444ca572d86a60d7c4b9572b947a2a0c1ac897686fb166c245837cae53021c2fc826cae4f53ec13f57258b3e50dab91c5c10b861dfaa32c52b28c95afe27396beae431b6418f571f84e25b0ab8ed313265613e499057198aea15b42f3571780e20f02304c60907f55c562e483c2ae1701b40fb57098912123c8a556d582263b423d9c24f0f6601fab63ceb9049e37a2072c54701ca07dab5bc51f0a9d5ab644f8884a9cf193c06a884d10961f1443f88d529ce03f2332c6650b09561e069958728b1556e0fe87952ab5244e3ca8912ad2718743c2867aac1f0354327841aac13024c142556f8ece1dbc3a153cd8416243cae885432add4e7e0c38e3e9f7b136448695510a993bde0fe81ae9c7f07f40d84e05909e4eba5e6cfab2dee3bda173c69305cd1c8622181e703de17543908e3f2e0e4e7c7028e471f5a036409681bf0baa03647de81a70a8a150c2a383fd179a3e7a9cfc40b1c7d4dee08a96929c7f1c8471f84429fa712ccb044fb18376024c153804e9e8304540898f3a9da301049bd822c9d930454b064e1fad8e2f52390c7212e363c1220cc4431e82175420c80d90816387a20cc44308323d02762c4f92d5a59a220ccfb11d9210647028ecd03863f4c24e8edb1da2162c348840b1c3e0ff42048ec51db2) (ReplayFast.packedGroup 6 0x12e629f84b8a697085cb5151e180865b028afc149095d1b2e3c6854e8b83457c9a597d90b820dd490245c18b82197c8af86612e9a478436586cd0bda0ec4c6f51e18b82457c3b7876726961d14c71817d086a1dd4330865f2ef20bc433197f723c25f64ba6868526925f3ca9358e38212457ab76c04b1de14d2e31c85c18b825bb29a4d34931924d2c14690a2b1c309448e758df82fa61d2c6ed8ab31ab120c242910ca94b322411b8c7ea40b042415f516584b643763ff8848a0ff2b0c569843b156541e683c907ea11f46d490290dca0f30a74149829920f141fe8b2907f051e423a8b2c29b22c91706214863f22be637ca5283b131ba63542e09874b1bf1d048af817131aa637c20484aeb1bf457cc6e98d50c7e17041d89874b1bb01a4b8a58db82ce07dac6cc7951889635e8bb925b04a247226adcd5d177a147c6ad58d582fa457ac69c1e90a2963461d4852f3153227c42a5155813a142c0cf5077a0ee0a448aa53efb1524fbca1858cfa142094484358cdaf2e488abead7d5221a122487e57d5891a122c91b4dd3a13e49948f99107248e0a346e95797a2da09448e051e18ede1d9c18597d4a2bf10ccbcb42e58f220b94aec5013a026457c12a824f23c151f62e5824898431e44a3e867a96eb30841a88b74b19755e46325899b132310abcbd7972dd9404682e901104a24012c64d349051e4d2ac47d82b24cd5f663b7876706025f62bfbc76f0ece5fda8b2c295053a4592c3fd87f1fbe23e480b587f84aa428447c91f4afef182cc02836b311e5fdac15d02b04aa45f2337c1131f99107e2e4841f0cdd2ed65da987eb05360acc1458c784165d86bb0817eafd731045c1835b1811529636697eaa90b5214a52589b840607f45bc5797b1365e5ac62c48907515e5e2e08603081210a4bcb866f0b925702983c3d9079a4c1ac61c5e50bc636b2a42d48530dd2e3e1928b8eb183326c5ca8351192562fe14b828b2109404e809900704a2417aa1dd07b21c2069c8bc48f7a14249a49199109242623dc93051b38a362e028d2c0612875457e8d7825322bd43a68d290e908f646cac5ec21d04320adac5dc8cd101562e62cc926ab16f163c99d58b58b2616348da58b38b1e16542cd92e6a827504c2cc859b246d62c614790f2b15f47c4147925cb15b497c2479104b15748dc917848721f9403ea2e9029201e3ffaa2ed8ab28ba455ac55c255049e4732c54d43108f6123c916500f84aa094480758a7919a629634886beb14740acc50cfff051e405ac4fd0252392093c8bb589d861605fac4dc40d2dd917062e0859d0bd5626661983511709625e9198dd522f55706ae09029203e0f2c80e55c1ab820f4c1ec9228b12b40948bb825524b55526aa484f48d8b1b2c3624e2f8ede1d9c3a28e2f0d8b1b1432e589398822e0c1a88c3098cb319427184eb18c16246812922f079a48e2902c28d240947b62fb91ecb11f0bdc3a254b3853652cac25c6a9309562360208ff2a527164c9e85041a0824b141ec9292b0ff61fc5e0588b8d9a1d0aa93d25d23e2497c92d909d247256bc8bb9105241e162410a85f900760e642dc9527045d569ead39234b1030d445295875b0ea48f6c40923d079248cac40c3cf07aa48a299ed33d3101622636585b0b10f40a41eb9232b10b45ec8fa828f24cd47a68f4828f22dd47ae8b8828f23d54cf699e91f7051645f2c41d1e7052a489299fc291267e47dac40d1e7244a0a3c8b656ed8ede1d9cb76548f8f26523ca53587f9a520d54650587d86d60d22c2cc78f30b20e4ac3dc2612a5561e6bd585df2db561de2ef867c9def061c28f8ef6b0eb496c91c83cb245d61ce3c983929a3b1b5c68e58718db20c72c37c7930cf54fbe9f79102a8f751ec33c5869aa464ebaa41c79129052ed6c348bb5069e2e6ac36c7930cee61aea4294a4b0d30d6c1a88c94afef462cbfb94149a8f351c1a9835f1769351e6a3835117e1619e09484aab0cb1be40c385250a05618e1778312b0c309c41b382b6a7c3545c9f09542977361841a9835f177161865fb83511a955f7e22884ef2fbd60ee57b8b4e8ef707a40f880a126a91de63bd87790c160a1cc1d809703ed617e0e8832ca8c71acc273852728c5617626a8a68b0b70dd415f5859ad4e1bc2c2bc21d30ab086415a424380c2090ac29c63d057d5abe0a681c495ef2bdc57c8359167520a6b578828b0a31b14189583f8f1e60fa674c0d501a633a257bc35306be2bdac27c36706912efe28e8bbeb09b080c2a94ff98f1a1b5c2708ff8b09704a423158498db25e12bd2c0612f49611e1009788aed71e3cbb558458e460e64c21c5f72729610608f84a4afdf1dbc3b397eeb07f1e0c6bb555d8a565572c1ec373057d60ee04d9826828305041f058398f1e4d3ac1bcbc11a520d646bb583591da02d2c19c6cd0e8d60c63c6878f1ae560be28f8d6eaf0b1e3cbc2505ba5b6416c1e692f8b05b5b34254582bb0560f541ed9034b0574a441eb903eb0534ae494683d92075609e3058286b04b17241df576183c25d82695cd7b17860d646954d71978e147c6b857d3a5f24cac1e9905a8d3f1a7cbe9580f843a086415c4d599ab2138cc074be189be2f82c11c2bb068e0a1ac10c7891b9d347636c8d1cb03f1b24ab7581da5ca4ce41e59304b037177c82f9819a6020f3497058178122023c0fb581580a6)) (q (ReplayFast.packedGroup 6 0x14ba04ac095005d51a629d853d08ee1a44a3488fcb2971c8c297594982e63952a34d46908890fa629f853b0bee0fa21f5c08907d5651e0d399432d5a14c2ca2c1a70a61650e29d853d022a111aca0c3eb327f217444e593d8bee0fbac9dc64f0a525ba29a0c52b06be52522e8c04b00ce0212039c0730ba1430e1bb874a84974d0412550bfa17e430c1e590d28ba317441e153dba7b608bac9cc6e509a5560619c9580b26f198c9ba80e781ce0b5ac9ac5710ad217b280fc3c9203d580e2cc96029b270ed46c95887876a2f42350c6a50d421dfa073c0e7050961a6a0685c527f601cc9ba56618d361a643bf55cf83f20d8405681b0ab171be4290872aaa4f07fc1ae934ea97f07fca5f546f83fe0d3c9a7542b81ba51ba9dcc35f1ded4ede32d82370d2948e63c98dd3840661a264fc1ff193d32ce0ff80d50f26193c3e34c9fab9e03f2641c7912b89204e2f0878b01a64ee440993b6980b1e2cae288ad115e23b446a86eb11f31d7433e48a78b2e229c34996ee88bf1944069953c836701b4812925b07b248ba0c7d25f24ca11f491b406db10e0f6c1ea901c801b082400684f1084a071c3b2806d031e064cb6495e5036610c421781433242577cbbc90230ae26434026958a801b06cc2188275041210bc2128143324207140df834d06ee0da40c9818f04fe5984006942b09e61e049f980772d960c0417883050bde4d24a93845f11f231f458e80d3193d23e61c6884d10961f1446a88f91906214459148f98bc619e48bd91f521424ee447c445f98022fe46058bff160a0374a7f8850801b3014b3081b30286648410481bf031e064c212800d1ba6012c1fd8569046500360d984250412050c0df818f085e0714c90966104ea0da413f93492f9a32cc0d98143038a648421782090bde109460296cb037e064c0c6845f2cc209d41b4818f04fe0c149f783b107fa161c0be800c99675f3465c8cbb195213046594c05841206cc0a181bf0326598413a81c506d264840c7827f03da0ddc212842f24720c042f7934909ae15042aa8c05201e0924404941aacc31024b30593388e64432b30c42f036664840a181c506ee64342129661077e64c6c6f95c0b25f0efcc12992d8b9a1dfac3fd7230bcd374e6e98057082148e69f981be80db06cca588209037e09d4278806c801b497c92d9259247247c484e925d249e49142dc85f908e61a44006576d879a48da6e9c4110b5e374a602cc05181630342608c00ab43138c2604dd3a6ba104213ac14304e91826ab182db0cda609213ac275058206cc2178209038a06fc9f981910326063c27895a10cda199cc12860906ee64841808305050a17bcae08409269264b4c3f8dd3311e5db491f587fa2f645c41e98ffe9ba7374cc3f8723181d64b68fc917f214a23e493555a1841206cc0df827527e6063c0c881eb22d264b4c909405050a15a430395a1082164b610481b3037e07ac8b482db031e06440099921050a15c41264275828609d2c95c6a7005e512c03382da84eb082413a817d038d09d60d98209037e07ac218818f032606440e2876705b645a40338425010a013413a9405050a181c2084275855209d2c94c21b05b9649ea0282dcb24b07fca42577587460e7c20854258ace4d7213ac2752b1501b61048431084a071c3b587630eca4dacbba93f727f601b42b980f12ae25092c91c1ff269d64861b9991f82860712c83c5df0ca2641caf1532983fe1e4ca73934ea6374c6c99c84f9265161de3c59876b23b10ec1da92f2ac4714fc1c2865b2c460b32260c64f0f16177c33e88d311b2223c260591bab9e03eac8cc0411cfe08b2c2cc1ff30b1645e44884c190fe1302b4ac5a52d2a191ac8ac4251aad5ffe2b985e6aecf10946a65717b1ba62b4c5555038aee5ffaa62c6d709c65d9a7c4d4c501fd327e64e8ca31932327c6538ca50a7a1b5c1da84e30c9e522437c8f892a0506ce2178209036610942059716b22715cc9fd57178bde0304062814330ea408caef971702fd644625784a70d8e1192bead7d5246249942479106b21f122c916590d8ace15c43235907aeae19f28a7c5210d66453a811c069010906ce21785ef09e613c406480bb04121504212840d081605f4ae09717078e0efc1e085670ae215cc00f806d278a503cad1900f050a641cc8490230366642e91883d9204d408e81183d9245906ce05d847108ea3c040d990fcb21331742ef8c5ab20f494c9199261310a11c46015905a4a648cc23c9108af075e0c1c95903a462494423c9106b2030de4c7fc6450e9563f60fc8361015a5e52c7dc6050c8d617e4248845105620ccc2f831eb1f31dbc3b1868cb1ef1b343a558798f1661e2c7ac37931e7050cc78c0c9038963be1ba874aaa471e3c10193af09d6548ac76d52b2a5a21fc40c58eb8e423c9209cc59b08f23b22099c139000a04cac74c5c50bd506ce06480c103655ba63c896e896ef0d4c5bb58e7834e06ac87d5499a9324282c72cb79188e0d64616583786a62fd26a3cd47306d638e3c887871af562d65e08d770a4a35aac3ecc69307f31d42928b82a36714a48d95831a1420a348fa53898b224e229adc03b26b5565e1019596afef166cc5a52938c2a4a4abecc78d307d5b06386987cad471e2cc1854f18cb653c2168c60b05a159c62ca9670a9871c2ca6144518dc6114227fc53b09fd) (q (ReplayFast.packedGroup 6 0x44ce1d083a533b60f2c97984792265676e9928479229500b6496802ca63f4c7c96d8477265d00b62bf856d0da20e841d2802d0aea08140ad84d50eca1dd40a181c50382064417783130bda0ac434651b1a60a0f34972514f9ee624b428099d70afe15b41cf83a5159e2b9c3688ae3229e1acc0ba932ea2430ed42138a949ee713942748ae2925b18e44964933aa76676a3a6d1210e9a46c2496c7970e921c34014857b0a0254ec49684e51ee60a14ceb84332892676c95b84cd2352448449959db87420e94aa4512185160a64901493393ba24cc4e589d904023ef282dc0c9082124b653a892d1ee70324bba492d94a615fc2b6857b073e15d41d289e1069e4a3c95899cf08d611e495b817322411406ceb857f0ada15ec1cf857507420e8c1d28501159e14ec2908ae70f2e18e4208953b0e92028c06080c9084e1c344ad89e1152a294c06a8381031629d40ff834f01f61f8ca7187bf029e1d4c43c84d508360ed455f4501b3ae0e7c1d184e50a4e146c56d87970c7210443a480c101921c344aa89dd149e29b40b0c7952b8e4ecca3740f7885e67341d183a5131a03dc293851b132e58dc4c440f7b39a10bc4c684e5073e0e841d28f73084e25f407b931f25f2416c23c83b5228e26140b084ce81ef67347b9842f131a10cc496820109ca1534457815f11520e8491d842712fa03544c68201073e0e8c1d283cb079a03dc051841112e21a1c1c193250a024c527b9c42f131a6734219892d040213942a688a9073e0e841d183a525b64b5c96592d31ee61404213897c8a03263429c83a107460e9420a8971132655243c686d90eda22ec2888501131167663b69548b3af064caba59d5873e0e84ce9d2e1209267461e992cab39f0e7c1d0928f25360f3481e59cdb38e2602ce5c3a10746192432784231511671ec8f99c50322291c0f5800d155e2994ce387950146063406489d5069e538ace4d54b29ea54aa0c6c3a10746034c06a818cb38f03044a647fb81de1feace2c205028607020c6ca890ff6281209fc18d027e0702352c6a508b918165828bff18122dc460781ff0c09568e10295a2af970814be559c3b38631cc2748c58b38713ac2728c5cb0fb0d4ca3151b3a36661f2b8ad5732e2a0b6ace0c4851ba914263bf8509337d66960c299a4b37f1a84231545186da5142cdec421302566ee0be98d6aeb71b64bad414189d617940a059b989de4fdaa63c52b03fa531acdbc4292d9566d63078339050d1cce15c830d05751816295951b06be1ccc42346038c0618143bf58378c8618d42c24d4986e60712695cbd71abe369cbd88dae976f34acc1b8bb706be3522c1bc351306d62ce34e8462afef62ccbfb918f0b124632cd9c301057566c618684aeb357181ccd559af857e024c15b59ad8c760ada0d1c325034609bacd5ce950502025c16d53e5a7ca04ca9efc18727bd66a606a84df291221f464144b9870a12e4a7859a783fa147c2a842ab8c0e0aacb0459a58e0a4f7abdbc2012f6d668e31c879728a54cfe1a6933f28052426484917d052e428acd0c5ad0465667e126885f00d645a27c4c1ff06b602b47c454a3a94603e2ccec6d709c65f9accdc351294d201e1498629100e4fc2bcac18506b206c2aa8c5252f294f7e0fe851f27be5544281539d81124e72cccc4892e6d0b9e23c8dd4847f20741098693022622dc3cf823f05cd54be2a2952eb32f15cc2b585ecb32b1a8c17756198d220454b0c4197832e115c2894335866a0bbab1cc5992c7107361b3971e81f303e40e680fe91f31e2c424884b11da235447c86f2b327120423f910cb3231ac430c872ab31f1e240c385251c9d663606a95ec9c271c343cc8e1306e2662e20687488a0b1544aa88504ab2b0d44a5381852b291c463ab832c85db1c44176547ba8f65162c08c27f012e6042b6dc6510f225b6c64155298f2254a464154f783f253dacc4c5e104b5661e327887ab01b087410c82bca677049cc069544a5ff164c2c68597267517a62b885690bd14b2697f92c8b30b15dc2b785e8b2530874c9447a3aa8a06f2120c7a30481660e20e9758af7f00ec0d280b2af3b196cbdf575b89d61e342f28237016a5d6c47481cb2f39639ec73906b0352424acc0c215010e1e7a8d2c213234965fe2a2854732ed4bfe97f847725e165f6348844ab2f7065c095597999064eccc3948978a4224323a8c7510e9e10ec25f8503111b225c446466b871219ac3bf59778b8a0efacb3c19b32cd02560238094b2eb08140bf55e79eae3d1c2458e64aad755ac39755098e5e5424c1c53ebabce010408993eab2e7067438a8346b2e3241ccb7c84f269d58fe2e2963eb2db05cc740596b8ade160436859698b564d7400c8584ac0f3decb038e0cb2cf065c017596587ee1442cb1c1f109a953be0ce94ee8e1f1c3c3898584afe71e5cbf9596189e2367acafc53f0a7614e46c784ed1b0165762e186e30b09656e2448fbab2b30fac0d38873114214c2ca9c05326b9590672099531c7237642b99640b2af14fc29d808d0bfe0fc2660c53d0a7234ec66083571b7965266f099491d4d5906b208e44b27f0fa4c9f994ab2ab1fccb2943eb8a7e14ec1f559539c82385471c94171c8965462478132b29714ec29c994ab29f14ec29e8691088965360b98e68ad5b14ec29e869108e66534b568444b29b14ec29c872308e6) (ReplayFast.packedGroup 6 0xe7c91749cf873e0e84c3a49a58ada15d42f64979815e1eec3f88e32928b0e7c1d09890925b166c11547af8ca2193c54d85c181ee2852121c5bf048515362ea868c89b3028c266c615319112e61c1838513e90b9613a89fd09b2298432d84cd14ea0b944bc81fd097210cccef8a7889b310a425c42e5897217041728a8509721364a058a3e89b309d44fe80dd0cb60b9454284cd14ea12e421999fd14f218543228791139e0984aa382ca899b10c425cc2e5150a09d44fe8385128a034c25c8a79099a028c7b98a6d0a76136453a854d12f207e40c3842501f61f8c53087bf341221e4ce6472bb2c6108a2a6c4d9001a29d226cc2e5150a3dcc53684cd014609d425c8a7913fa251406980290af60804ac380fb0a3e1efc4bc93c301924f8c14189cf04c21362266c4cd14ea12e453c82e5150a1094a7f8a6089b3502451f44cd928a080413a89fd097229e432897750c2a6794a4144b9899a29941728a850c7267fc13a89fd128a034c1c283a1074a3dccbba842f14da028c53a84270a76080428d8a61097267944bc854d030e38fc454834d10f21ebca9d841b029e0ed4c2e44cd85ca2a1431c89451ee65dd42178a6d014629d4213820114c2679425c8979030e147c71f834d31ed12e6051894505ca2a1413a89fd005215ec0648283139e5024ce48261147d0b9626684b914ea0b944bc851d33cd133625c8a750f0e13344a282010aa222a425c8a7504ea27f43c38539125a0e14cff9a01117513362668615097229d43c38539125a09d44fe8385073e13642198a790ca210a453099e52939136617280c112f1133625c8a7505ca25e4496827513fa0e14cff99d714da14742668a6534021e1c29c839f074a22fc45d88b111f6152c39584d70d5a1292266c4b914ea0b944bc99d714da1474cff87870a7224b413a89fd070a133445f88bb116221ac47d85510a961cac0e4846d0a05133623384b914ea0b944bc99d714da14744d28a790f0e24b436984cd0a9622ac4708731069a00b2266c4d709b2133453449a58ce212e453a82e512f2675c536851d134a1c6417289790ada15ec1cf83a301821044c908646934b09d44fe8651128a080461044b985ca00344bc42e5b40629d425c81f905c912e625c8a810f0624b4cff827513fa0e144d29a0314ea68143b081852afa1f84d048a6902aa2882d02c53f340912e6d018a75097229a4267c15b099d12e625c81cb340e2a043c199ff04ea27f41c2892d134a0e941d18a3f29de29b429d88bd111e531225cda07125a0e941d18a3f29de29b4292818715021e0c4d2827513fa0e14cff853b117e21ac28194bb10fe1d84d018a752afa1f84d0484b914d168260a784ceb40f680c53a9a05884a2982496c3a3074a1bec4965a03b3fe2a043c189a504ea27f41c283a3074a14e40fe852b33ca153c45488b1117e57bc49659ff84ea27f4328865b14f2109c530557d84ea27f406980dd128a17062148a6085cb10c44a242758b8209d41728a852afa28fc37d8979340667fc21880c314ea4f84a63825f0c2a66cecd982b8b3ff170413a82e5150a55f451f86fb340667fc53c8979139e1874a63843114e955f62e0827505ca2a14cff8a790f0a0e941d194ef14da25e42929a03340a273c30e957d120a22c4218951714e9681613a82e50b82680c5428979074a0e8ca778a6d04e20d9c21880c314ea0aec0fe86152b59680e13a82e50b822a144bc80e306b20d8451f89cf04e2160c16a54df81860ad22e0c27501c617042c182daa9431704a6f42e584ea67f4172864529410b9613a80f714c22a14cff8a790c9e675c5369a030c2a10c453a851d33ca0b92d01c275294202fcbba549da93a22fcd00c9a51501528613a843304ea52842b6857b0c8e67f2cffc43304e9528613a80290af6502c14285c1294167f606097748f8f1e2c3e359fb81aa193ca9e47c781aa193c2f087c6b3f30e841d285390a7a14fc54a8a8d09e25e7a267c3a1074a13c426747d78fae4e7acfbc6d3117567d61809348b3e71874af459f18f1a13ac2a552dd873e0e94995932108e24b72cf7c39f07420e9498092cd08e24bd2cf6d9ed15c61e4457459ed8f161e3456f59eb81920afacf4c39f074a053425359e3b3c614b42958aaeb3c72604293898cb1fb09c415d579f82b6133a4d2c6d91441140610099e30a9909d613a842f14ea0e8c1cf89450a02104405180f714c203544d2979f1501140610086150c7a18e44e78a850f0e140445588e131fa25e4ceb8a6d0a3a55f41a68979081a5abc01658fd8a5663f2280d5172b921402cf3d9d714d963f610087870aa222ac3ea83a3074a0d84ae798fd298e060453686f70a31269603e89a4b3cb13ac54059e3915e057caa559e18292129acefca8130f313acc3c427584ea01dc1cf83a12e325702a7fc20d07421e640e395e509ae29a42608a8084eb29e44a294ff0f2209d453a54ff928a53fc53c59cda91229a2a7fc0f714c2035413a8a75040203f40af88af29fe320a13ac0f714c2193c06a827501fa1f1446c9877150158de1ac95e884eb07e413a89789ee70e8c1d2963681ef19b407b492d947e1be4a778a6c8a0329b4ceb897881ef0e841d180ef084500b621799cd01ee3dcc280857f0ada24b401686d109ea67728d8c39f074246c2ceec39f074a4c7acedc39f074a44cc96b847b2255))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc46a88a9278627a456b850115d21ebc56399ed15c628842148a9b0cf654ac30a870105260a54a4b99fd132517062808ae9276622d442782750e021704b9889928e032b1c5718539276622a428099ed15d21ebca1f86fd11761b4c2168a2107420e942c146fda76622bc46a815f115221e45638ae3085a2ad44f48ad70a36140457487af124a0e5437c87010dfa54a407b82751536279c4af986f2a965254b0796dd053a16e42c4939493cf54a413a89e915ae1c1452c86f915de4ecc45a884f0a022ba42bf856d0af615d4a0589932e6252844f3552993d22b5c3828a590e021be49d988af11aa22a443c93c3158e2b8c2168ab50a36140457487af33da24945108a1505ca080ca17942129060d342c4952912be10a454d952d100e54aaa94ca21072a08044fe957aa87f0dfc1c2827514294ece5638ae3085a2ad44f48ad70a361404cf68fe79442152a2e0cac715c610b455a89e915ae146c28099ed1442152c2e088af11aa18542808ae90f5e2b1ccf6867a8b832b1c571842d156a27a456b851b0a022ba4510839f0746104405180c12bb2257c457820102be03ecaa585c093d327a4ceb899293d310b455a8ac715c63dcc57783a5074653bc52c86fb0702140457487af33da14e451083a103fa3f9c1ac88a92aba22ec30e86d30b0755244bc4501958e2b8c2808f7315de10b455a85270afe15b436883a5074628841d0851133b26772280c4271536160c13a8a150cb60e1456b850115de1be45638ae30f0e10b455a851b144215fc2b686d133ba14e41d083a50a965524cfb88a88b0714045778ac715c628849d989e90b0610cc4af53b3958e2b8c2168ab515ae146c510944711561f542808aef073e0e8c31e8411014603244c9835f273d14065638ae3085a2ad456b851b084e2a6c510839f074618e42088433014614044af52fd8da65522563c42f085a2ad42bf856d2e324bf43688aef158e2b5cceb89930a5a4166510839f07420e94c0e99dd33b605cc82c99d507b20f34cf752fd9ee62b5c563c425158e2a6a95cd04920a20f2c82f4ac7885a2ad41d083a5099e2b1c1da843b25e6148c0068992a2431794c23472b87420e8c1d2876d0ede1caa727ca210dde1bc436c92ec9c0b0424ad74abf8f3251ca216c42d073e0e943668a2b829212b2507c78d2d6d27f61009528937b0e8c1d288bb2bde1be4a2449678402517a216c39f074a052421684f3094d160e3c3952727665712216c58315de10b44e085e51c9e2b2c36b878d14421bcc1728e0511e9160e216858312ce26f4a9182e4935f22a42a54967b3ae259c56b851d144232fc17249678bca393c17282032ed63fe4375c6d91455160e216858312ce264c727898505ca17941018ff88b07160c1af82e48b0710b4510852b285e0b92216c149144215b41cf8575074a2b8c57386eb131a10b44bc84ab06c227f44d785ed0bca4a0c17d92b8885b1bac7278abf15ce263457187830ada15d44d785ed085a2b7c2c1895b0f0628cc0aa999d11e62244a6284291529160e98981f925fa54f2216c9af0bca0e840be842d12b601f48909052885b28842168a951466160cbce943f141d393e2778e4e8dd72b8c0a4839f074a675ccf484ad09de1ab455f86eb0bca26ba375cae70f062b3c29d86f92d062b7cb3b8a210dd623cc4488427152a5f745195683acee514451093130bbe5c4ab3bc6d9146517064af8a9b01a61702abec36928454bf606a80d325f950f61ac943caa9b10cc52b52f18f1a28843778a3b8db228ea976c5df146d464e36c89709a9303246a44a21a326288497884d7073e0e9497699e1154528861d284d7144111be23792d6aa8f193ca42512788d2449aa7fd881131952763c48c9ea8a30dfc1c28275141d512656794ef14a550863c9867ca627193c32892fd952a03dc50752f189b6138c55a52ed89d22b1a964c57f0ada15ec2ba898d14a62784102814328a1468e07b8a04a33b5534c91519389ae393a8b3c24f203144c652594ef157506be0fd8187035d42fe37c87890e5d393e1d083a52f3d38fe0568e4e99bb62bc8bb4a6183de1dfa4fec9fd14ea25e414480290af60e7c1d183a514c246748d191a902361a5c27c942108962224442882510e20ba4b1e8323050a459a530ca61074a4964238924e94c3496453083a5249e01142cd8cdd1c4130862cd97a094eb25e41449448934b09d4502497993fa29844bc89a5128a273cb96856d0aea29b631e85ea934b26942c98a74934b29d44d28089007e25e44a280230ada15d400d808501e602bc3de885b11965cdc9c886710bd629941888a6c94eb0e8497e83cb14ea4cc2542c86d26c526960118945134a25e4a24801b2dfd2a06c5388c694f306441a14a6d874a44144fe8479249d26964d28a7521a526962ea89ce92f325e44a28023003602144d28945073e0e8408490be92f327f44a280230ada15d400d83a112f229b4534497993fa29e41e583a312f229d4989497993fa00fc4a280230036022404280f312f129e64fe803f128a008c00d83a107464bb40448a79015e03cc0424a7993fa0e848c9859b074a4bc44a287bd10b659dc0b8913094eb2514011856d0aea006c536c085086617aa534d193079646aa532c39f07420e9496483cb264211dc9994a6187464912226c53d0a76113251fc59b2d0528861cf99e093fb) (ReplayFast.packedGroup 6 0x140ca5d854f15be109c54a86ab082a4b4423c814322711aae3c186fb0702288421a88bc8a9f1acc3c19682887b59dc5108899086b23b4bf041d98e02223444b418d829e04444cb86ab0a9e053c0888997031a140451d842d156e0e0429c878d0f5e2b6c0c5851b03b222a444a88bb29a2140c21e8a9f01ee10d221ec43d0bf6146c0ec88ad11da249c1ca839f0742196c3278657082a28645768275069e27c4978863d0d6a11dc9ca92ce8a9f053c088899733ae153a3d7c14f0222675c4cb454f829e04444cb854f0d570034573454f829e2b6c29d8111132e06342808a3b085a2adc1c0878d0a36076445488b5117610d4427959104e910d621a8a1883b31e347f3418d87460e9437b870527fa2b6a088c2e50a02053c08881d915ce07f4510878d070210b455b818d0a9e22d4427854d86a2564221ac65b0ca22a7c2138aec83b314040a781110a9a07643c584348a9b0e8c1d286f70e0a144456d41d9829e04440ec8425153d07660a7811103b210d62178aec83b3053c08881d90862258a0ecc53f0a02053c0888a3b0702193c45f887f01aa133ca448aca831b28ec51083a107460e94291852915b62b9caba8511084a10bc0f4876d0dee2a7c57684d50a7e193c3c58acb322e22fa088c1a10702140421683a107460e9437d87830222678c292852d086210bc55385db129a2accaba8511084a07a40f5876d15120634ce584d50a7e22fcbe88aa2822304440fd82e482230444cfc854d085a2a242ed85010f06076450282750d56193c32986570f5e10b42a68ab304ea24741ac85010f061bec0c28a21072a22d4483854f0e5e4f4cb1b8aaf0d5e22e421a88c5129a38fc31247af86b265ba355c7830df60e043b0823f909e5cba0ecc3590df606141c0839f0746196c3b088c10fb623840d88ee72c6d04462a685db06b214043c186fb030a0e04216839501ee10a42138a05129a2acc0fc80d30ca21aac0ec87612fd21f6c40d883b0d6206c4a1e93e3059a5734043803b022209a411f95e08d5728849be8425155d1536280878306b21bec359872f120e213cb9782e4829f3dcc1c08501085a053c2a6853b0e0a1aac21787af0bb62acc3c5891f8c9e1f862ef93708f5f053c3cc820d038e053c2a687af085e133c291971920b20b941a887e122660c3c0b999ce8fc31404216839f074a4b5c97085df20fd1ebe355814f0a0210b421797190f5e00344c08991130a177c1da99ee8f5f133c0a746fd873e0e8c322905a8d57053c35584250dab00344be46ab8a9a053c280842d14420e7c1d083a3074a1aac5448523085e2a64b8c85df30365c74970817322651aae212814e8cfb10ec54645db8a0210b448f454d8a021534569842d154e053c21297191522177ccf783b5099e2aea2a6c42f029f1404510814f0f2e1534567878d0bb625e44ee863b086625541008553115a23b42808acf0f1a10b451083a1074a55243ba868d0d5628ba2edc78d084e2a442ed843312a9176e51095c5115222d49e1884f28de09d4c3d8a0a8b0762fc83b454d829e0b942a6863903160c8c1cf83a3082210cc2168aaf0c72160c1bb914e8b07256c280878f085a2abc3cb8a210052006c4c694ff0196148c71f897906ea160c3a4454d885a15342ed842d1302147c17283512aa5176e31c8a2133fa671c4a6837905ca05844ea454d8c720c8c21680290af60e7c1d1851b0a9a104406482850bb60ddc49945db944225e453a920123520a3c996454d8a3614043c684270c721c1429d8797070228843d7919312fa25c42a6827512da196c37e454d8f1a511c45688a911da22ec05a86490a99053e280842d144267b40a78ab315be2b4c28d8a370a9622b447682e50db22884a1786ef069e0d4435689e5320226420a7d9ed0e320e042808a21072a053c4908acf0b8214e433e8a9101ee10a450589550ca2080464189fd2db622a4a4185d70bb622ec37f8703272919f629c85c10702193c36a88bb0dfe1c0c33e47af85ca2884a21467d8c9e248438c82e51442613445a884f115e23541018395269e520c33e834f0bae176c9ca46d594421eba0a7d9ed0702140429d8705029e59dc98988bb119e1b52380c43b2f691b569899876829f67b42168a21029e1b5421487010c9e19445448a010a3632fc13a4701b3da140421687010fc2247e36c8a288fc31c1429d8381144222ec3d7c8a9309a0b92380d9ed0e0a14ec1c08a210a36152c45488bb0da614042168a2107420e94b8c95490bbe4b7237ec8bb135d1b56382853b07021404216894d0a3624ec36c86d5117622a4cf846d58c9e19444a480f7126d053e0c587050a760e04280842d1442080464188a9029e1b5c7de86d4829f288464188a90a761404216814f14521b6436ac8bb0c9e19448d18a88829f288464188a9112a080429d87190a361414281843d029e247c36a86d91176193c3288a8d01ee281a36aca21190622bc46a88a904020e543d788bb0cf65b7436a85f70bb64e54cbc89fd04ea27d20a7ca21190622d4454820107420e9437e87af11761b4c26a814f0fc2034c06a87008f5f193c3288701944a03dc4fa46fd9442320c45688ed2fad170636c8a2e8b0710b41d083a533b11406a1f8ac715c614e42168a2107420e942808ae933da1ebc9d988a90dfa22ec36985c1142a1c044af89fd0b051c062e08a152766)) (q (ReplayFast.packedGroup 6 0x14043c6870d14420b94c2688ad11da393c356836b0e8d00b60148395085a0e841d2802d2a921d9413a870d06d61d22016ca21128a25e453a8e04805309d47b98395022214045108a5312ea293c50788ad11da5534088839514a614043c68a212fae2872011c01b072a09d40888501085a28841d194c30852502ccfe8433148e294c5278a5714861854cf6851b2bb2177c32786748037006c011827502221bf40c689ca80470a240d08275085a008c1bb802c80470e5413a80290af610dc07b814f0829006e1ca842d073e13d400d8a21004602144a2439f87420e940ad84d50eda1d9413a8029073e006c1d183e70c7210443a4837501950f9e1d083a502b613543ba8765072a0e8c21b80f70e56108c0f583e7082b0e5408885011442294c52b893f107627e21f3c395086e03dc13a80290af60dacb6087490c8a0a0a1cac4cf072a0f9c13a8f730a0210b41d28425085e2a2436a8a9115325c6429185df26490f9e1ca82751ee610b42128a890cfa2a421cac2751ee614042168a21072a10c4217907f2e3200341f384c115450f9e28085df02220e7c1d099ef076a176c4a8898505ca148c659807730350e5613a81110a0210b4014801b072a0ed455185db1496572c218842f13b2254470997191586261406585df0a4602b486b4395874a0e8497982751ee61404216842f001a5c6497a85df15662b4c291899084eb044428083a107460e941ca83e704ea105452e8ae729de2b6c21a8acb087610bc57697190bbe0ed497a4435882a09d42678ae6882b0e5408884350a5a12e420a86b5086a0e54296800d1311105628083e70a7e1e0c37c857f0ada10b436883950d661ad42908fd10b82562c47d85750a06105445d86d90d551ad62e083950a021acc3c1827507ce14fc2bf856d085a1b4408883a107460e9452994512cee53bc56785212b164c1447d89bd082a1ad22e0c275072a04441d183a5086a1484a248435072a148438e852d0a021acc3c183e70a7e15fc2b6842d0da20444510842f2e3212e42e08ad30c9e177c7eb971289730e8c1d294ef33ae25d221ac4b908691aae28083a3074a10bcb8c92ed263510d62bf856d085a1b441ca85010d6610d47e8850307ce15d420a87830a7e133c35586f90e5e23ec45d86d70dd51aae1f38111076a176e1d183a5226115d61d09304886b0e5428086b30f0609d40888a2107460e94529967729de2b3c37c872f086a240225cc4b904ea04442bf856d0af615d4172835f06ba26344f080c9259112e61ca85010d6615fc2b6842d0da20e7c1d0842f2e32607213aca210a020e543ed85270d5622b4476811104ea176c50e4275944214041ca87db0a4e1aac45688ed0bb60e941d194ef144214041ca87db0a4e1aac45588e10e021e3451786f92b161cbc30a834d097209d41af835d12e2271c06498fc897315fc2b6842d0da21c04280878d0fb60e5451085270d5622ac470958b0df21cbc3f088b10a920f9c29f83a1074a12e44fa865b25fa22fa3edc7010a0228841ca83a50746044452e94ef15b6146c35588ad11da4bc2380c501072a1acc51d87010866258c89089c08e0328842808395074a0e8c0888a5d29de2b6c28d86ab115a23b451d878d2fce2bb21f3c3950a020f9c38086b3153e2234573470187ce044428083a3074a1c043ed8a5328a259dc573842729de1e0c56f8acf2626177c29d86f926e11f6e38083e7072a15fc2b6842d0da21404510839f111a149c35588ad11da109c3ed971914ca4b7a446c0f70a02288450c8429084e258c576883b8bbe5b6a3f0ca2112f229d414c91ac8fb714042168a2107420e94aa486d32fc11c061f383950a02288454f8a950a4e1aac45688ed0e0228923d7c43b097f12fc0e894668e0328842edc6d92fc10f9e1ca857f0ada10b436881110a020e8c1d2842f084a2a64b8c8a9f1486177c35994ef26362a421cac1110a0210b41d183a50bb6291c55b94ef0f062a9c29d86f907ce0e5454480f7084e281455986510fc10e56280842d156e1e0c1d283a30222291ca778aa70df20e5421683e7074a0e8c0888a4729de2a9c29d85db0a0210bc48f8ab2872b10b40888a47072a26041b499c6872b10b41d283a30222291ca778aa70a76140455b878314422abc28e86ab11521be42ed83e7117622ac3ea88950afe15b4368839511cd0f9e1bf838513490e5621683a50746044452394ef154e0f9c28e891d0a020e541cf83a10cae105432d92cb260a281435886af04ea22dc9dc86ef90a64e0a35ac39f07460e94969930d08ee4c62355c78d0a95140e1d19318887b1b64377418d83220dc4ce2414f85065022088c111001a10f2088c43d022215fc2b6842d029e1b444c0818d0a021acc1cf83a52862063417283530a0210b408889810d6615fc2b6814f0da20c8c51084cf130a1aac1bd828912f205cc35a850312d91ad61cf83a1074a03dc4be83b525ee4b4482a847123611aae510839f07424af4950929502e6153e1e690428a0704442678985031a140421689810d661e0c2179907132110f621e81110a0206344c6842d0a9e260221ec18d085a675c2818aaf159e148421e4503b3ae06342168a210d562a9c28e850305c91aae280818d0a9f0b9437d820330f9140e1a9942e887b063428086b30df615fc2b6842d029e1b441cf83a12cee2b3c29d818b087a) (q (ReplayFast.packedGroup 6 0x14540e384f1281d076604386f50d4e086cab9821d27ce0b5406681e301fe07c40f5876f0ece16040158021038e145c26b8463071e07644a3895d1272661c4a741d9810e1a9c3b3821d04360b540f180212ae61dbc0f59747038e135c28b80cd01fe087c1a5864903b214f425e81f90af6288c5438a41151e0e0c3708155030a148c3828751286515ee2c0802b08c621ec5168a270a46647225ec97b10f625ba0ecc0870d4e086cab9821d27ce0b5406681e301fe15bc00c87670ede07ac9ae802103e2071c2c0802b0a2e118c1c784d7043e0d2c3248a8b1542260c55c8523097a0764208864513ae02b484f44bd810e086c10e93e715820b5406686f50432009c00c80a30196103415b834d2bda299a0ecc57b097a25bc4b9898712fe07644ca44bd897a293450d8a4514aa296c1c186e10f0a51fa25ec2190ade15f410e86b10c2a191c15a834d097a28d45688aeb03b22ac225ec1f92a8e2a0c0c2838103f214fc37d87852c6e241447d887f03ba22ec25e960e8d63086410e9349301e276c4f689c513a6076637081d88af7086410e8ac91492260c1ac81f90af64d24c0789d68af72b0430a954714cd0e3e3ba97f881ff1d9ca38408781fe15ec4b5838f010e270c4fd8433085e109c49a8a0d13fe02b43ca80d529c503fe2bd896b01fe021c4e189fb0432087450897311096235435889ff0c9e1334c3746b1810e270c4fd857b12d6284435880ff0e0210a449a4701ae62212c46a8793043208747c483db2692185433c46b18af625ac1c78087138627ec3588a0d086224d405687011422663421289fe8e031ac42178a0c8d63203c1c7975f13f515ee2bd83770d6115ee38080ff0af6282441dc1432f9515ee50b80ff010e270c10c856f0afa15dc10e857b0a3a28342178a110c8e284c2f3861d0bbe423a2bdca1713f60e3c2bd4701810e27ec4b5838f142e1ac41bd83a3141214942bdc80f0af61854a85457b810e270c07f8219043a4d2207fc80f0d62021c07f857b0e020e8c1bd457b810e006401380ff01960e3c4fd8431141a15ec3ea88472b2115ee0438019004e03fc0658431141a25ac20680a3071e270c4fd939f14121c2c1d189f7291a14a450186cd0af61d0a07fc6b106ee021c4e189fb018224d435881bb081a028c4078a170f12549c42687c510762834aa589ff084e021c4e189fb0f1224d4a93884b11aa21343e2838f043e086410d8a110c3a559c885917d239e485407f8679049e593241dc80f071e021c4e189fb085e109450889ff0c3a551a407c9fb040607ec506800d12d51c0650b8a09010e270c380861d142228244fd838f085e283428e95528e0327ec3c480a3071e55444b5950b0a3a003450646b1871e021c4e186778432087430b840d2679185e10c821d2b390e3e04389c313f60d3c1ae89f70d56285a043c219043a021c1c7802c8bfb086410e82b7056a18540519550871f0e3c1ba8a16871f0d9c4fb808713f618f4213980f13fe028c061893501aa54ca136c615301d06b6064863d3019021e1c78087035a64044b541ad810e06bc4fb838f13f628443c9821f043207ec0c2835106ea0c4c096934f109a1f640d641af843e08741b7918a810f285c4fd870112d60d7c0fd838f043e0864a8d884d0fb2021c189812d04da27dc1d18a090a4a06ba136c9fb06be07ec0c281ad835a028cc2b4087942e27ec380896b03f6546c42588d5108a20cc42687d9109223b41af8a110f260a2448b820f04360d9c4fb81852b9a550c4cd998513e6284c2f082e105c61b6437686b30d6217f4043864d047a3b4caf740878fca1f9c9f4880f04da000c0438135035917f62fe86170ced1f6e06498568e030e3c10f821906e6050c189438f93f61c4450b838f06be0d4c4b587db13ed0e3e5088711142e1ab44fd87930432087441d896b0fb60dcc4fb87010df61cb4483884f071e07fc49a80bf056920ee3888a170d5a27ec41d8a09047e1f8241dc9fb14221c4450b86ad0f260e8c4fb86fb10761cbc11fc23f120d20ee1d189f70df627ec0fd879306fe14ac506842513fe284c29f864f13e61b6445d88452a351f8629290be8fb7087c10e836d14f11c461ba87108e63028cc07472b8c8a0af238ec0bf30ad1c4610c821d0c8a0ada380c219043a185406482bc8dfb086c8e046eb84320874a6f46d58e220c7a35ac78533e50e8e0ce83a28af710c45068797142215ec4cd46ab843e08741b5918a8af7284c2bd842913fd19f63c78c9e8ceb139491c457b8bc215ea2edc795193d008e01195c68b831e3405a457f8986558a2bdc20305cb193c172457584a609548ae456d8d061a24b3045038b3616348bd4501a20a664c88344cf84a25932260c8d7008239fa25cc04d010911b63c496d7071910ee2df91a4886b120c23692d6885b11fc23e846925b11056291852d0a5237121f3d8e728890e960fe81fb03f22d221d1c21f043a1c541a543a183f607e44a0439f8a561cc21cacc5916fa30ecbd88c5e85cb1e4cb6f427584ea40d41e9929084eb0f341e5903e831b539cc39414f90960e2a088c7951ba503de1539580805b18f415b4029815a09848464023a6ae214200dc01b00460e540148501086667b456f85df072a4c4c2808a2105ca50844699835146500a613a802d0c725c644e78395085a0e841d29549005a00a43b282750c72) (ReplayFast.packedGroup 6 0x24c44f189cd01a619440ff879323ce470477f83290656271218bc2c5005a021c10e9530858b00b410f821d000e462c0438317127a0b144e4831d14aa28f430b87930146539218ec21f043a001c8c58344862f19dc10f821d000e462c10c80c1062e1cac4e443178cee030430b802d863a148c18b821f043a001c8c589c90cee00b4aed819313b61c1421889df0f2214e406081c5268a021c32883850b0200ac013857d08522744a8183fb01ba13f430a867b0be22364369887f2912275c26a84d3092a118a27ec677000e07142b780190e9655542084317862e021c130802d0cee087406084fd052e423227ec219043a458a18bc0870a4619440168677043e0874003918b070a086410d80c10862576c83c858314a2064c21485390f222934520867b11b2233c43f93c32a5a54ac145829120fa420450d84fd062e17c2291c31d043e0874003918b0a4610cc016431d8dd600b62fe890d063a1d341a7802d1331202e00387970cee06b431c93bd13b51d3600385fd0f2e1d34535863927791d362fe802d139a10bc53880070432087431c874b0e9a1b3445e431d921a021c405890d069e245c043891f275e2124426884510561f149e1831d2e66028cc2b89c4863b034c11b82c70d2a0c943ae831c924307fc3df815f2786212c34a87530725247e2fe890d069e247633b81ad085e277a48bc90d000e17f410c821d12820d3ccd68930921b087c10e8007231617f41a2c219068a272431c933c91a74234145907a868b19dc0d0821f043a001c8c582190c760d1415e47db828a63c22fed9850bfa1f6c46989a08fb71f6c2fe998511a626e23edc5fd330a087c10e80072316234c4d987db133d234e10c821b02fa403a3edc677069e24342f087db133117f648b8007330a087c10e918b010e234c51e85fd0ea22682469c677000e5b2448e821f043a001c8c5808711a6294449e899f01a64ec2469c793010e086410e834f0bfa08dc4d5892f1332080cc2b82b70146234a48ec0870432086c5188939133a034ca2e85da922f001c10f821d2316021c52a89b30bfa08dc51a490d843e0874909832523e91c063cc93bc8dfb28f40c289768cef19dc0038645317a19de10d86770dfa47044e28087046e266237ec21f043a001c8c58701139919de37e821f043a001c8c5808704c225cc33b835b14791bf637e821f043a001c8c582c5121a273237ec21f043a001c8c586fd122e28f237ec21d0dfa0d548f346fd8dfa0d3c4bb49178512087c10e80072316243638091e6920f25dc2958a708dfb08748f3457b8dfa14ac2bd46fd930e14744c5457b8a4a2b32003c57b081a001c10c821d267915ee2bd8617000d15ee37e80070512087c10e835d06c215ec53c89768dfb001c10f821d15061bf41a7835b14b629e44ca46fd810e26fc37e82371471241637b86f90df66022473c845278621341c280d303fe1a5418d81dc917f1e24c91972f125516f619685bd065d0c6610f9206858b086410e81b6800f021c00382c51342273451e8319101717f43a8c237143d17f610f821b043a46ec19291be8633615c4d080c306310b162fe86eb010e0b14003821b13da1d4440545fd858a001c2fe89ed0ea222fa2fed85706320324b9543198432008410d8019238245b4127808520350b160038087070a087c10d821d137e26644cf85fd0f121bac49791c11dfe479c90380d303fe0d2c1628329109a21140ee95ef063226723a8c751139917ae2f598cc917f021c10d880ba3821fde11b89c48bfb26fc1a9899e868b03244b940078432087400389ed036f615c20682b6800f087c10e834303220c8c043821904360d142fe87f7046e06dc45f9157237646fc9f885ff011a341c405936f21de20843f4830b000e474245fc087046e086c45f84010436477439491da917f101c8e241b7843e08741a18191117e61544b44007800e06da45fc087043e08741a18191068a17f43fb823707460d7c53585250436472a133c6971e0e099a3fbca1f06be25ba2fec9a106be25921a2c087068a1fdc11b85fd13310d1610f821d068606441a286f70746086450f89c5145a25bc0fd8525117d17f610f821d068606441d189a1135225943c481fb0bf922fecc788bf2a191fde19183a3043e08741a283430322086c8de81df03021d8c04387f712ee261c3c4838d10922134422882b10d64f0cae1942b1306239c48594ba91cf1474290898b2f5e25fa3fbc21b0fee475c47391d4920307eca8648e7843608648ac852d1baa10248e947f78436086419183a3043e08741a286f7068606448de91592d3a27344ed89690a4a07eccc7846d2a1600f42cc93db0fed234e30a951c917f185405182bc913325cc056893c8b7b09a42de426d849e406a016c219043a00b207fc0a304d9021e043821b043a5d5407f44b5896a253a0ecc0c9301d03fe04381d901fe226421b48bd8a36298a195c32b062a0c5ca194899843608749f3489786ee6712446c7892a4d203e06a8c9e8ea30d4c4e4418d83fe1e4c0c647018e0225a41a889c88e030d3c1ad89728d6324c44e889e3139a25a44f6879303fe539cb97457b939a2a0c1ab8a3c8a47278c53b834f14a912f6291890c871f01f433e434b86a6648a0ecc0ef0cda64a207fc00d010e1a9c10e821b05aa078c0f5876f0ece55cc2c0802b004e15f407f81d907f6)))) (q (q (ReplayFast.packedGroup 6 0x21c05687d72a310db60db808d138224ac4ab893d0746254c28f8007069a554c4a041dd86ce001a0dbc08d1382001c1a68087070a06dc495894712ae07f40c2853f01ba2504bbb95912aa62134295851f0a5221fc0ee896112a6252ca9694f1096e1c2c1f294c1129d06de1b681b7051202344ae84b50aa218f41b84551841e25dc48d86df150512d638881b686e3021c003834d0f2a1cc4a72436d836e2704003836d06ea2b921b6c9c1152602344c58a71030a021c32d853f000e0d3445f8a310f12211447395ee836f06dc04689c1000e0d34043892b128e255c49881fd030a0984c76952b07ca206440a88b110fe593c41a94f12a0a1d3c37b87050aa2154c4a98529096e14444a5844f129d06de04689c1010e06dc54989df131609840fc80ad2a5653d4a8c41b7810e034c0468007069a06dc4bd8a5f13a21e544d741b7800e0d3404381b7138e27320dbc007069a021c13099c92a5602b49e1949f12ed02364ae89c1000e0d34043808d128e255c4a0853f0cb61e54bbb95912aa62134422887f2a5a53c41f281b712c2149c28e894b12a6064c1d18513127a113c25a95ee836f001c043837106f2530c49e89312b2e254a046c007010e023412181b715ca2a4c1b8837914a2277c13098ed2a560f9440a94c3106a566c56641b7810e001c1a68219043a1e54a7280a306da2a741bc81b713a10db60438007069a271a121c007069a021c52f8a8306e20de451e89cd04c263b4a9583e5102a530c41a959914d502361b68a31143e1e1c0d08007069a021cac8955329ca213442285270a3a028c3e2887f278621443b080330146021c10c821b043a54b4a78952b28560234b1e88770f621ef412180b328ba1a1c9a4436d800e0d34043836d14e22a4c3c49923108a4f0c9db89aa86db021c003834d0f0e0db4bbb95912aa6539442685270a3a028c3e2887f10a2270c3b0ca8f13962a1a1b6c201000e0d340438a5f0ec228f41b683a3139a29acae495ad115222bc9e1815f2a560a54aa5476194fa021c32d89050f0e14e41c280070db21d841b9881b30f627324e5c19329612576043895d13822b7454b8007069a29dc4e3d7772b2221343e2887f10a2270e1e894f0938300342178a9713822bac4c789c315a20e8c52a86fb030a29dc4ae80870cb614fc003834d070a1e2445f88451176239c51a49c392ba263c0fc808701a6001c1a686f90a4a29dc3c4869f2a1a26bc0518615301e278a4e0c42f12ba00344c781f9152e001c043871113c602b4a8c87bf278654ac130836b14a926f649b817e8b3b1674323407180e25c2a4d7c0ad29c5269610380c112be06fa4cec09f0c220a0a4cdc2352836171cc75499786ee064cce2499386b6554a4c8c20128c52636060975093135e8ca0a4987830e519cbcd972e930b01a425c4505830e07f4282498384025182000c001001204d2225c115089526062bb85c70b8a25fe03a802e92fb34545e397c31af9078627681c703c2560a2e4c5c93259006e00d983692f3006cabb497580364cea4b8c01b32d1025600d80948e1f006c387496d803665724b5c01b32cd1e8e00d87a292c7006cc95495f80365512362c01b0d89256e00d8e2e8ef7006c3bd4665803619924aac01b2799254600d95d0929b006cae94949803655924a2c01b2ba904ee00d813a927f006c9ff414b8036052a32ec01b0cb924ee00d93aa8e0f006c383493780364d520aec01b02b900be00d802e8b0b006c2c249358bbe578a36ac849108a20ac41986d492671c8c2ae47b9a6ee1c8c3dc87bd119a232c35f892d8ac64d32493c92508ce086410d900f0ade249c1d8916e924f0b1410c917f124a001c247830321c124964938219000e24b41818924925b086c003830321dd249e10c821b201e66ec1628087043e249c11b892d00820944909939324d124b610f821922f645ac6fd917e924f021c10f8219043608748ab91cd237e46ec8e880410d26044cb1a86e9123a2374130974a924b438412891089247001c0d7837912e5247e020891d8d26580a48bc5e111f1245648a84eb09be2b1248acae109c62af245ec007069a021c1308a1b122a0da41d1896f145a22f450f4915800e286c1b58a38921b044c349934a91b3245448d869f124522f60fd85250d3e0a54a85480b8bca5da23f1ceb9083207da18bc31714891f860f68a60868b07f41a2432b8ad60caa3a6c1ff07250d2e3c4834a8e570d7c3f046b586ae1ad221ac47f08691c7632894208dd71b64890469f86be663a33dc78b333919de38587428c2f0354a5f45fd89be5e722f8c045125917aeb638e8c866b049419a4583807a58e22bec5973331148e0ff987289fb1e54c7140f7812603da24ac01b0582021ca2543458f0e5572195c5730d3d0ca63c797d6863b1a74a2a43198f1e02d2162c305000d06de31c9348835b164c310402da2c646ec1278085202d001e043821d005a0b14a9881b7058a00b433b8087070a06b4405891d0a76062c18c893101a6080400380a3063a274432d954b0fc61efc9e188330d2a4eb418a89c4863b109c0db4007800e06dc3cb8639277a009c2be831d084e0fea18ec1b7000e18e427e4319886606da18bc087154a298c555959713a506de0db86770e3a0c5c01682190ade086c2bb85eb133106de10c821d036e00b418c8317058a021c1c2821b043a) (ReplayFast.packedGroup 6 0x286c11b82c523a1083e089836d010e0864013820f0436006434982e9104620949f48239019606840978133044612348bc4239a0f6421c11282390fcd0966003891912520e8c1b488d8811b06bc0a78029011a104c003834d043e08744f689c9070a0da44b486df139a1a7c29281870f1222fc054919d109a211c43588e1297a519c395890b08f64f5c8f241af84b206bc0d0800700520c8c1bd4259835e0db4043821b043a096413482610ea246ea134c4d912d109661b6814f035e09a404380d303fe096405180f502be1f14425865b0e6109a60438219043a09a411b824f063509a60038087043e086410d821d237646fc8ab8261058a0c0c13489c484b3001c0d7802906460dec043821f0432086c10e8259237646fc8ab82610286271487782e1058a13048e8431ba2c609844e2425986da021c11b814f03fe06bc0148007069a0e2c4228833000e0c8c1bd808702862714acd97cb145906be1b68087029e034c0148007069a0a241b986df035e26544bb88bf1092213442287ff0f8a4f0c12c80f50146603c30a863d131e1944c3682cd0baa09444934259810e001c10f8219043651742ea896f046e0b141818259237e09a68e890ef05c213020d7c14f000e0dcc36f808701a602341a68185035e154413480a329a610944834269835e603c30a80070aa224140a7808d069a18f453b9465084a29c20d7c14f000e0dcc36f836d069a15bc2bb8269301e18540d786fb2a1a14b45368924835f09a4c07814f005202340d7863d15d509a60a7800706e61b7c014808d04d206bc2138aea84d3028c1b68087029e034c003834d117e21343e2807d01e9053e0148007069a25840a7894106ce0dcc3c488bf127a24ac426884703f61f64470839f0c2a603c05184b72f29053e0a7802912c2001c1a680870432009c10e80191262098449e83a306d2254c49580cb12821be429284cd1201053e10d821d04d100a6388802906da001c043821b043a1aac1bb896912e609848dd823712dd00a6003834d03420dd435583a10052061437e893d0e0a057c0a74029800e021c10d821d06ea1aac0148931127a0984134c31b237500a600383750d5615ec3e2802703420064065836d010e086410d821d01a61c14014874f04d21fdc8ab4269800e0dd438c8731108a4f0c04380d304361d84163869504d21944a5a89e30c72473a3b0c7f7010d1d3e83d94d5210d1c1604380d3004e068400c80cb06da086410d89c9113254fc488824f210d15ee003834d010e213438280d30e6215ec1c58a3c8e63001c1a6838b13991c164268839000e0d340438931128224f4a4395048cb709840698819109a196a36fc1ff03f225da358c79b28e5196e165875328dd15ee0438261000e0d3440c883905961d64a8241af800e0d34a538007069a109457281af2eed15460038375150513660038373139912de046852b096d0e7e37d808d000e0d341cf84b7884a255a1b8c0ad2b110db61b88999010e001c10f8219043a0db44b283690286267c13090f322c6479408999190b320c148fc436d86da0dc44cc892f010e001c013821d00321aac1bb899f019600a44b24371800e0dcc4b2837506db26fc4d0972f109a22c40469517084a26aa18dc087125e08dc49c4243819252c20eed147228a44aa0d7c1af010d06de10080fa82a7034c4c140ff8a4a261a046c0ff011a15240a941af909a212c3e288d510a20f6c38e40ff810e02343288007069a06bc06981b701fe29c457299252bda185430e80a3301e277a07fc1b7010e06bc069808d01fe1944003834d001a25dc4ca99252bda185430e80a3301e25a20dbc087035e034c04680ff0ca2001c1a68219043a06dc4bd8a5f06f26494af684d913a106de0d7808d01fe001c1a681b7265225da0dbc719011a001c1a69329048506be07f892b001a255a07fc087011a19440d780ff128e24f40db81dd12c21e140c2808701ba14fc003834d074225049a7884d108a593c9e195ef059a0c6c49c41dd8e2224c20dbc08704c254ac9e188453336250207fc08d035e03fc0db8087139a53dc51e41b7810e034c003834d0f2626bc99489d081ff001c1ba81f9010e034c046865101fe2a0c3c2953d134103fe003808d069a021c0698651324a03fcaf641af811a001c1a681b703ba0db40d78a8326522a721b6c08d036e0774003834d06da274499489cc86db02340db81dd010e034c003834d015a57b43558a8283bb0684003834d010e0864013821d003225841b780cb1262250426694e0836f0e8c046800703ba0d9c0db41dd8e32021c046865101a650a40ee81a10ce21ac20dbc785000e0d34043895312621be4292861d11a24dfa046c0071382257404681b706da0dc425b836714a112de25b8551000e0d9c51e4551800e0d3404387952aa65644a72852b0a3e14a442680a310fe15445208a5b149a2914a9687970c761c2c33b83e50822125c2884551874606bc56c44b7800e0d344b98923074626544bb857b2aa50dc6043836d01a606dc04689c1000e0d3425b820106e225ec4bb97772b2221343e2887f138603f21b8c201000e0d340438371070a02b4a8c815f115e212ca8b9591150628f4386980886e3001c1a6851f06e2554c4e644b7810e034c003834d13be262c53889af0f1e2b8225ac7d52b9d0e164e483a313b50dc61008007069a)) (q (ReplayFast.packedGroup 6 0x15142a1800f095e12b4116824f332e05f42328df9021e12ea007c0d91e561c8c00793670ac61a4ca5a840b1c865bd4716400f8e46237447188e511be4fa43f988c5270e10640078563096f188433885ee801f0c3c1d582110982003cb698405096e17dc45b86210b6659fa25bc5450a8612da260c30f08ce58aa25bcf392d9a3e6a20cc8e327d20c3c2338417822658aa203c1a9026508b61878467095a5bd4b43822d1f023df479a87ef0e461a4c3d4439f853208a43f787ed119a23141b6c6bf0ac64db2162d6f51d250366030841901b23c940d1830f08ce3a4478282512d0d03662058f2503460c3c23385450a863a44714825101b2069c7688113022a0b1477d431596062bf428e8afe80c30c2418082f300c109862ef85e3170d018603082611cc23c94187846702fa0c540d481330f921f349f4885d1102215c471836d073e0e847c0858b2cb90e862c6804307510e7e6f883d91e690db61878467092210241fe840b1e820db479d8e2d1d8a3ce21b6c30f08ce0db47108fab27123ea21b6cfb91f6e0d263499366862b0c3c2338f611e6637d40898035097604d47a487c909220ff4205885d11023d447a78ec51c6101863b887690e8e079c0f782611daa070420c82131e4a070c730830f03e612bc25493512dea0a241a3817f2e0a10241fe840b00c23d847998f4b1e9e3d7c2c5869330890186109830f08ce15042a285431a8e06a4ad881331e7a3e2c7cf8e470f92044c1cc8061007602243cf426185e61dc40f78301068e079c18381c1061e0ba418485a30baa15042a18349074e4d44cbf85ef0bda0a2431e86710b6609841f296f7062a0db4391839f1a82399c73183251cb50db63b881ef068e15042a18f5f1e863ddc77a43158ee207bc1a385410a863d147b094fd1f462f32130c1e703de0704187846706da09847b08fd929fa06a42ae81330fa2232a130c77103de0d1c2a085450a86151c1cf8f5f1bae3d0c7ca8ed91f521c9c6a381a912fa080c5d78b8917a22fac5f18bf70f1e1b6418a8261082e13fa1cfc30f08ce164439189331192231c9f488cd02661afc0d486931e650db67438e671cc639bc7428e730e4e085c34983990b22610a1a4c5a3061e15142a18547095a17bcc9a85ed332e19c42d98465002e043c01293cb07f60a2431e841127920d247438e671cd6398c72d8e850e4e0e5c2cb869328210d261878467069212ec7a48f351efa009c77143499f023f648f08faa861f50e418742c385863082187c30f069212dc78d4349861e0db42a085431b310c3e1cf85410a8a101c23a8469061e13d42d595ff1cf50c3e203847108ea1dc41d0876906921d241cf830f1cd5101e3b883a10ed20d243a4839f2da2101c7b6848b061e39da220c3d91e49101e1cf96d10b56101caff8e76880f0e7cb68971b09f50d261cf96d1069213041cf96d10692122c23e8e7702ea3eb21a4c40908ea11c41a483a10c8a0e7c3a0836d0a863d247b48e6b09f20c4474c8407081a38da203c29703562e621a4c3a10c8a0e7c3a0836d0ee207bcb7b840708060d247718f491cd638dc17f829103562e3c79a439f8ed21dc41d0839f0e850e861b6844107425be2220c5410a861054220851b0a422fc2220c5430a8210545f5852717c90e7e2208551099a5b3c26c848d073d1366743848b09b11546239847109b310247c044cd9f721224260c4091ed9110630a836d0ee21da42a085430a8e0e84b7c87470c720d342208bd517922f5c32782391ab511063b8876906da0e84b7c8747069a18e430a85410a86151c220851f03fa36046d0864f290a356a220c61506da0e84b7c87710ed21d1c2a086391b4e151c2a08d830c9e0d34a6e8d5c87430db42a0854307425b145ea43a18a82150c29585251b3d0e7e22083a086db0db41829439073d11067438473091239dc3d68e6a873f050c1cf85b51d0e0e8623f8e7a873f07bc0f38143037e030400c80c501760db418082f1137a110479881a102664fa447187cd10ae07bc0f38143037e0e7c9c183a126ce12dc7b8840f1f8512de2a0854509d612962718d9a8883050c2a38ddf1cf657e4bac8e6b079239ba1d0c7cd27d2215c47193830d7a3f2c2cc96791d690e7e34786910d26507479d43859f8a3aa479e848d0b32010408986932d010db60f799c486371c8c3938f5e85d31dc43b49832858b5b3478a4269858a09a4b7b8f591d6a0a547454269a9f20a6c13442c59ca6386c721828f09f2388a134cea109f23a92131cf9f09f23eb2130c4e10eba1d4c1da85e52ee20f7212cc01d010908e61019484841f12bc22084a4835f15142a184f91c2d068e2c5858f1d6d053e49f8978811b1b84bda402d8c5e18dc2c24029813605dcc6d40278d26164439285f90d7e23749b7881d034500862cb84890e465c0c47e401986da021c0a78029000e087c10c821b035e00641b3837314b6246451e89732e5e21149e18a1b046e0b1418191bf22ae1a548e890ef0b32196432a890c8033009c1b680210432086c10e80190059009e046836d010e086410d8027051a09a48ab4027811a09840438263035e00a412c8239041e009a130c36d010e087c10d8269237d009e046836d010e001c013821b0032098406581bb21de09a611b88bc84c30c0c8354239835e0db40038027003208e41b480cb060a429211cc0870436) (q (ReplayFast.packedGroup 6 0x4e1c01e96148347137c6ce40d9834a5a22007c00f1e4101862d28210805b21744408ec4801f00b4007823508863c940078061035e0c3ca1b99970b42083a016c1af001e0c3c01680d903460eaca1b8f25079e3f1420487231f85068e187800f01b206bc8af40d9846a0e12016c02d060606bc1878305095e1da43b881ef0e86103c1d582f1001e50dc79283cf04d2088479281a31bbe06bc18784671e7a391c06c8113034e179476841ef861e00b418181af060a12bc178826908ce136420c8fc51e7a079e131811311c64fa4b15402d861e079c0f782e9078e00b409681a903821302016c3c7061e0ba413481af001e086c233877d0ee21da411684d90636377c735899b0d9e1b1c7f88dd5005a07ca116c3c7061e0ba43b881ef029a0bd41a3840504d206bc187846702e213041168dd51ee20f446fc4405861e05341e382e9035e13040d5844b0816391a1e3c30f05d209a40d784671ea60f1c18582f51ec23ccc2cc826311c62164bd4844b1e910f1e0078235061e0c6c1c2d8eb0d9e50da18dc269044206bc18785450a8660b41894269835e15142a3800f078e0c3c1c2840504d211049a883070512352418082e908120c6c20583fd0942130426c81a7035238c226cc44b1cf513062a28547310e2f8a250c31b1f2e39bc7ca8f4b1c763e142c8803b2a724e7218dc31b29f911061c2840504d23adc2048eb50e460e140d78ea90ee21da43a18418880b0e140d7800f046a0c3c1d384af060e38241e48ea8870b01840074269835e0c3c74c8307095d099e192826683e70a6474241c3adf60fea0d7c17d001e08d40d78f250886018418781f309220f4c0e1830f08ce3844700858b0d22102c6ed840907fa383c9b08dfe83e7003c11a81af1e4a32d422141af801e018418785450a86171c0ba9437332e1684256938108c9018611a877d0ee21da44cd949131d5003e0f9817d00c209a40f997051d3a3aa400783c91d31003e134806103e65c1474e800f2e0e3a941fe81af1d4107ce0308269001e0c3c0f981e7070a101474c84a302fd10160308269070a3aa41eb8de2870b09a40308de3001e0c3c24e8e9908823a646f1997f079a3a72134c2691e4a65fc1c284051e0a0f247854405870a3c141348f251e3605f4cbf84051d860f346f344059e3605f4202824f1bd910162cd8404870b003c187849d1e3609a4792997f001e5c1c2a085450a860e142508f8709f22f4c3f544a19e2a06be2a085450a8612cc27c81af09d636ca1c2c3fd1e2109a6007830f0e4209441c28269093a5c1c26083cf07b62b5425083fd0e351286204840b09b25c147ca84a11c75136609681e703e605fa260cfad0812102c1fe8fc31c8e3e7c250c5f72ce24e14b344269870a003c3908061061e119c25082f704d112862c7872104a21016b3d830e870b1754007830f1bbe12842518f8e858b14745c042699d32133c79a422d8a82150c1aa83611a81084630387410552191a007c22d001e01840b88210845b003c18784af02fa0184108cebb1d2237b4127830f08ce504c74896871e09003e204800e81b30c3c25496f51cf6391c0d38384801f03642a285470422003ccbb8f96801f0844116800f0ed21dc43a180d9061e119c2cc8269098265fc7378f952dfa127c3918f871f161a4416286b711ba237c42e8881118a10147c284f9099b64f4005997c880b5bdc2028ee52cde38ea260c5450a8e65dc7b24269842203642a2854704d21c8ccbb8f9484d308b42cc830f08ce5ea442b88cd074e084406c8263145615142a396f532ee3cda131c5992e1d0846116800f00c20c3c233826304d213042cc821102ea39ac25697a92dea13343498e6284230e64187820f0d1e08442df8ed91d82011401042118b3208441878467099a5ea47be86bf11ba22dc2fb85f91ed25bdc77144cd8b325c0a260c061001e08b4131839904220c3c2338edb1d0e3f647c085bf25265ea44298175041e1a3c2604269801e13341348e86899b003c3918e8504d305d4030800f045a098c1cc8211061e119c107868f04d24a4c3918edb1f0216fcbd48853098322dc2fb85f9179909a67ec872706063d7a131c7690ee21d0c18782631d0a5bf424f8fb71f8612cc22584c107fa53e2131c30f073208443b487710e8615142a185470b2a098c24f84911d0e396473b87230b7e1a441348d931b6d09a673b84f91ce65bdc20282691cb5098e3b487710e86098c7438fc52dfa112c7dc84b3098213e41fe8faa89830c3c2a085450a8636cc0a296e484c70e642a185470e46112c7668e7b0b7e5bf47d686910982364c13196f7080a3bac134c2690bf24e52260c5450a8636dc1fe826288970c3c2a0854503de150c2258db71b7a147c5f1840b2961112e2a0854709be0ed46cb4419858a15042a28dbf09be373a162c4eb0a8215142718dbc845b0184748400f80c2003c75b8e891d6a16441098723045a0b1420c8ea12dee3a2cb798e9d073216fc3f2939510b20a549c18e1b080a3a6220cceb7058a084c75a844b08310b163488693058a3a92225c5450a8e16cc2df83bf1d3910661cd822d1d6e164445b9650845b17dc2fc8ea12dee3a2a007c00f0b2a16647ec400f9e6204b4030830f08ce003c21c81150d2212b447f962b0f924fa444088e326f6112c9b38fa9080a09a2007cebb008204b406c830f08ce) (ReplayFast.packedGroup 6 0x239e2e7824c91cb001c3cb895b0d1923660ca81f691a3007c4b148bfb26a0a1245ec1eb03c6070245bc8b706ba0d6c5ed48b79ac60d845de4899ae860d6c1ae8b88883312ec20c831291270c8c74a488ba53a0f6481b487f840a4daa43dc73b097520c60bb816709b12096ac98029812e00a2411c1771037059c0fb481989165a1a2fecc23187a30442fe8c38902b05e40b481f6900f257c0fb47f78e461ca491347eb830e1be4ab547e5a13a0f3c84b47dd8e0e1d0a3ecc38705d6136401747d7a2e645e48ba874720f51da6931924b21461d1c92a451592d614523a7d5792f9d1cce387851082af055c095473180764fa43dd973c8a1f143c93191790e624942287c7b1034e492c921850f22e51c1615c8337057d1b4e3b985168c4b47ac91f460da2f247cc14792628bff1664b9c450f822a5a6a286c8c5126506be14d81ae896f17dcbc944b38a1e0fee30683fa863f14343f042a18e52157210ac5f9100d01968b2839280b70c7c30b40238812102c382806700c600742d0874f0ec210dc345937500461da42f6844300b61ccccda8309057d016e0268705081610243a78761086e1a2c011867100ce018c9ba87690b4257e42f684430dc20194c9a82a10736052400e805b096e0224259836706ea66d4312880924064a248a684f7042a17fc089803b2abd12ce15d8287068212ca312c5f701120a241b38375101213dc1f7885d118618942c89264896f0194205909e896705dc225406580ca0a84afc814900460a24204840b08ce428c3d8910a80cb0a84382874f0ec210dc338868b00ce018c9ba80230ed257e40a48d4905121a141fe84090816019400e975908ce16843eb86d30bda64d42d984430fb21ec425b84970e660a1ccda867f213a426c1f3909709f212cc5ee44b7b26a665c2fb839b00ce007c00e84a908ca19fc14385410fba084c85284b721211f7684290892116085425b47d9abf20524205906b326a665c2fb82890812102c00f801d2bf2119c3ec84970e660a1ccda833f220659a4439885d110e230c710855d0e52443a3ecc0890bee12a423284f707de2174461893322191f5e150874f0ec210dc33880232bf20524144840b08ce127424887d722061dfc88647d7abf2124423387b10fae1dfc84d47d7abf2127485247b18112069c01d97008efb5aac09942a1abf20ff4150877d0922490a3bec77d05421c143a78761086e019c0319375004657e40a48d490d0a0ff4204840b00ca007c00e97590b421b4c2f699970b861ec41b3867f08821194985913b261e432495195b1034e1ca45f847b1b26a0a1ccd9477d87fa491a1cec70f0a2d0a8601195f902920ff4026840908161c1402d975908ce0e743be913f262e4bbc86581151f9a00ec8cf81350f922204cc091fd05424a9c9ad93192cd60bf49888fd324f91df61fe840b0f621df484c47b1abf205243d6c3fd22011dfe2c88723150224ca3bec77d0efd1e7e1a082868eff0ff4204924a8efb069cafc84670e9e04cc3e588c50e0a016c01d8115073a1f24cc088810ec210dc338868b00ce018c9ba80230ed20a241fe804d0812102c00e975912663f342ae87290efa59ac399869b0ae2110ccda8287254a4a5c19f8fd324e11df68d091ff05424ab23b4c409081600742d087730ed266ca25bc693096d1dc62fb839b0b221a449cb939080471d3c382806700c61d8421b93752e5a57e40a484090816007403b993505064d243b881c507ce2e7c5798b8b17362e4427580228ee35cb420584090e0a019c031874f0ec210dc9ba801d326a0a0c9a483fd00ca5d640be83050da65f3c3a847698bda64d42218387050d1d8621785ee8ea34974ad7909d248a49648bb925f007a599a3a7c0810e091d1e08a81a7007600b43e48136835f02240d744cda2fe45cc8be915722f245d410984cc896f164439188b9118a12da266c5910bee0e6c27c869111721594438888709991cc608a8fcc8e4325140178465017225ac1fc80a08e3705144d24711886617ba382c5ef086612e237ec6e130460d9c18094ce8dc30bc417982be8dbf06640ca802e8cc31684330804d07fa10a421180ed0109198633097e48da764e434d466ba0760f3494c45dd832625d2193c13b037d0c7e11b892082331b5c3c7887b0cd653b40aa86570ca6224c4458831109e23a418f98392b561bcc3498119064e17749a546bd8da61d94a8397888d575b0cc2541418f1a080403e8140827b04f40a384948d47082c07181f68d43113ccb2469b8b4217b234cc799038d19ae29f838309c605543ee94ec85d314b4174406f80de01ac0fb465b893a587a32cc33d03ed195602599a08c07026c0fb45c9a2fe16fe9348255205916d6368857b0d321a6c342868b061d15eebff86d080e31654114400f801e01c22bbc00f0b9100a600780288adb003c2b64559801e180a284c00f0a11154600799be8a8f003cad14545801e501a2a1c00f30211506007999489ff003c33544fb801e61fa26cc00f302d130600786a08977003cb3044a1801e64ba125c00f0495112e00794808887003cb914441801e4e9220cc00f0d45048e0078122880b003ca2b43c7801e15621c2c00f28350c6e007939a861f003c3bf41f7801e07da174c7832f9109a60078071078508b6b5e86d084232284297420f933a19fa0f9c48f097507be1af9552835f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9448e8491d923a46fa08ec11d30cd2abea098aae8ed31da48854a898bca2a246bc4ac19512310a55ed1532e12122c99c4abba1a206948a34ab99cba3be455bc48f2d1d2ad6a3a94050ff52a2e0228a8a948b183cac08a45050925066ea8940956742848849269242648cc0d28725114d2abe48f8dd5075245fcb2d916a955701a4ba34aa7b1c245f2552d5af14b6121c9a34aa3834a1cc2550c99d26912a7e238932295372a6c61d977718b12a7690c921f0792486a54dcc2f18760d4c62f4a999876317c1af8b7c831f063c54c922f0912496254cc48308fe48c254bcbb317b60d4c5de4a95b326140424392649527472c930825122f12a462b5864695072a0c919426184c22fcc2f28b84868b2e1463c8c71068a30ca49fc93f05b52a3e84a803b21f92a36850917b052e488a545c03f20f52a262f185df18892a1e974848d25c12a0e8e1825122dd0b66afa80672be6038c16c4a81a4be49649178489145d29f68bb909d052e487a4d7c305057d23be47793652c7925061d38940931715244c5497986b626ba282c51f0a0906ee0dd99b08f47001c3d14923890e248a495c2a71255256e167895a887b1e3c21e49358f1624d2353c6a712f1229e24788a694f300fcab0432b8af20caa49dc6f5127529de151980294eb07f4a0046a18e261a82330c66100451a8e1c486a294e310cc00c46f58dea0062536c56b08c50e1611a83848b9f173c1874a6b83f24672120c213048129a63c595bc94cf11ecb0c4a658f166642531c4932c59298687090f3051a41aa52fca251949287e50f8c9c94bb45bc91a829b2129296e870910b053641aa52bca57243d29663e2880294af4974907925f004e47c252ad717145d247e91b920922de247c87e4259802a0962529d7d90f0e35f209dc0070276222a528d66306820ad2527c7832a11293698283cd20c5130626084d0824b04940fb44a5894a36a2524c69308750cee19d83c2948f29245234a4b83f66124bc286d7184d2926c72835f06a230da523cb8916ee2de2175c2eb0685291619f831282bb05742684a43a04e472c127917894832dfc1af8c66894f129c09199108347139427581a2947b048c2a8410b821604140fb4947928e0c3a51dccdb06a6325a1a2c359068928e63cb874884db45b413691c0944328846504a378cc651f251ad0e104a243ba519c69d062528c68b68dd5243128be9178dd522ed28b62958cda945707ec1c94a2986b23242513c19926d5285e50b84e509d2334a512cb9f06be336a511c11119a51dbe3b7874894435eec66a4a1f972e0d7c6634575a02215d48ef824f235528763c7838c9437048c231495f832a25423a7c4d70e9d1b7e4af86de9433607c50c43859d720e1250cd7ef0cb9285e65d84eb196d285669383551779041e0238107005d066e0cd8950942725ac28946d383da1b4a508d11f256e4abc85a92a50e8f11d43a34717ab7e2df20cdc19b03321c5a507c0dd2c45283618995a505dd269e49289a6940f281c9304a0b8a52149c5c44a0989761b42503d02707a648ea498c9311ac1174e37285d2940b633c83d4a03a79e407203fc03700fd280628d8bea8dbf1b7c1bd49ff8ace15cc36849fb86f60bc44bb49d78c1e0a024eac9d513ae2ec41ab8bc688770e6421d49f98c1e0c3a4fbd3af2d4e17024fad21907ae406a4f9cc752eee311a4f8ce251e4e0a6c74649ed877e0f042b3965e93d30a0413f8569002a08ca4f3c4ef2bbd27961ec902a93c3488c80d83d92431277e911901b04a647024eed33f3106500a4edd1e9246927668b6922304aa406a312c6252b4e47a41e698a08dcf170c37349d7869e0d745dd49d586b60d841aa8d2e93a73c046f483d91e4527463cb8744939f3ffc8b883cd22dd234e76e828b1d190a46ace88d3052e0a448b147d78fae43824e6c2892c3a2732484c90922da424c14d9224939b3b74acf8e249397010c87049c98b2a62e227fc5c30b8e13fc07b93e68c4f07c431382da938f026cbb749c58922587a4e1c09b0509270661886fb18e9266e2d193c4932b1e2c37949918b2e166c94991b8931f0bc4181812a9317371c295851d17cd248689b83cd1ff923662e29938820f24dc46c40b78202041c023894d016e2482483c9070a85261e18284ac92fb1e5cb73497b8a562efa4b9c60f12e525de38a978692eb1e5c346462b8c56024c1b4827e92e70ce4140496f8982503a4b4c17b02ea06fa4b1c1e503ea0432037c06f048d081e10381be92c31b64bfe495bac8a078c4ad495daf5a11724add7c10ae2092a4abc58f3231252e1c482d722d201ac4a5495380d60932468c01d11a1253e00783c092970e1412648198b362062468c01311a1251ea9786e50b0925065348941230a0f3c8c6494187aa0f248cb493d95f62d0c5aa97b116b524e610089910eae5afa265c4cb03ed24c65ec8da92f6236c2497d40508211166387845892570cdc0da837a925336a46d8852b17b1249e5fb852717dd248e247848d25b50f0e2bb83c284f709ec8968ffb079a44d213dc27b07b20f2c7fa427b9fe60f4c89140878582021c1c4827b066e248649b81f6923725ac28b4919a00a46ac1ec918892231b9c187490db3560b5a485c09b1d29241e19b81f6920b069c9f2488b840a06f20b7d6ef026d05960b2816f03ed09d613a888b2515240659d8357169d) (ReplayFast.packedGroup 6 0xc418286d107ce119c1309896806300c400b828911ee5c5c25799bd157a4dac4a78335155e29442f28ac894a32c2c624880f1875253e189966515824daa47bc34104e20aa4c3144db87aa4252264c01b02ee059c0b884370842103431a8643003201a4322828904b2408c3ce8ded0c12005c02588f703ee136c264830514a1132625797170992364c51748f78eca3604aac46099e023c5c1ea8f22840f4904bb6902c803717bc00d40e581ca253a00dc01b086206cc0ba816b0036103410581b32b82258cba9810d001e0394322864307fe4fec1e08419040e15cc27784c30da2249c9f785131c3e5264add85df1b4116a68d987168a9f62441a2c34507ae407a1a2d01d07a248a2157c4890585006e2f7801a80db43846ea90fc80375704321854f0c8a006c15482b3055e18546fd900f069a0a24181836705e20c141b98fdd2faa06cc0368aaf068a10942aa947309e230546128c572f3a31221a2cb17024a0d142568dd30bbe29a426186d72f6e31822a7c01b0552190c47b42a5a52a153c950401b8bde006c006864500360a940d984190aaa278427981750b525f542d283090da2382456245a99b3a2a64409807d03523fb21a0d4750681107e30480eb01de0f02152c01b001a107c2d482a511ef378cae0441f803619142068425056a09c40d9841f04ea13c41e080eb0c11107e52395c100e6403a00dd8f300351066c8592608037006c20682b5060e0bcc18483e704c223da1a0cde300e6159cbc7401b9bda191430382a500321e74ae089e10366107cb238e09086e403c2108a47054a05d42a28419068215dc00d4ded9bda10dc3fc95729c130e1c2f58a469c0b45fc8e8824f205925b64b695789b7f57246df4e0185b604f4a6544fb8e6a1cec27d4dffb08212ba6e7c7f9086e37b41ff806a9417282c38b46c98d92373a494cc7b18e614ac5c349279252249c294852d1b9d37ee6f196469bf31acc9324df5b20611d4c8741dd83ba640c9278471245d37c601c80431fd537b621b83ff0ff5379e8b7923304aa40726f1d47500e624ecc8982d49bbf07ac0f181bc9bb745e49308255204d375e4a294e89ba7177c33c97571329371e832824f23c5331e12a8251202901aeb23824728fa01ac2114a0f868607a46634559846e283a26dc559083e0c3a195c2f50655068e0d184e909b636ea562c425158936de3fc90128ba70eec2e94d9d96862d6c1af8afa9b371664b17822e88db0d4c2364d99948e11bc27485748d570c4c35591429b2711ac25244cb9b32364a264c4cb0eea13244b744cb8ab2107c4b7831f09951a9638586a497b3069486b4a9f98924ca45854435ab6631e2216c435085a2a7c2448bd8953f10b454f92de8e2f1c5c62c4d999b3211f423f92949b334af4244928c88d7056c26887651b0110d698f843525ca11ac9934d93a56e4b0c241928e97cb2fc42908be49b031db43ba89469ab7049c8aa4253a01a46dc1299160957b2ef45eb8afb157a2f220cdc1f70246066c1874d418eda1dd43bb8946894b068c2524bd988e64b52355c6ab2c4d204e5ec8bd717562e9457d881316f928cec258a3308c534e6826930725a20f4c974470f8e1e1462697c52d170528865108d2f1aee0d845e04d2f86ba0d6c5f8437184020dc2134c42104d12b5656a94909a57540499e4d27a03648641e6921a9a2b003c0fb8097005d341ea758c3c998f09dc1a181eb130132d6bbd855c8c07025c30140718aba4e840384cb3802e5d7205dc0c5017624da027c4d9009d06b62448723035932762628508992f1b349d14c91988e044463a4bf3994e044466a4beb981204445ff4be7a44e4894391922097c717e45df4bdda04e48ec1e69230835b06b447e4b1796125ddc5884af196122bc41af8b1693f358844fc960897a72c740888b2097a300fcb424bcd8bf25a12480c90106ba2d3c1a78b3e978f2ffcbbb8c08835b4e340d646c98a4a370a162c52b05891b0e36186c90b0916c611885b0898323642c2896d09812efe2ca9649045d2eee2d09436977305243bd466b8cd64a324bfc6630d4d1dee2d095fe814302843bd897e8eff11cc3bf446f977211ba1c2c5e319ad092e1c2824a976f10240d94bb3817253a25d8c3db20892e665cc8c6109b631625ccc4df09ca315a5cbc66d0ff603bcc934b8f81a6517a5bbc4430b092bf633680ef05b92bbe2e3999e95db628c1eb89da95d748d490c829d21291b068158fff05363f7a2d6c5ad2789048609082ee8d771b042af86ba95d314945b14ae78b4263a2570ca47176e2b842f0846e95b361cc1c996a31b95280620a8527140111be56c8d2d06b235f20eed14503ba120489341dda28a11bc0ee4a918af22a42572d2e11baa46ba56fd5b718e52a5e56f8a971ac60d646934ae3834e1cc2570ca47176e17845dc4adf952e0d7c1a88d3895af0dd456b4add83522f6a498c9311a5617841ca4adb916e32f464d835f17292b665dc8bc4923f247c5578dd513952b5e32298f695ab1cdc2214ad381162b460dc81b503ed049661d811118b1048609081249583598c19e82b495132a2456046478b4a156439a8646959f1c2c566c3fb08212b2e87e847122050c7e18f8a3c959352649304ac7a6920ccc4844abd8f26203a543d153157a2a1a562d7fb09752a861448aa08f7312343dc4a8f951e010c01f906a9587)) (q (ReplayFast.packedGroup 6 0x16248dc47e3939245f42c4917a812b052404a42678bf2099a0d7c1af21ad1c4eaeb9405050a1c4c28841afa35e4cdc0d793148f730444544472198e6310463886df943a1b4e2ef88f8812b1b4c04a849102fa05ac0619753075a1024370980f0256375a2fec6df022217f236fcc1918c230a4bce8c4e8da710cc04a85ef02fa13cc277820b26a2135c219840b0d6e043480780e101c6091a35bc5c12fd6626c0888c3d188a2a247fc45cb8bca178c54a45c18b82172cb5198d88b83172cc4d97771512170462245cb98e62e0c6208c710bbe292a29bc5910f71128e0888ade88ab16442fb81131491114e37486b6812b082c04a94cb0816043216cc3871dfa2b847914277981a30242758bc6843f4c84999914911fe46aa0f3c5a110d1025604181670946082c21984a90bde025400381e7089e114c218894512a211541899351043e2b5c13b8f1705b21b2420184eb1a8e3d6a22ad629144e589a0f3c4a3095203fc189935115ae128c2548431000e020c040843303ce3c5c16c898b0da6115422b96570e410b661c38f5515c23f1a0f3c4a30952082c0f3821fa6a2030c0038083041625144a881f7013621d20f3c105024503feb14821e812b10cc2f784a3095210e40b3846706020bc404a844f08a610c407f837506d6079c49289b312ca26a44cf99a51355079e2678083128a254416c81e6899f086c75c42d9841610cc9b584d9013610249a482d922f6484c88494992142499c089969a85b35d8c4a9826083cf0b6493091792422593488340ff81fe2544041894504164ed404081e726d6086c3f144038d92179450f421b9d1a3be472e84cf1e45079e05c81e681ff24944b289a1135203fc4df41e78dbe026c20482b8812b0bc418084330bde128c254816708ce10c404a871906ea0dac201853703ce086c48a84c88a6f1dac3b98f170e865f3c20789cc83cf119c219890f03ce041c264d25b239245dc90784cf2209079e29b8c7d24d245ec90981e72211100e23382d918ca451c8d4932b2c9a4a0216cca93020f57cca0f82d90d4615c44e14095860210cc2f784a30952020408383871e2e0dec63289151992262c36984570806595c04a99b2820f0c0421985ef094612a40b384670b96206c0838925136626ac91c89a0820f059c25184a9086617bc18082f10b96206c04084670416243c1d581070106020421984c90dbe244435195af048e635c5f744c981060204105843305121324c6b8a1f229246ac9f59282943f10d462b826090372454487898a8b9712a492c8915010602041058c650b96132454945cb98ca1b7c351824715251326a0f85cb09920b6210fc21f121e5b32083c1010172206c0838123033d243e1058457121e2542083c10109b2041a434d8e90cc1128e43484a301820c140e2495f999e2b020ccc19912bd21a6218886893ab138c50f4869860a001c18482f70d9a127424b84a30d5a082c5d9816701022f844348bdf131632f408080c301725f3c08389d52441332675c8eab04a23f1a488d7ed321a244265ec409240a2424be74bdf892e128cb258bde90d3001c78b8bdf10d249625f0d9b917c25e7a5efc20b121e65ec4a8486980ee10cc1d386c910d22f7c0618a21243d2f7e204920507fa28845084bb3860a001c5d9498b8d9256c42718dbd17be36ca434c869131531f663285e31b72138c6e54bb3893a128c10594cb075a2eca5f0c6e508525d3229bc4eb0a6d21a62ef88690de12ece5d989bc8a6f14dc28f8be0984f60bc5e245c18aa63fe44568c2711da170262bc5250a5631a2624d22124ca498c908802723e530de9338ab3244530961c3819d1a2a25da60acb47169214745a74c07869e0d7461b4bef980e302428e8c0e97d367d44ee497b92f635c25f2d017203640b401390188a07140c8b7858f24652c7ec18917a82bb0094229815c91a7234c77e495399a6147c66642d7a8ee254c16b40dd81a6037458f4b3f99362e5465b97b119792c5e29c853d0a7e3622505ca0b1a5e31d2585c4090e1f18f401845cf93fe58b43874249849251f440485ce95ef42f43d892c2873f1c941cf42678516099a558ca692fbd24fe26b98dc8cd31bd449f40278526009a2e9c6690ba527c64e689f092b707ac4ad42d38c160b4a259c09d09652a4600c84331561278e00c843313c526ce00c84331365046627181188b7b1d5c2de4107870e041a412d61d10491fae29287ea8fb3087c3ec45b58b3e16d21cfc591073d244654898fb0f3a2442500ce1f14022f92562cc6d0a3e31ca560ccd5199214945cd4abd957a45ba364c6c917de2fdc28e8be888f741d486d847b21992af690c829721292abe63e811119011b26364852b0a3e3722506d5a914192aae6b081111b510b4e16997c0952b372c0888d7894d31d946a04a5184025f1a4a7d83b15ee2cfc1a88b0291ef102401844b980ce12e2280ca950a02497c246925880d71fe43fd806a8ef33fb488483d321fd190e928910708f6499231ad369214100c62f7801b803600c4c6f45cd8ef2108a264d5f5048e0b3c09189488063006c0be8030833745e451f92308063006c555801b0c8a00c4cdb81050c6a10c4214974d2a0615cc2e693f702ee059c3ce860903350cd651f91aa8063006c0bb81710992191403b828904b2408c02580470c86109400681c72e9a5b2c3c0876b0ae6) (q (ReplayFast.packedGroup 6 0x4e642b78167020a15ac07f979f041607dc0cc8083010225ac2b3843108120424b0f985b049a03645cc898b15250366c6b821c8173025404d820b01b2102c251805501720434205961f01c6040205cc09b01b2102c21484310812128c04a8edf017e10cc18184d5142e041c3a580b90d9e4caa081c10705ca087a06cc09b017e0364a658307060603640818409057d036606194e8813710cc2f7809b01b204240828167021605c404080bf012a082c21998750ff25c5428c80070332150c2e584c5020e488c884923324b61214c6045cb8caa5bb42d4c2f310151466180830505e2241c2819717027245ec88491cd2142484c8fa8113051a5294b0644c59212242c14843b7a81a153a06cc4330bde0362172c107076e13a464d8cb9172a0b9465443b7994a335c5cf8caf05cb07ec172412387ae0f5480440d9817e06ca04dc4330bde0edc0828167086600c4084980f12aa082c0fb8171051202fc04a99b30136254409180d9240a616c18291430272087c21884a533864e2c5499499140103661db8105041610cc0188109301e059c0fb99b3013625440918171017e02541808309228604e406c43b7818610cc1db44a3841602fcbb043b7806202fc1db820b021a0afc18194ca876f082c05f83072ec10d0e5628b868563165440d427995723cb2125c09b0fc2183c3cf424787820efc0099424835f0224c9e40df9512172c25140bf817e10cc47b84330bde02fc04a80c3086213d40d7961f01be091c0ba80d9098664c2123c301035d037e04a81af2c3e05f405f80c30416043406f8431085205ac12386a309ae10cc1db82bb04960d0c57082790dfa1c54566424b86860bcca0a82b0835f05f405f80c30416043406f8095086213d44b1816b048e1a8c21985ef01e60afc15c99b5076e0dd43ce824b201e66d41b398272caa0c3c26285190b5206ba1dbc34d09ae025421983438272172c3638a8924721c82158c5cb10d1091e0f5817d041602fc061810c83774bac83383cd261104e6c61990882030edc9ae93490ad25f0205fc17d017d03fe04a820b12aa286a070c40926ba4d244848569138d02fe0ba80bf09ae025421985ef01c20c049a882b10b5a03fc2198431020e1d2c5438b3e81ff025421984310e965f5445b8931244502e665b8b95197602e464440e1812a02fc20584330bde10c4206842901fe0384219900f09a903fe27a85ef02ea135c08099310bde135c03984c3201e640c8c38139053203fa080c12501cb403c070c7f92b8102fe218820b021a038c06f9753017e5f0413f860f2e7e082c08680e3017e038406f96332b26267421985ef012a403c07240bfaea610cc04a85ef02ea082c08680e301c2091c3dc82f306020d0c184935109ae5f541f38aab037602fc0808bd490172fa40838c368f73135c8078beb024a0a449a4830508125f5235bcc030d6e32da367c6cf0a52149c5d0471b93224f42367ccd50a5a2e6a363cc71188651045c241bbb18206ea35bcc7f19125d6c65d44d5980630046048b711816041cc9d41bb996e5ddc64d4101aa462852072c4d7024a10cc07980e52fd604445448b790a5206ba072c43301fe039205fcaab2d4602fa07fc721022214a45bc40e5886603cc80981af0f721c8205fcaab2f02177c47c838d187635746868bbd01731b6440540b794d2135204ac0e50106020405c8145012a10cc05b80bf0062603c4d240b781ca059c0be80b9028a025407f80a3020206ec00380b701165cb430441bb814606ec56940ff81720394040820b028a020c48a87a281cb039406080b981fe042407f80c3017117065f2902a89574bfc25592e90b224b9a255c5890b164baa195d10907b23fb205cc14901fe12ac1958007041602e40bf40bd8a9e582c0d940b9817202f449b44cf93ea487a255c4330bde12ac2778095085227b4ae044ab89ae13bc27984330bde12ac3fc8874895710cc35b4139a4aa45f491a813922150cae04a832b02fa05c438d432b82920caa1c2c51f2ab50cae04a832b060a457a195c0950416279c180834d0866135c27985ef0b82403cab195c081b3442491990a124ce494c06c922284670fe42084107ae825d8c1c240ff81ca059c119810701fe0c24041817102fa025421982f30bde006c0858f011e2e0f5461b423381ca03fc10c8171012a05f418484ab024e254404d81070106119c21982f30bde006c21499b317d208cc52b93992479006e00d8ef0820f0c0407fc095086603fc0188925057d03fe21884330bde2494072817108ce03fc17b84cf01ca059c0858925000e039407f86cf0d8e059c0b8820b03d6066408386690a86047614883e717162dc45cd8b9f2eb62e3207fc0070106059c0b8817d012a082c18984ab0656047417780ff2c5225140cc936a924b03940b8891582fa025438d40e582920392488d00307b64632487d56305ba2bf4c1240e584165d8407284330bde21d604a95c081cb05ac277820b12c60392434c7b931250396ba980e48e370c1425746b7a01e1ada0e1c1270385191e3b687630c8d070e04e850b0385087652384330b81079e6928bad0a4a34820ecca2506ba0d6c5fb4095812a03044348083012a020421981e70812119c38d821d043207649a48925133121a604a80c1012a0514c6380952ea625a2229c58b08a5206e40d91b50b2246da40dc58f0b16) (ReplayFast.packedGroup 6 0x7b448346cf92f662d211cc64f04711b1e6038bfc8d6f1e3cbc146ab81460afa291c79306fe1b64af585228b6f1e34275807d0b6d0af6051825f05791a8e55f97ce8d3305140a599748d1316ac24e99528d07069426244078902101a340c01b20451986033889a8cb3019c04246558b4651aa31bc9850cc109a69bc8132837306e41348ad08c5f011cbbe82591166112a316c6fb06b2531a310d4a30a45184e38486128c1f30b40888c308c131e3c3764605a8fa217c34645dd921e1fea084c0470212112a2ebc4252dc5172ec5483a8841f00f4b18820e8b5300f401b8fde85a75604169830e8af708049a9456f803603922b6c1c5020613122b2c7970b3e1cd4316868110f62dda2a3c01b0096408a2a0d2ab0e464ab228cd57330d1145e8b59167237d12fe479889110d612fa262cb9f00362bcc5c88519173a13145cd818d0a2d14662178b9b173e131627584c48a2f10945c944d58da6148a264c20d09e21a62262c1111721129642983a8894700d4235c58b02df1a4c089816e885b1e343c38cda873b61ac38e43798b3e15ea1b4c7670edd0d862c8881f10422074462856511ba18842eb86b8868f282c38b433b86762e0c63a8c61089e315a19dc33b0a56147c633844f18dd0cee5bf8b89089e0b1218dd35701f10b9600e8015010b006c0424249849205c40d9424982e248bc8bb8249147e153c2e29491031d0926c4f972515010876238826a83c3113c0f081c70eda5eca0d1c1a30949083e01e822a81cb047420480e50c1205f44e940e581ca047634385ee81cb103410e80e52ae60ffc03540e581ca2c2c1078249060a0c24185811c843b2c2c07282490612169418582f7060a1ab4204820f086e5bac31786890d062824233817d0c2a0474468821d05ca0714302831b0ff21d3c517431bb26e2a4cc669973199e2882172ca7d157a0f545464291802e007c042411d838a209408e424981ca05f4072840904920b9410796eb02e20964b76829105e20ddc39c94b70e7e0dac18d8e952ae65c5c26486b7338629845498a05034e18e4409429181ca102410782492dd60b94b76825902ce05c40bb8313052251d407786591d290a46204817105ca5bb441282912e2e12bc35b42e58c7600c2124c0e502fa0924585820f01ca10240b896ed05ca6434257941f2e2e55cc35b8139104a2c7a172c42704932c2c10780e5081210dc1ff862f0c6e1a24341817d003205dc0b8816722be0964b7682e505e20cec1b497cb037e3a540f59477147a0924235842d094a132219dc01906f619fc19d88d1010a005c2a8846b2d9661d219dc25900c661d40fb806906750b96b76915f02e2006418981c505ca234404280170a8219fcc25846b085a129456d8a1085cb0714b7688250d560b92107c0e502fa2c2c0728409085e10941068699321a5d34c98406380c603c2072c40d176e083c1bc8b0b0b4a0c2c184830500320394366873b0e6a13d41b086830c5a251a072c20f16160de45db84d70b4a0c2c1848305073a15b4368849d038a03941a3439d86160c24182836086f3083c182830b16160c242178361838a0f9c1309029151a2dc403e8af286570eec269421f87ae087a107c40d041e0cac213807308125702195c20f0656373a18bd213203209548b5420f862e2edc26b820f06560d84180900f0812570421397d5024a12b4261841f0bf90d861958317176e2c2c26b820f08120d840e28639084e0e74bea837902490e7627789ed32610de656d89de86c3083c5db8b0b062e0cac20484d7201e071431c834797d622644f0432b885e0c5e5db84d7041e102419580df2faa0c5a195c4f32faa04e418bd269221242849309233120a15f2172c3e705ca2df213dcd3904f6123c24699d285cb2e945e48afb1756016c5de42d987762ac210fc3c920a508763b688e705b624340f58346843741ec7ef82552141083e0ba8bb68417341c61141dd988632fc63841d98e461aecb5293728333178c6e8410da0864a541ec92c68217279491a41058c1e0a0a081c10320e62aea081d11f216a069c95b41018eba5e2207fc1d91afa0d845e240e3841e25da070ca2319490366bf18ca28183522cc86839c817f1c9c3fb926a812b498c392926481074afc95b83db2079020619590fc8037006c0a1808103da006c4c6801b0182020421980e1060227c42f781071e45020638880bf02ce05c40be80830102006c04a820b0212041408587a30a8e064c4a685dd0ade0ec406c996b27de269a06cc01b012a0de4b6481dd062d02fe05f801b02860362070c3730035036600d820b2fe102fe060801a81371654a599670803710cc2f7801b013610cc05f810907123c8c1c380d913e2041a06cc1710caa5bb49a8830113d216a205fc0bf01363c5c6f483db1e45006e21985ef01b2020c05f809b1e2e1dcc3b581ed0eee025400d80e108124d74214843107fa159c2d585170e865de44c58cc91731038600d80d902e2042404d80bf086600c415f8305086600c43708eb92e2e086a00dc0d90106026c3b9876b012a10cc184961f00360c043a282d881b3026c061896281731c343cc8744813702fc04a820b013602e4afc85a1081657fcbb040b9812a026cb0f80bf041610cc05c8083021204140b88167076207dc214856b0ade16ac07f80d901c2040a06cc0bf0172026c04a84290762)))) (q (q (ReplayFast.packedGroup 6 0x2a8c09988c911c61f3442b8629246e0db491a41d9834a169a081c1fb2d3d02ce84a90a5156e4242058c0b1003605f42be8231009615bc109830105e60c241838d49095e02cc81181d9278e040a0ecc74b012a312456e85a682071d2c20882bb02062a5c2d34103b2e65b8c21385ef326102cec558923127e122c99740b188160c042be804b0d0218dc0be82890ade084c17983092c3e119c05880b3256e4af485a927325761c8c01d8591096d02ceb0f8467003617441fe80b315ee4ab2059c10303b200ec22a81330e621f2c47187b70166022493896352551076685890bb216e42e42c881d888ab00ec0d392a7258249d48ea808908a9040e94f926f215e4a6c35c8591034e1c82058c3090ade0c04b0f874b08ce006c183857d0caa012c340863702fa0a2410982f3020611ac3ed88b90162437c1e790c68163084cb0f846702661f2c44f87b7061215bc180874b0afa195414480b10f6214d439483fd263914d65c48bf7175e1bac29a48b9a60a0f3c99c47db8352069486d446b88d606a40d290d7079e4312235c1330f964fa444f88c511c60db42358727266e58d4944446b96062e245fb8baf0bca1bac29a93368207040c09987cb27d2231447187db06da43549969331250a00ec393846a86db1c942c8836c8fb74cbc99a93330e520984338855c8d734a7437492a08cab1f6cb0f462991fa4e0c93545a7a44e481c55b92188afb012c9a8972d010a01a4c6f4195832a283a1f7ca4700fa253a1cbc1a51df9084e18382130ade442a109c21306120c1c88689070e4a0e5c1f7857d074e0c2418397d48afb164435f944f27e90fbe18388f920d5084e10983fd060e43f21cbc21311f20c24183910d120e1c942d3859105e6158c349906d0c52232442c839727ea0ff4888439786120c1c88682f30d26119c1cb961f22210e5e2b185a706120c1c8868591120e1c9417988f90d2641b431488c910b215f488d421391f20c24183910d120e1c942d3859105e6242c10985630d1e1a4c348862920da4454888911711862324044803f10ba21641f788fd09ee119c241845d2232130c0be86b884270c1c47c890b0612443448387250b4e164410986bf11c6237c42c88c50c5217dc83793f52249084e183890b061244341099125090644f41cb914102fa0f647fb439782fa19547fb83cd225d084e183890b21fa0c24183910d0b22241c39288f91216169c2fb8629118a0e6c179821311720e5c55948b9a21a120c88c911d07b205f47f7421385e60c1c2d185ed286e16cc45c8213042e43c2485c309060e443448387250b4e242c349890d0bee44342c8961f08ce589435f490d860e4402485c30712151ae67f783cd22250e5e1cb8693042e1c942c885f72e6a4e5446388cd0bb21ae210ac325042923e6200830711f217dc88048f986120c1c88682f311f21a4c87c48f98b4e0c24183910d0b22241c3928629118e233447c93c9060218543a582a313de27ac35f93950d72102c2ec8a8691f30c242008307221a241c17988f908ce587c3928591121a243c10a83252222122488d490fa24a122489f490da1ee122487a48f986120c1c886890705e623e487c41d98dd20762483c307060243ea2d3c307060243ec1449351060e0a7483590fd13364f1488485a707b205f47f648f78e461afa46ec29921d50b3632882cc849b15cc1264027804e3fb40268637010a05f48848069220a0f3c87f402791ee23748848027286e4f02013c8f72c3e4d442338ad71a920c248868907081e4f1c156910b21e643ec013890b85e643e2483c301220e43ec1f3872700fa241600d8b0291bb441c46e90e12c3e4d4417983010612119c14490f921f6443434987270b161afc47187bb120a41ac1f3807d01612416b0f846711ee103c9e3910b11f3009c87948f78b5e168487088dd2211169e88285a707aa43f22d3c5af21c2169c46ec25504a23fb487787ad809a19622d3c7ad220e169c88585af21c20b4c205906a9133006c2e8487b803e005c04242678b2a099a03fd60d001201fa25bc1130d265bc218fc1ed063d0b4e2ca84b683eb07d416946d383d61b4a2eec5932721160607785dc82bb005c0ae44598b021162082c10529b50cae3cc867685d71b9419541e189da07820cac19505d518de00d863690eb080c00d8a5090d34ebc56c4825993a25ba410c73d15a90c7e0ef831e8e6b1cd4567404f855e013a22cc57308b1207e0ce8715309d1a36072868c903b216c9eb87f322d64854b58909088f711ec40e910d08ea433a40ec473091a41c240dd0e9103643b423a91a6903711cc24690e69027097caca47078c7e1c1c4a341b7abee06da405c03b2f7e069400581308fef1074ba647e180362c123dcc01b163112de0449671096e17dc14d820f0a4a026a3d1c04d01091b8e46880848047109c01144598dc611623cfc1c509891e1e04a8c0e8eef4b8c83083cd26051dce2958ae8817f18e43a5409597ce02fc04a4667ae8a4ce2309c6670c25127e24f961e855f102c780830b0ee60c1c7468f2d055e3c723b9c3070edf05c42f5476ba2f2427c14d92628e8b044c39fc1a90e73122c2b2c0432d3113ee2d2856509f51c86099944d2bf51c76b0489c303791c5e38b848b090a496238bd10508fa441a169c09705a51c4600d801901751bf667b8dab1b5e27f45ad46d383d2) (ReplayFast.packedGroup 6 0x564c933438980be0c14c66836505f605f4c6b822f0fe2071e9f481c6870f022c09d805f060a633417d802906ca455c8e680410b1e0e2411787f127d20e1a1c4c2890532564c8e7438786ca017c17d817d31ae071e2038a928277022c18282fb0052071c46887a30275071e17d817d2ae605dc00d87670cc6071c21b413b85b607ac17d88d100be63341b2817d31ae006c54183d5113604ec072973b21420afc341436585f6017c0b88a3522110d8e045801b02f2112a1b0d6550b990c4e00d843683e7043c0f942fb80be403a137c3250b2a1ca42fc8363107a20fc9b787ef04de000c11742f980be0c4a15dc66b05760f441e4903485774a2c1eb9036856b11044fc42af9dd21fa2152c48922190a862f286b684f32e140568c0a81730dbc05c42198b2a163c933420fac66403a0f6d5ff0ad6505a0f2c1a7026506f61cd80890f4d022e02f8eb91d1a022c12881bd1e45022e746808b07fa10242058f0d1e4e38941698f1c837b022c31b85ea813710cc346408b837a0864780838703ca07b41c48efd1dba5954786808b2a2258841408f271c4a17cc2c9829d05420a741c383070ede3a34107809b06be28a2045c08b055e0c1c38782be8117017c38786ab011506f602f82a504be08640f281ed0116234c05181bd056a09e2152c25f04323c04157805f0ede234c77e8e8d151638942f887f10f764f5478e42a1837a09e626283971cb908661818e5d04f2028c10c8f01070e58a417d8f132cfa3cb408a85972706215c4668565314a068438c837b05120be4bc88e8c8433397478082191d1a27c41be8f1c8433086478042799e023dfc0458219861a09e210bc113025d085626199768427130cb36410d8f2628aa061c113242900d62438035096d02ce3748a668163006c53b405f8162084c18080b301860434150821900be0694947405f842602c405980c3021a0a8410c856f0612017c255830105e61d2c94792e125ca49e497190c10e4a085c349840125a60e6c2fb821506c247ecba482a306aa0d4465342a1806a412210cc56f0166030c08692e306120bcc18082130ade017c05980c3021a48dc2558307251e49e439297d502dd043618480b100be030c33380c304262adc02f80b105e64a1c1ec9030818708642b7830900be02cc255821305e6030c90b81130e7248da061c0b3043215bc184805f0956084c24680c300864f941d440c3842615bc058805f01660c24255821901861234393810d05e64822086c8a702de00d480e40c38ade0c2402f80b10602030c086421986020c24059805f0162084c0d4810d0ade017c058830101874104180805f01620bcc061902f24da0f6493b40c38602084c349936711c621649c192188167017c058856f04260c041798309060e587c20583fd08ce030c7ed8195006a02cc0d481a7217a42ec853858b03771c8c25b40b38ade084c1798309037606943ed80b321964364856858b073617dc10b869306c21afcba488df06aa5a2a0ddc3012441030e061840b0376587c18096af061215bc3a5846700be02c410982f30432098495f93390e4a4cda10cc21920be4ce49439337006a16440b741bb8186587c180840b2d5e0c242b7874b00be02c410981bb26a20a241508b890432499c8149269214201f429b42a18ade0c241cc421997ea178c5c441bbac3e0c04233805f016215bc10982f3061206ec04a901b244e128c90341bba07e4b149639277006a1644391816e832b06540d481a7217106565ec92be818710bc20584332c3e0c04b5783090ade1d2c183809507ce2c0c5f88baf17121bac5fb40b3834a0d9202fc5a328d617bc2d1805f278a4f1c02880b10ade084c18082f306120c1c2f68195017e102c06180c92faa17041f785a680bf02ccb0f805f0d6217ba02fc3010166587c9a882890b4602c42b7821305e60c242f7867100be06ec10c92b725864b0493a89c5042e17b495885b30ee20ff49534219ac3e119c10c81a70e62232415289c507fa0a82152d2bb12664af2150c2a125661d1c95542a18aba24cc2a087472569086685a90bd217627143bf90b28377119c10c83fd03761ec4849405f8bde19c418080b32c3e5abc184856f0e96119c9a882890162084c183805f05760a9415083998e521c9c93542a186ca0a8498183d120c10a8639282a086cb436439290da857706a47ed81a507a24312152cbf109d62fda02fc5ef01660ff433883010166587cb5783090ade1d2c2339351051202c410982f3054a0aec851803b034a2a8c42083650e4e4c0c944931720c20e6402f821702260224b46436597e204441b242bbac3e119c39285910aba23244638aa3119a1afc9c486932152271485542a5a4d64294150caa311920a849324219a07a0f4494d41bba52e0f4481c40b38bde10bc2d18219060e0c241798301042615bc05884550bde17b42e199970cba11ac26b8433016613d4aa4888b0822109c34581bb1e02151441284430132116c1fd41bb8e9606ec0f9848f021e044c1ca893d0a1201f46f741bb8e96293415281bb0fb61ca42458bda83b3104421396e281670c1c18482f30602084c2b780b108ce02cc09987cd10ae0aec02181d885772bac15d41d9a70623f40dd40b383b202ca259c1ff0db21ada235c0b10a9d11560f685a30ade17bc213868b0bda110c25984108577169c54780b3034a)) (q (ReplayFast.packedGroup 6 0x122439184670b2214fc7b7961f07fa3a9c3338f9c8cbf195479787230b22028c29f865f0d06587c3468e5507fa19aa346d61f0a7e0ff4aff856b282e3a6c3338f828d0715bc7b1800f0821197e39185911e060ff4b0f853f0cbe3954335ce710ccf0a6c715465fac3e1dec747853f053638ac7d2817307a637f2044c0890a7e14ecca086028cab15bc79441c387923e4ccc183d71c19003e261841d07822c5c0e18557001d191e14d8eae8c870c0c7a3462f9ef20f4c6fb46298906656a301c53b0a7265122f8c53b0a7237f4cac8e068bd70fac43697368b9b05cc70345c18912123c73e45b58dd63282131c72308fe098a2d7d19b2321169e0208ebc8b1f07fcc8d43618ff60d822b6d047043f15b41ea821e8adb15b41e883cf209515b65d892cc8a2b07e43f5418d831a33d467884eb0a290a860ff82a0831b15b4217801b031915b667a856d09d61094678456d99ea1094678851580362cb43c695c5116a213c9d78ce088b700bc22d851489f72df462c8c3b04d2317a184c3090b4205bcb0285a708d617b42f7946d0cbe170c3cb830f0e6e24243a7856c88d71d0400384fa82df05bc366961f02de11ac36699530b1e169e322985a8b47165466f458f8b1e05bc20584092c0a0c140dd42d3a2ee497484e925905a649122c7c16f0d9a587a2bec6430afa64cc881416f8f3210243a1870d08d62afcab786770e9657fcb0f840b085e003421887190b1617bc3f1816e8b171914c7744b9830a0cb20c6cce119e6339c0c68b2c88f713140fd81f9163911ae31f85ab0e960c0c31f85ab0e960dd42d0842f0f321d0c386956f0cee16bc1d58587001a10c438c840b02df1bdc0b7846b004e02cc25c85c9091a376a235c34d08d64d245828bff18164ca42128c0088d75604a02802508d611ea0b7c16f1806316c6178b7d1876204c9a4416f804e02cc25c8fdd043617246ed82f1034e05bc18b458398b62a7c61d447b8c8615f440d847b22160b4c880457d8c8611d424692568aef31140888c728acb1ab43a5408b81161c1a2a8c08b1061151604588228243022c09044fb811613ea0dcc08b0371150e04586028213022c0844541811618ba29bc08b1049130604584c08a6b022c41045098116191a26cc08b15a112ee0458a3c894f022c253416581160592255c08b10290f0e04583c280df022c03744a3811621fa007c08b001d128604585768053022c014446b8116154222ac08b0a89112e04585428887022c26c4441811612ea20ac08b0941103e045844a880f022c2214405811610121e3c08b078d0c3e045830e83ef022c0fb4385830e0e121bcc49306f10fee04587970e16110a1cdd583089e634a1ccc06911350e5e04585b4871343ec9109219103245b21b6ca012b7610546d2852b1b3d07f629581fd2a2e4efcbca42a589160a921b2c49d2a1d0cf6b04892e863b022c301828681cf039c33442fb87ce277426242ab87e61fea154d17b0532499a151cd2b12110406c3c85df0201071e45587d5115220cc0e397948527022c102880684d314ac0f74251b17657ea0e3d4cd2a8506ee48483e70f3d02c638c873b0e7a40ac813901b06163fb4058901d27b206ec0e382991ffe0bf439f81132031071e8138fed0916010c1d48855118a216c3f9901b0352131471993732d523ffc810901705fa4d0ca0241bba056409c80e848b27b2010c1d48855118a216c3f987bd0fa20a2471996a91ffe405c151880b1fbd02c60dd90270e7a406c1858fed03521cec81586cd038e131414c8293053a3ffc80b80b11fbd071e2d59953038906ee2d5873b0d9a654cb0f985a8277022c261831c816702cc09d856f00be45ecc42836505f605f4c6b81bb33822a0a0ddc13b0166017c2b7988506ca0bec0be98d708160ff45498a05249212043d8413b82760bec02f817d038e635a09dc25106ca017c09d8a05007602cc0dd8a93034e10249a4877d2c2d09461b2805f05f605f4c6b8467090e12141c495fd150506ee8dd825122c504ee17d805f02fa635c20581c68167022c02f82fb003602cc0dd813b04d25e5a09dc1bb00be0bec0be98d70276071e1ea8a82827704ec1c4805f05f605f4c6b81bb0dd202cc1b28487081e2a9c39286bb038e238a134c2a70c5d06ee045836500be45ec020813b0712166417d80b302fa635c243802902ce05dc0b8826924ce0aa4c6682f1242606ec54942a986ca017c8bd804105f605f4c6b813b0712121c14c93a70fde1fb446688c506d909a6045804705560aa419e84050fb102ce045805f05f605f4c6b836502760e24243802902e2281401d839722f602cc15482f1319a0694134858285530be490982a911264f5a059c05f072e45ec50282fb02fa635c1b2813b0712121c059926707360e621cbc36500be281401d82fb02fa635c09d8389090e1ba42c5856f01662a9c1cd839722d60fbeafd81132c350e6e02f82fb140a0d940bb817105e21b8435498cd1212283434143998cde484a1cbc251053624721c4c05f22fe2b0c93440b386ca017c502803b02760bec0be98d70fc60e24059926924a65cec47f40b384a2474405991c6871345ec8bf80b322e904ee1b28389008204ea1c4c05f05f605f4c6b917b07aa0f3c8b79171070f0134340413b81160e1c09d805f060a633417d802904a20e5c1c48503081208621cbc2890532) (q (ReplayFast.packedGroup 6 0x389c02b803f013e06842268429084e006431485a507fe190c0c980c1051211dc78746438c520a740e2834d0c2a113421384290ebe14ec29c8dc116c664946b54629889a10a42138057074e1d7c29d81cf03b61d5429c841107e617466e08b632a7a31a22e6c0611f91170614e80571d06122c7e7444d8a7614e429f8d8f053a5f2a1cdc4851f390a76185809e83c307843b2839a80c30f2c02bce271e06018404f960507fa102422680572bfa5aec233829d0a5d16ae2e08e828a5f14ec29c8fa11ce2651c7cc429d87d621cc4438e5f0112650c7d74057813e581402b8e711bba3a0c34683db1caa196c73c4057813e14bc14e85f10b8216ac2e5805706ca3e740448fba8b973ab40448e9e8b833f3c0448fa68b5714ec29c868d0c8e3e843f881a7114614c2297c09f0b56119cb0f935d002e14bc7d08ead0d1a3f3a297c467013e120423a852f0b961a74a0785cd098617041e996070d1a37f22e6cf9d0d1a3f022e5cf990d1a3ed22e0cf930d1a3e0a297c09f1bc23a9c75183d30d3a503c2618e9a889b027cb028fc91d023e947ea80890d1a119cb0f8eb0853b027cb0283db1bba0ff42f840619e060ff47818e27053a3c3c04f96051cbe027c29f844d08ce125c0448faf32862214438936332ae3f3c777868700c1113604f96052c3e10242978f28853b3c0c204809f1e0658140e28e270b8239c47d08fa71e9a069c226829d113a131444082bf094a587c24b8f988b83027c78196051c4e17047e78e7d1eae00ec0d2829d08ed170604f8f032c0a389c1f5887311421704741844d1cc9170671383eb10ee1ef4781803b034e0224b1d84672c3e2422297c09f0a7e14ec29c93630d1a21cc72a8ead1142069c044853308ce1c641cb439b8ec60e6a252c475328512662cf868b080f101c2f64209832608240df447787d61ed4b1d444d8a7614e40d587290a650c1e188809e82f31a5c08d844c82d314ec29c848b0086164cc68409f813e05e4725809f02f20c1c70a856f1ca205a4797848d327e0ff471e430782f2027c1838e410ade394479796ad1c950c1e1838169013e15bc0bc8e511e5e0ff4725993f1c790c1e0b48499013e05e479784771c320c1c6ec8e4b08fe05cc7224477ac3e05a2183c09f02f205a424c877b1c9a15bc72883fd1c7a0fa4caa887682f3102c0b4c09f0ade3cbc0b4817908ee38d47bd8f75091a39a41838e97094a1fa49d48642894b2174200848987d23d9a23bc17902d215bc797848908ee17043148fcf1f5e0c1c75684a50fd221741e683e91f1a003c7d044a5a7520c0c7ab417982f205a401c865f094a15bc200852f1f9e07947d0452f9e5e165c1d48857114215bc29d85390b9614bc39383031eb912960bc81690072197c00d856f1e5e14ec29c85cd094a0f5c1e6885d11021744ca784010cce4e0c7d386551f9e3ed442d885732ae15fc3f988a11de63b5c29881a114ee3acc12785fe894b05e40b480391e5e165c25245d18ade3cbc7c685cb1f2517362b78f2f1cfa172c7414179813e15bc7978e351ef617347ba4169813e15bc79781691c6a3dec7ba81790b9b64fc0f9c4011ecd05e60b48df71eea3cbc23f848d329a3dba0b4cf2f02d212242e085cd0c5105a62e8856f02d23f3c0f98e7d060e3ab4022817883e715bc7e7804302f3079435441698ba215bc79786ab0086172c706804702d23f041e486811f2505a62b78f2f0086172c00d81691faa198476b8047025a05e47c986830f421bba0bcc01b003214ec29c99832d2201a4b1f84ad142665820b4c0471e5e010c2e580190ade0f541e58fc11f2601a40b48179088607cc01746ab8d561ac4ca483071cbd1ac62b78f2f008a172c7418e0d02e63f02355c56f0d563a0c0b88e0c8d573cbcca585cb07aa2274022885d07d20f2435586b11bba0c1c6f046b18d623a7ccc18e9a8d630c1c2a38e6c8d573a041838eb08ba33cbc00d809f0ade39447258dd909125ab4ca5865f113a010c02287a110ba38641f48e3d0ba2387434196411c720f54cc18e4c8d5310047d045cb8b2e172a333cf2f0b2e0ea442b88a103ca652c7d78fa11f1a003c7dd465f9e5e165c04f856f1ca2392c2e5c5cb329519562b78f2f1f8239e47ce8043091e0796b8683e8813f3cbc32a85910cce027c01f94690752215c450994b1f5e199c04f8f2f0caa00fc2c883a910ae2284ca5885b0fe6214c3d085eb1f424e1c0f28ead1f76114c1eb8e0688a7151c00d85d11f1a1a0c76741e5801e3e3475683cd0d06381c44c8ece813f199c32a8f2f0d52027c1fe8fa1329622943e881e51e5e195433386a9013e0ff47d0994b1146238c45088c70e461aac73884990ef6587c32f8fa51d3e3e7414d892d08a51aae35486670caa3cbc3558f99329e221444f994b1f411aae1fe809f9e5e195435586a91ece199c32a856f1e5e14fc29e8f750e46652c45088c72cde3b8404f85d706560fcc6c6844f1b0d027e04f83f30c2314fc29c8b17089e360a04fc09f0c2215bc29d853d0a72516c6cf8db31b8a50d4ab646ab9ed65ab47ba46a98cce3cbc32a853f26c621cc450994b0d1a017c756468d8a7e4d8cb3a88768d0714fc29e97a48ccf199c78f466b8a7614e433583f31b8519ae29f85391b29199e2338f2f0caa164429f8723091211cc246866b0cbe3dacb0f83fd1d46199c7cc466b88fe) (ReplayFast.packedGroup 6 0x2261eb805782f23c0a004c40b1ec500060008179007e015c7b7800910de1e9434181371d7d015e01f84010112000402b886110e20f247e083e91f39015e00083cd0d060f2402b40018276027c000849301820e5c38c80890a7614e4048808f1f9e5c940b98ed71d061a0c245821110c5024609d83cd013e000424980c1072e1c64048811d03561a0c430887107d237f47d0817302d239c20d5cde51d9e05cc0b48e568277027c060859f02f2002443787a50d0650dc75f40c182fa03041e583cd1c1503060bc862e811f05e404780891ef5023e1e680891c1900060bc8001007e027c7b583cb1f660224b928fb51d8e1a0c430887107d2023a048c401007d023e2008f98801300fc206840109123dea002c08f012212aa000c03f0816001400080091cd1000606080053286222444187d10f4a1a0c75f853f0a7a04747bc85b900020ee2060c0050012030423a8f748013002400281751edd0026002803f001211a42058f748013001400488830f4a04ea0bcc40b007d04ee01f840b0d063afc01f813787a219846fb4009800a00fc04f853f0a7614f4ca18447088a002c00485630ac20ee4430887107e20304b0281f2818300fc2058e68800b0f2400284711f7600142388479018205e444187a5026d030673e809f05fe3cfa002c00510a61e8444083cd0d06650c09d40058a7614f40608447088a00142af83a88183220c3d283cd0d06030409dc057026f0f2c341809f026e65b4b9281731cad04de34183cd1bca04741e58e0a823b5c9404f40c191061e9434183cd013e0f2c0608e0b2e4a3792060c04311061e94341803f0cc2022447e8ed68113103401f4057807e380c3308eca807f022414e8057007e030473c83d507920f5c7408e6d33063772060c0c1007e047414e80571c4e1d7c29f8425085e04dc104813b03c22f246a681ab1b0904ee14e80c1026e08242178425007e015c713875f0a7e14f45e58d4f0356362a09bc0c1085e109409b803f0112015c713875f0a7e14ec2eb8d511b2204ec0d5c1a5034e523c1ea8fba8277047402b8e2727ea215c450853b0a7214c453c8eee826f022409b83ff007e015c7e083d51fa904de01f808900ae0ffc0e18fc0807f04740448e2700ae14ec29c8f1f007e04dc0d38531113a22844408857094a4fd41ff80891f26003c7da4137853a015c04f8e6d027637741ec8e8100c3167ca35403f9c4e015c044829d013e018401f8e8107fe3a0c9fa81cf10a500fe7138057007e14fc29d853d0a72069c298889d114a22843d087d110ae5cdc2ad83b9001204da09dc0c10aaa022404f841d00d25d1cb65939907861104276995f0e161b4208ec057023a04ec24584791f763ebc0d58f8d0b9a015c09d848b023a3eec23c8faf03563e3404f869d0182119c0448e27072e003423585c103b621943f993871d5a0f3418682fd1c0e26240258d5b06c5076e04f86832e4a3b3a09dc11d053a015c04f8e7d1cf211c473a81ab1cda0184740813b113a073e3d086832e4a395a0d5c00f011104ee04f829d00ae39f423383a70a7614e41cb87190a6606ac29a95e6823b0a7409d805681130a7402b811d011204ee242847d1cf90226713813b07d62174429886f0f4a047414e805704d60f241eb80891caa39b42a38ddc811302242e584530be104ee08e84d7053a015c713853b0a723e8473881cf034e14c4450885704d60f241eb8e9f1f06151c2f8411d853a389c02b809f0a7614e408e8fa11ce23e740d3848b0a5e14c4450885707424fd47d28fa70d0e11ac1bc411d853a389c02b803f07d621cc45081db027607942d5811d00ae389c2f5858d053a3f243018e80827703042ab829d00ae027c233823f1cfa11c473a839b1d020f646ee83cb027639b21cdc057074e0e6c04f423f88ce015c1d3809f091611e47d7823f1f920e6e1cb846b082108fe060855700ae027c1ec8e0707963e3409dc4c32d96108409d41db853a015c7138fbb1cf2122c30141d588f2650a0e7c29d00ae0e6c73840c18a7614e4060853f1b1e1d7c0e781db0eaa10a421385d0818303042198671089a0a7402b8e270a7e14ec29e8539084e2f3c5a880ad195618f423b823f03aa4fd45e888530ac622042228e75034e3eba0eac23f0a7e14e422680c1084e2f3c713843316a202b40d5829d00ae0e9c04f86ad0eb607540e787552bce12846cb94d90a5a11e47d744a18a7e14e41ba8caa847f015c1d380c10a7e109c29c844d179e389c2198b51015a32ac31e841103560a7430895e71aa608fc1ba8d96847f14fc29c844d179e06ac02b809f0d5a1d6c0ea81cf0eaa5364242866b12c2345a060c057074e027c11f82890c5252a41f98429082200642d28509018255c428881eb1d2a1a7433284230942160422796948b030a243ad81d50a7a14e469d8cc116ba36e42c0956919f112862d2873b0c6212842c24629847e1134713853f0a722f3c056801b16a108fe00d823e83570a7471381a5035639f211fc44d00ae0e9c3af853f0a7208fc6558cd119422c84a5483f3176a104430a992488ef0a7423b8e26847f08fc1f9843688ef3a0c0d38fce847f113402b83a7013e1ab43ad87550a72104433f86150c8a351c23b86291b9a35cc11f872c8c531d7ca6e809f0d5a1d7c3ad87550a7235dc39693ed120511de3af853915fe2fb4c928bc0889b))))) (q (q (q (ReplayFast.packedGroup 6 0x5aba03cc07901a2327a266c6352139131e049981489771efc3a994aa829b1b340a6837705f11296ad38071139d128e8b78fff07b245ea157c38300da0abc8be8dd524690abe2508dd511ae48ac1579094894341ec8b9916f150a4fd2244c3f50845120634e895c88fb00ec83d4477803a004c459801b2efa101223ac78f0f16328a238c78932e242fa154c2a924451176249845c81ff03fc2758a2088d343ec46e915088bb52441cb98b307f617ba229d4910b8a170c4ff816f2a9111362e284c6888f21d41d28bc085570aac21b4445808a37c218fc04300825dca16dc20d13cd092e102814513cd06fe0ad84ef2a3d008e02f840908160c7c15f85a10d0a1a2c20382b9067217b43b683fd004666d412580152cd64d7424885130b162022011c40908160c7c15f85a10d0a1a2c20382b906720d34144935f00463f74ccb943728da17b43b6842f14e210cc26b83fd05b607ac0f181bf088a005c1d6954908c60fec2e78447089a27cc2bb83471bf111365218027091a3812223c93d153601f45218e051ffe40acb339020888b1684342943705b607c40f5840908160c7c15f935d12fe12444c7431fb32e64d42d094370d0a1a2c203935f0812102c0dd831f12e60ce4073431fa6be102c20481bb00463f742d085ed0b6650dc33883fd063e59ac9ae8467092213349a4876917c647b45df431f8b4250dcccb893b28da17b4342868b080e1db421784270866005c1d6981309ea5524231831f09460fec4fd4441860a10a615f81ba847f05f411f4421ac0217fa11fc637047d0ffeb5c82f887e3007ca0743eb883e59621f4c4fd0aa503fe07f8a5e87935fd458e439b88160e6c2f7868726a22ee40dd439b8bde102c343805f057d0c06363974f17f907d663285fc80d71d2c3c3400f8cc61a1c0b8863711a2003c144806b060207d44a4804705e20c14b5985192e2e0f241cd8a54879348d487e920922de19bc84a439b879243fc9208ab7241507d6219829080d7003c33186870dc6012e023804b057d003eccb99350cc6234444d82e50d16003c02f81770c6e05c4343843300325acc37382db27ce0e6cc9b830f03ea56945228909072e119c5188a2f13aa297a007c05f0cc6234431b81710c4e1a1c219801911b21a2c172889b326a17b4007858700d655e43b6894b117e10bcb8b83d7145e457c50b43d7864603045638a5d14b64d1c40e83a880d7198c468940d330601ac28c4383a2fe375491b438187060dfc1c08d048797017cc1e43c38f5a02ca1dcc01b16b50e6e9f38687117e64d4386836b06f227421b1cbbb06c638021bcc00f0932171c386993686c723443d142c7828665d212bc19303ed04eeaab813a81eb034c11b95c3105e20b43e28801102e03d412b828d058d0c9600d8019156217144b6431b8f3253ca18ad8d531590c4645488af1066057c19781d301f90c3603380b2860f0f3487f42ff94ba5e9c36042fd86365eda14ed3a111ad0a4e3c7858e84df1e340db42678e2e43f4240922e8247048c488423f8fca428210ed0a107b63f7a109c4db21410846bec86f2835b49ac14791f8804306b42b1802084133ffc8be917f007224cc9c681b883e70f348ca41e58fde158c3d44037806e62320edc09f00d9075691682c322e9073e18a877316ce147c5b541c3a332463c1e6900a8373165cc6241b5812656120d5cd6509d635a209fc43300321972092c5950226169a058c73f22dd027e870910b053243ea048c01b01ca024417b97db132e050c10281ab0d9a0ddc04f98f5001a1c640d081c30f2e509c45e813f088628cc0da94052c125c9c2b885e90ff2507ccba80b109ae073c0dc90e122f245cc8bd847509f204946d185e11b4106e60dc81db05320aa4885982b03a9076e91190fb04aa075608a8956837308640dc8778839f45d490e9255248600dc14c96428387024417b97db132e050c10281ab0d9a0ddc04f98f503420da4a9d88bd097627e40dad33d036a070c8ba921d24aa483413791ee83874cf40ea81c321c245b48b181cf22d507568859225242a47dc0e7c475064a324a0e1c595037243e487d826f21e506e608a85a6836b45e4928926323e64884133921083570ddcc8f409fb1ea024418885ad013d0316062829280030004b8841798002148a0b4c0012bdd04ee00087de826f00044604127800222ea08ed38f0ab9030606089cb22dd0306022804121f9027e1bb81c48123006c07290c2811f37d4565990281131a84534405180362c8201fc1a90b4d003e2cf84410b0900260da81b88003022478c8001011e027c2cf85c50bce003c00084330032023c2e2809f0b3e00fc29f853b0a72100421784270e66363a000c001007e0144004800100a203047c840578926084a028c05100ad003e04f869d0926130c109800f08ba007c093948b13fe0f12028c091011204dc04f853f0a7a0c2c0608fc91d02122c0288fb30926130c1098d7f024e108422a405180a23ac40ea888710ae0872060c3d90123014404f853b0a7203040488de10616381c6ee848b04d6215c450853103520c146f940c1818205f4060803f013e1a246fb4051823a03040288f02826f0f647df411d807e103401f8f29060e100472f8f0f008607942458f1e80a3027c01f805106c90306044803f08163dba044c091011237aa048c08f073200fa047c0011e11) (ReplayFast.packedGroup 6 0x57a444488a50bf614c4224850682a30b840a8972082c313a40a184d7040a01dc00d957d04b203d49da800d03421e3c0b099c316aa2aa45568d191a66179433e8079069e51bc0fb81d303ae033c42483770daa1ffc87d82e104ba0104b4641618f1e006c10281432afa0a4403b800d08a20bbc0a68161060231d458889c118622874a4e880f108a074c0698c4f10660cbc60c825f15f905860a6878f04b255f403b80190bca07dc4ac8b3712022cf45b586d9143a1bec424884530be1ffc476883305c20b8c12e825b0dda089411186ad05f20584132832f0302101419341f78f1e07fc33e880f2d3e03340e98849109a211442581f70ffe1f1441988d50326097407c829b051a0a5c33c834b1a86109c698434b865e535c37d8dc481eb0034102801b18ca0e8c1a580f50bca138c1bc8d651a76212442688450cfa0d3c3ff87c51066033412e80f903ee0a340c994d71b6503d60068dbb1aea348c6a281ff01ea0d3c67e838b1092213441587c52b8603f411a83d7819a53ea1d1c1a309be13ac0d58d1f1a7a06e45af93af069e176c42680cd03a6075c45881f70daa064c16f8db5029a36fa0a5c4d702860034102801b0032052a1bcc4e31aca07fcb4f414babbe05fc0a581a286972da42718b5c859f059c22580b300be18dc2f7868713b5095e26b8143001a081400d8a172f9e114412593b5052255f4177814d001a285cbe7824b00ee056c102801b04ae014466a8ca1192a52741a583530df6074c06a80d3108a32ac640883327ba2bf212bc42d09d632945928cdb1476554c64f851d019a095c66642b597d6179407042a382860e9c0be808084131fe405941b9840608045a641ad89ee06ba01cc79514a500863cb82b4801317bc0038305004605f426b800900420de480e402182fa017c33886870012008401c84d7035a0de481641adaf2206b40dc8855118a24cc0ba910a835b05d48834021841245e2004c023000e64d40be8009035a271c151805f000e10cc0118687004248c40be8009035a0b3c3b5438f891e0f5a167cfb12faa45e452182c28043001cc9a817d004600240d689c70d0e10cc02f82a3326e0ccc010916f2412297491b923514061a4c7d8842121f90086003817d004600240d69935138e0a8c28c86870ce2017c01c95a70042081a151c2cf08a900e601c80451ffd06b6343805f0682189206ec1ad22fd002602f80dd0d0e001c9a4817d00460a8c312844d0b8a0022151c687269210cc06d8427281a189206ec007326a271cbe08454800f017cc9a817d0bde008c343800707460a8c38d867109ae03741b88fff20564074816901b1c661c943f688c50c4617742fc9021133a405a06ec43308561d2c04a806b190a336c5938ca701ba0e3a1d1c0070bde1a1c011805f326a05f426b830b0852540499e80e706f31d841b840e79ffe4074813837d1fd9001e2f799970d0e1a2c0118685000e017cc9a817d09ae0e8c2cf830b093252441bc943701ce19a445e87150b8a10bc1f3895f06e2409a1d1c5ef0d0e008c219805f02fa1d84213986907460f9ead389cf0532349a1d1c0950e9601ac6588cd519b62c9c1c2c0d5040216da1b8c43317a601f45f5436f8606261a192c4ef064907b624881ec86ab12742294037808a00da1a8c1df0da505763198612805700ac0ae43438ad611620f0c4ed03c10cee00d8018811718c404542d786760d1a11cc3a3184907be33182d6829f1bd40a74123824624620b0c01b0a8103ce62280f318e600345c381fb02c231dc3c9823903de4d3a11cc0f318e608e40068b87188a0d6c1a88c0d2b9630d211cc16101e631cc00684fc83df31140b08c770f2603cc6398431084a2c54a738c5282c303cc0b0414586e2545c0e984b5115503ce0a2854901e624a463d8b8703de3112079c549188a03cc1aa8c0d028a0dbc11c971f0686244a11cc23901e60d54606801b0a9231dc58a836f028a2e1c4dd89b7183a1b6ca2c86450a520d0c33f95d70e963174200849b07cd0d560798549047231dc0a28b8706aa0d0c33f94a907ca314c27c835d815a524ca3c954a86ab05145c38993188903ce0a28b8701e631742948c35047231dc00d8b1528b222d4427854d188903ce0a28b87186a2b5c6068355188a13e42a48239028a5254bbb83430e1603cc1f985330a2103ce079880c847305145c38549137210cc3cb8b15047218ec6228795070a0d7461a835114325644284884d068622c4385949b061e022463295c486bb0d7411c43858a92670c11c8c45028a2e1c62e835d288630d21aec3750c761c3451c423988662c540a28b87181a02b411c8c6d070a311211cc433162a05145c38c0d015a109c629954b02be212c31c87970e161d241a695911889051611c814518ed08e662282030a4630342a4801b162a024463d835d0c3a14bcbbb82392ace56b46298c5d18da0fcc2898533889e3192297c523181a064461a819306ae56b46364523819231140488c7b09b6152462e85270a110516291852f0866051458a452f812231ec62e85270a92142462245238c7a03241e54161885e31ca0a2c523040a051460684d7188a5ddc0b0834d284630d2291cc4513721a6403b8795101e109c6294509922631ca27ecc7b170e13f400d8c77188a0d7c58a9329084a314a27ecc7b188a2e1c639934109f3006c58a44db86e6)) (q (ReplayFast.packedGroup 6 0x149465180d90f1211c453586ad025a12ba090c08b01fb334466b8ca308ea132400684c519b25cbc42388e100362c8c0fc852d01b21acc397875709d25a82045c08b015732e407a84c50a5202aa07ac0910169022e05a8091098a03f427780b501ea332c0c38121095e04b4045863f0e960d3477b87d5108e5644651408b89de056c04584d3016a152400d8b2313c6049c16c8436824f278c2b886310fba1d2c3c0834d14d6328a090c6cd0169022e05a89e30eca1db43ba86e50116622a07ac4ef13c603d207ec4ef016a278c04884c50a3e332c07ad7c50d425dfc37286c2816b3364055852b0a4e14742628cb90302332a055cca3014f32fc2758cd680f7371c129407980f201ec0538c3f18d62c3c1af842526523132053c1e1187a2c346318a4126521094625407b96fe07845c0407998de0784633404f8d2a1eac16540458d2216443b893910cae230c09388810dba112201cc01b02da058c027401180de02ca000c00d003600440008beb056a00e40228b21164a27dc58d40458222334c2598c8a80732c7464385b5194900060a182052afa0044006801b007200043c7804500f22124476811116222cdc2f2831880f34ebc1c6834f167901160008039002207fcb4f884510662124476882b111e04443c78143001a01e402286d9087a0c6415086ad0bb2183c4d6834f02a201ec03b83d329d631841258c592fc231d41bb899705f2602c634407b8db207fcb4f884d0f8a2124415867d10a203e40eb80cf01560904190404583fe5a7c4228833109a1f1442487ff02223424614834f0bca01f4150867d04ba03e43ab94ae800300e4008801b00020114611807d1669011600d800d02861b640228b0916922cec4a185e500f61e34bc480b50396072447988e911d622c441388331022152c0a883212e42093c171809112022d3c60a86fb2f960cbc05182650c3e0a7a022c6d900ee003403e8c410f1a5714c238201115a0f4c447820b049630ec8278091188d000601c801100be050c0068205003601146208b491a1e179436c800104b6200c3fe88010f8a209c47880f930e21bc410880a305be1ab41bb98511419000601c800d008a343c36c8c410bca34a400d8b490022050c1028235046e338c00082e102a204dc16a81210299000600680451a1e310411b8ce3046a29bc5398d2900362d2400080f5014e025c14299350165029e11a8161047a08d401c85e50296004407e86d900be050c00681a1031617cc3038eed0fce06243e880a7025e08441bb84688317017c00d82851386096422a8574829b00440a6412185e204842bc871c81eb00340228d0f188208dc671823500721794694801b169200440a182050d1e0b8c07a8121029b05340b0d3750bdd0536941817d206503d607780f4800300340228d0f188208dc671823500362d2401c85e50296004407e8d2902862bf416a800101eb03d46a9414b8156088c07c8a5904b904de41788270f8a23a407c821101460ddc6ef40fd8bca089412e88031002210c47897b90b2e1bc207ac0d505c61bfc07a813701f203f405181cb1bbe5c841a68828826f1f043df87ff10660974196828b066103d60e881c92e4259cca0c4001801a011411a8d0f188208dc6718afd1aa600e436c85e514e634a41c0801101ea06240c58eed1ad61c0c32989972fb2000207ac00d008a31046878d29003600e42f280110db22d2405380910421029e47988f511da210c3e2880507c203e412e80a7052e10ec3818136808b00e4008801b0f1a03d45848b3b166a250c2f286d92eb602d4bc48b2911e623a447a81cb0392210c4138833100a5c8419097b907c2054412e82e3046a08f42cd8045076609945cb8b41076a2d140ad814b05aa050c00d81eb117a225c1a69513169d052e1d38011028608140d08543050a16ecc9a87c9025e0a8c89440f58f1a0804300810101ea1bac68584271a2103d66218427187100e6008800d003603cc0a58d75169a01f407a815f115e5714048803881eb35d45a681b900be03e4a0c80a301ea355a0a5c0f3029601f40888b68829703cc02f811116d235140ff834f071621343e280f90c2e028c6ca80f581ca109c2f780df2e7500460a182050036095c0a5807702ce0a44abe825901ea004427284eb0372058469b8d2d08a24ebc177884d029a06044588d4b2b9234fa0b0c01b037208140a1957d052201dc26b81611ac22d3422882ef029a35f41ab86fb030235bcae495ad115e0c440af829501f105860a18205276a006cabe8291122605845ac845105de05345b7851d16ca06060c981be82c34ebc42687c501e6006c12c8205028655f403b85db0af603e405181c5060a0f5c0c682cf074e457a008c14309ae081403b801b2afa096407a93b5001a00440798b691aea35140ff834f071621343e2861710a23654ab98cfc8023050c26b820500ee006cabe825901ea4ed42588381052200342748161188235746948d0f0bca1144177814d2fb235dc0088181031606fc6b540118df60d5c36c800d14de29cc6ae801b16920684008825d10061ff43e2883302d203e419795050c92028c12f8ce305ba07aca5840118df60d5c09b87ff0022096a09bc7c1106e52b407c40118476088c11286fb06ae1b6441588ed0dda1abc0a88265065e20e441988350f8a21ac47d813701f2029c14d80111dda) (q (ReplayFast.packedGroup 6 0x32e208cc56f3365045e30b84251b09042615682b3054e17bc338840b06061c6c14497d5018201b41c18109045e5e443f692310a1a48d2084c28922fa458c5e6916e81fb083427895de81cb017c6ed40b9b222068a02bc71704ce48c2005c59b05364e1c2d387f100161eeca90400780861f440998217090a001c907817d0fa204cc2478043042e001c90b812f021e11e424280b9250240c493f8057079a49ea003c2f70fa204cc003817d01c9001e3f987d102660bcc0728479091e119c1d380071c66469c23084c30b5d001e3e8813305e6123c8bf87f30fa204cc072848f18420a242df82f1000d039609683148173122c09940458802108a015c02b18b601145c2800d18e202e4635851b00362c4c1008c4301ca31e407987c309ce1acc45688ed087a30aa072c04501f902e60228b85032667141a68c430056316c0228b85001a31c40488c790a4e554a022c02b18b6011463180f309ba02e461980e5021231c2072c0f318861e3c0d080b9313230cc0228c630dae00ac62d84dd00362c4c0fc934f2ffa39244268c790d5a21ac07284bd18d5039600d80e5065502e605c8c79008a318c07986d70056316c26e97fd188502e60d0801b16261c341b58c43022e31c43cc80b9011209e41ad998b212502e608b8c711886011463180f30dae00ac62d84dd00362c4c0fc96a10d5a191405c41178056316c0228c6301e613742a4852903b90426a218c42808b03cc00d8b1303f2310c0228c790056316c29686b306be293c3ab84e91c9101162648c710056316c02284e701e501166218c710056316c2949447116a213c00d8b1303f221a2015c02b18e203cc2758109008a31e4621835f005631c4295942e821303cc0228c79005631c400d8b1302120224621888d109a22c427595c6821303fc5c240798a560512022c02b01e631c4275802b18e22b5c62180892eee0244c00402b957e310c00d8b130056109462880d518f226d40ff800d170a149403c80f3023230aa015c04500362c4c2128c5101aa00345c28c4328e62afc3c0802b12f2022207fc0c909b5011600d8c431626306c06984f30ec203cc92c926107b619f2015c289188631e41af878908ce0dfc00d8b1303f226c40848c6b030e1be401585152aa206c43e98895297a61942128c5101aa011408b813a8057028c2128c5101fe318c276842528e657943b2876700e60d0401586a72dc62c2c1d6841081ff12c407f410983c210946318c5101ff107c1da84f301e6138c97c40fd81222e12075c63911c9039e9e182bd0595036615b8074817f017c05f8175017e05f4343807100ea0afc20582b704e2018406c8401018e039c9ba897f03d603ac09482f881d74fbc28984ad09f62a5c1b6918281cf01d434382b704e20ffca1b40d980ea1a1ccf540bf8d0e01d415f80c900ea01840388687057e0adc20580bf095e003c138842730d25c5c06c40bf801e01d434382b704e20afc20580710cc6189c03082890286109cc34915f086602fc26980d90996253c2378d4704021af206cca97057502fe0d1824880e301d431e806105ee167c331862700ea50dc9ba805f061607ac07582bf11363804531812b018e25fa030c05f00ea665cc9a863b0ce20afc15b80d9017e031c205817d0b3e0c2c0308499286e1c34b2c82c1029e043c38c828901ce00dc0388dd51c661fb4462855d1242122c3bb40719406089c03887e923b21fd496740e781ce280c8ad918f230a0474b5a40e781ce070c07e85931fd61cfc80040fd83860f342c991810e7e4392073c1f3200d036603a9997326a1e5c31d809108660afc15b80bf0b3e524409f8407286e0fec38681091c02596203ac433003219c402f80070d0e00c421780750e321e5c34280d922ee49741b8855d204a232c31b87f31c6648ba06cd9352f9e056c260859f0e9501d6217800100be001c343803100ea036490f842701ce406c26783d128da486a073c6372eb22a7206cc4c5086611ec51080ff08660f241b88bf3155e2e3c53a40c58aa2561203ac007001e198c70087f906c6153a018c909267a0a24c9a95010012003c205842730d20f9a010c02105ee00c4073838901e6036421980190d5a52441cb85c508ce076c0cd81a901fa509c45e8075018903f65788b79068a6162010c0d9086619c42cf80310e3202443cb87492a760da4a4894370e1a1c2c2e282f70616017c01080fd021305dc12c8291033e042207ec4a501cf039c28b40218512008499e40e784da280c52180e72782044c39f837d0b2645f207ac05f01ea0afc18581ba81eb1e5c2cf8737080d036601883050616017c214403180621a1c06c4031881200c407a80d9860a0bdc02f84090616036207ad93508d6167206cd2612466488c90991090a061d1205acab504fd02ae2ca98b6814f0efc1e0857307e1022e37d846c8113006c591808b0112330c6518cd72f9a1b5c1508c0a81170224661808b02aa3232045c01b1646022c55f8cd919ae1e0c00680d91946648c424888f0112330c21294c51959022e6518cd10112330c66b84e102210226044814901150226044808b997202ac07e40898112003407a8cd08113328c26280b5157e3344053808b13c6147c66583ab01125f1205ac08b016a3344af2838705b5022e00d8b230116334400684f1098a07e40908cb9157e078466c8ccb030e) (ReplayFast.packedGroup 6 0x19fc27785fd0652004c06383c106f609d2194c019092a1154a3b892b13c10c9e03e81ce864b0d1c50343218a1611520b1d22f02c6048218fc11119d20a4a18ec0d32e6612ec2c742938146006414998210b1d0c661ed83cf20a10bee200867e85a3417c1e8932a830b18dc1e1406d8e461234036412f825e17bc995418389e253ca027c0d3030a060c027423185a206c4c0240e78f26039a0f1c4ff05f50016023800482db08c40b641bf86b206fa037c1e300dd0c4638881b4860f15bc64b42b18ade1b820a1c615056100e60a1803885f715bca2942ef8ade63e20e2c1c505f509be275826e83b315bc0ec41e5854e0bba036c595270e0794a5a403da21a41ac8709107220615f401e85990d2208bc03687ef0812233447b910a85e703cc6118297300e311a111c41f1569000611180c90001088e2b783cb0001016e63a82231a4a365c02d8cfe841731a410586171b1d0b1e38882c6856b051c02c4117856a21d408b82f285d73fb418390fc84f3259c6414105933a0412025c04b0cb109962b7860484b315bc07a8974847b017c0eb406387fa1fec189402982ce05dc014831d00c60cdc2a24217a20e143c84f41fb842209641a681fb2eca088a0fdc31111ea236c13282590422003448281fb041a0d34217823d0652177c33d831509ae13a410b82790772056c1758149073a05fca0f9573050d0c563279876862309641a6884f042260e4ac881fb04460034482411783fe0902073c65101cd00de2228037022d0c2637483db20c5071e2b78875285e1b2c6238b79038e30b2180cde71bb607ce3918cb48037006c0f940b7867602da0e1c01b038506c600d81b08253006c0944137803604da0dcc01b0371031600d80c485ff006c26342f38036111a155c01b0555073e00d81ce836b006c0da42ef803618aa174c33b08b50b8e00d858285c3006c37e42df80366052031c01b00c50b7619d891a85b70cec4b642d9803632ca16ac01b15e10b3e00d8bd281b7006c06d42c58036253a050c33b01410af600d893c85770cec4de42b580360e92159c01b081d0ab619d8ab08547006cac240cb8036032a078c01b01e100be19d802e853f006c583429780362c2214ac01b16390a4600d8b3a851b0cec2c2428b80362bd2143c01b16650a1600d8b2e84f3006c5a9427180362caa136c01b168109ae00d8b4284cf006c5a5426580362ce212cc01b16dd095e00d8b348497006c57c424180362bfa11ec01b16d908ee00d8b30846f006c5a2422780362d22112c01b1699088e00d8b6a842f006c5b0421180362d3a105c01b16c5076e00d8b46817315bc8be92350172498a0ead0f321c2442c147806c835331345bd8c550d3e30e20cdd6090c1627e20aaca2d19a5030e0aa8c6f058a31a205cc26b10b61f442b780b905e2105c90a40b98ade02e4935826b10b61f4491281a932a102e6135885b0fa2166c6ea805f0ade0c1417b81db01720a64061873e8173105c90340b1811e02e40cd838903aa06a408a97bd0161010e02181310f9a215c1d088fd24cd001600d80050195026e2b883c50911018603e82fc803315bc00c93a301ea63e200cc797086600643628061013507de2b795dc83e72a642c141dda4ce49a4391926083af15bc4d741d3950e625a082c67f020a275caa041d18f2e19da0e5c2892692297452d9347071e0a120e4cbff2a4630220e1cb092aa62c420e0c637130106fe37d82e8837719349dd41b1aae610da0cad2b930320f64ce840ab8b3202aa0c5c34d3091062601095c0830f02445e241818012017c17f416d8c8262220b1c305062905860598009313d02dec9a946d016d055627b983f058a147c5c44083948e020a0a8d5732a9d053e2ef85e301e501be0f5849500dd0536a49887d28b1052e3fb857128b505162b78be8827f29b49ae413b832a452a09bc291081e09640cf412d806e08ba073c0d30e9a163c0738844824b1b64096407180e217ba05cd0e1147e43f2038c02106160bdc182805f00e215bc018921f24b2483c92e9177220a06a409240718b3e01841cb9935064a50dc010812f026e0c2c17b830500be006c2b78c6501b201d4cd78071050e65cc4c58a430c6e0a4405c4137840a018418583050042167cce29427117a4fcc0c985ed072e18dc46c84a6825f1e6ca79412d8c125a9cb4f412bb1624382094c1ff03f62c02093c0d5036d045e18f90e28043045c0be859f0baa17bca1b856f06160c1402f8031004103662b780d8822f0d941aa801708b903d607a8117001103d607a840b012210cc093811701b6109c1db406189321cdc0304127812210cc062811786ea0182081c6a32f9903d607a81030d0e017cc2d80750606045c9d14121ab5e28ba08bd7170e1612bc21781d92692285c51740f58d0e03d2081c3090f2e1684203870d177664d4081858b326d040e02f86870f2e1684203816f28da0ff43a5870d0eda0dd44eb93490e9e1d4205dcd5f1a3636b4015801b16ae02ec3758da6817702ec5eb802b020621343e2801b022e2d5a08ec4df2b8902ee6af800d1b4e1e540a1820500362d5c048811d017636846c281932f9603540e080a3069a538a05dc0911b5e00346d387950286081400d8b57152204746d094a903265f2c69a81c1014602ec26c835329ca03bc0c6411d9b5e006c5ab82012b9222d442783911a92)))) (q (q (ReplayFast.packedGroup 6 0x7dcab6814908ce0ff421380690002017c21780190ade135c24880130bfa1f5c00a988f01c20a6c10d40138012052400783ad00322eec02f856f08520bc4248801302f628dc4be800128ee021c00ac00f00122eec17783fd092214440008a3712fa0a2400c805f0ade0524233842f042e00f4061850f032d004e0f5815700dd0026034800f00be00642b780130cc64dd470081eb03e204f4004801f002a0eb4248897f131e10a200fc01326ea04f402f80190ade1102004c05f003215bcc2d80093345005602f80190ade005448482bf0051005600980690cc6380426b800100be10bc00c856f002a03cc1a383950ed649945f586b306ce00c463a4015802601a433180231c01004e007805f085e00642b7801f0026005400b8147075a0ebc04184f502d60094177842701e210a422a834d060a0bc4bf980b30002017c21780190ade016c028870501c50096000800f00be00642b79935332e01c41cd80b72a9e118c141807513f5007e0138025003e020c01180b9001e0d94000842f05de109c1fe82dd2fe607d427780508047003c01180b2810701a4007805f085e00642b78083326a1a6ca3685c32a9e0a0c9a4874f313e2faa013c00f0116109c01780bf0106584c233807107360bc40348bb929964fcc02f80191fba64d4a3685a105b6665c217856f0ce207d41fe84a91c0a009c28b8a43014211940898105026a0a243e587cd118a1fbc49988d722f902fe034805f085e00642b784d702d605ec2a18119269205845f5408b8002003c02f842f003215bc045817506ca02e417780b3084e0ff40fa97f3085213bc1a680510cfe016a05cc023001d022e0ac801d00d2003c041869b1772532c0e0408380d20004007805f085e00642b782ef03ee02cc21383fd01e607d416984b127ee670c24b830705ae0c249304069801e10bc43d87ad02fa1e8c31b8069009a25fc0fb80b3084e55e40fa40758ade0742001c67102864e44461885d035e64f400180190ce24e442fb88c7177e233483e908321020d24834405b868e022a02cd013010501461b6811701e6670c27d8c910d66016c17980d88053109c21780b90002131402880bf194a0554489400f80b2017c217842701d603d4c9a807100ea00241a682f106065c5c007827700a202fc48f400f801201d421380190ade05140c0800f005103d6217805900be00642b799310ff202cc05c89092e76297418183d507b2058c0be86c081d7016408480f50f2e0994217801903ee02cc07583c701720dac14081448213198c12c4087810e0dea070c117098a038416785e5017e01f47f28ca10316322a02cc00100b200640ec8118811703cc0e199c309f6324430789390d66022c6204059803215bc208818f0606109c084828900be00642b783f707f2553c02c9869024205f40e74121884e61a4007854e80b3017c00c83f70ade0fe4aa78119031e01641ba8303021210bc2d8812709ea068cb8b8120824f0bbc1fc82f100be10bc00c815b068650b40d482b502fa4e2c059812683530ba400f824512fd0166181810900be00642b78233095e0dbc208817d0642115c1fb8059092a553a0c7c01900be614a084c05f0032075a06ccc4119c635d46bb8d6b1a1e354cbec86f90db2156202dc91300b61e241c9884d108e1f14470820b0e562e0c5e786170481031e26b98ca817f13aca9182cf070a326205cc1c901e501460288cab19aa328403e80d52939018603097d280f7094c663807a80c30c6416893008063291c0e34019806205f42058031073200640389930803300c4205842f003215bc0c78171095e018404a8db11b56548c6b140618062198400c82e500020a8c217840b031e05c425784fb021202ca018c42f0002018420581a9084e00c4c34854e806300c40309935036e06a4063840b00be006405f80d9051201c4b8b80370d0a15bc33881d5070613ec05c8aef148607cc50140d980c2102c0d4842701b60eda05fc2a72a0100c60309935036e06a4063840b00e2017c00c856f01b200c405f965910be0bec52a836d1486670a0dbc1a9018e0184205807100be0064051856f085e063c18180d9017e025412f818d07720c746b141a982ea018421380090512102c038805f2faa06a4c3481ce835310bc03080c70032135c55597d90012032415e84270146063418f80d3036e3572063c0610d161a14038805f332e64d406381a903c60364b2c81e705f20cfc18784ef0dcd079e0ba80c683c70c0c2138061018e002414480710816017c2568215039f15bc3388bdd05d6081cad389cf053a24ca0d4c061018e002434581a903c60a9c0f741a980c210bc05f40c780c2102c038915e80c310bc0638061081608242b640c780c2102c000801901e6031cc14812786060c14b8b84af09f5031e213801901460b5452382fb0352035413781ce80c3109c00080190146135c063806101e60b5452397d905f606a409380d5039f0a4c6204061818e017c205840100020064051827509ae065c33f846f058a01846a3419789ae0c9c0e786c906da1b3c17e84ef1a3a0a82063c17509ae102c000811700be006405180c713b2065c1bd82fb04ea0c9c0e786c90d9e0bf42f2984903cd09d66db8194832f0a2402f80370ade19c41828de71bb6623c2e482a50601031e205841909ae109c200840b000200640618347032e) (q (ReplayFast.packedGroup 6 0x11dc0b38177088600bc20580c1081a003c04f916f21fa165404a8dff246e00d41789208813f00ec144805302ee059c011804708ee110c017810f01960684206800f0072017c1d3859301820ea442d88570fa2233409890e1060a4414883910d04c60bc487c4095860a00ea02cc05f0255014e011840b00a6017c011840d15da3372029c023058e0a2417f8013036500ee02f856f12124cf40498039051200ec18882a3008e1004102800d338a22f40c880150d020d8201dc03b00be15bc484840b00a601c40d940538076017c2b78909267a024c01c828900b2014cb8b8095095e1d2c45b84ce812b00e401d805927e66712029c05305be081415d40598072017c01d856f12124cf4049809f001e0a2415181a108160304b8b81330f9a215c47e916f0532486201dc05f0ade4cf4484800f0512102c01d8091036a1d2c01089e10532128a01dc56f00760254009856f00be0164154403b81be017c2b7890900760a2499e840b0126008424982a90e2605f400081070831037e01d805f0ade242420584d70072038401080df05510386bea80951b5604446b1403b80be15bc4848289267a102c0078039001a13cc2788555084a036c0da83c1007600644e797d5012a0a640a1403baa7654d40cd4039851200e408f40358176187425b40238ade017c0118a5d151603f49a395af0906003c01a80e1051200041bd830305e20c8c52d93d7017d008e02f9349006a0384144810900461684000837b0672101a011c00f00be56e407e93472b5e038418182f114b62a9405f96350226008c471803b0f9d042607e805f268e4d24ad7800f006a038414480b7001a0dec19b81090c6e56e4374854501e6256c059410980be003c56380bf01c20c8c07e93470606296c5528fdd27ad00d607080fd00be1c642b7800f2b5e4d1c2c8810914ba04f4374973b0c6e1b0409f80bf006a0c0c52d413f85e2038209ec0e10ade003c07e805f268e164438c811f14b62a9435d82f111c602fc9f48113096e58ac23e411f86060382084c0e10ade003c02f80fd268e56bc2418a8b0b220ea442b88cd0e325c3c17880be81c3017c07040fd80be0c14070c56f121102fe8b5829b2121029e8ba828f23dd01ee212826c80ab016402f8055001a03842b7820d00f627fc18296972446029c0bf93f30ada5e344b882ed1b31029eae08689085101ee13d802500b302fc2f2810880ab0384009813d00b213c40ad805509a21d94a79405980260efc12380a713fe4fbc0ba81b280ab04f407e811f02b613c4039820d001a051cb0f80552c0a0bd409f83030472016403d80bf148e488a03dc14500f5051e09e84f10365051623f8574827b5d342b389ff076205c40be971701c3038409e4143877202ec6b193291b0d04f61dc80bb1ac65b846c34139a8ea005209ac3f3002904a632594b4824f3fb48138fff00da3f7a090d02d1fda4e0c80e411b829e00aa001c0030461018e00180628037000c00d4119800606c2085c003025102ee00180ba8057000c015410980060662044c0030111041e0018402820b000c1f440f580060aaa078c00305c503ae00182e081bf000c06f40e380060982070c003027103660018a888187000c08340bf800610d205ec0032d4502e60018fe0816f000c3ce40a180063552045c00319d5021e00182668107000c5e1407580063442037c0031af101a60018d7280b7000c6b6405180063402020c003047500f60018cfa8063000c5d4402d8006359a014c0031af5009e0018d02804742842b7800f0b12427485284cd090e017c83d804100460fbc84840238046009c02f907b213a4294243856f001e1eb4059839f05e2424a013c2132139009602f917b004a496c013840b214249a42b7800f270e1fbc46682f524c2098c9094027804a496c205856f001e56e48bd90a124d24424b5884870fe22b8c9304025a2f6102c85092690ade003c0ba910900da4982011c21d2139007e02f82b68033062405e401580060c4a007c015205605c40074015802a48d420590a3001e005491a960524d600648be801f24ba4d7c93383d3247e0ff40f692632496495401182f52429008e2399653023600b43f4401f8006005491a83db07a2499c573923e8033003c00a9235093e49741ed83d124ce51b491f401587b2499c009c0030bdd003e001800f0bde499a007c00f0012042a007c05f2216498c20590a3034e10a48be8013001e1234182926a801f0024c47917d0432003c8854013a4c6000c885807124d612342d0800920563fc48e7824f0bfe1fc49f48133034e102c851400fadaa0bc490a4009801205f492e400980060b94004923500be45f42cd910b001e01c400085e924d65e4414480c50395003e1ea92668013442c0c2863724ce05f492e800924d61ba40794009830a18dc02f917d043257f4b5d84671d924952001c0190ade017c001830b0881000e007800917760ff451b897d00d2000402f842f003215bc009801502ea10a4178801f311e17246ed8723124e0db40fd85e509ee01f4b9d800320ad007e009800f00122eec51b897d0ff201a4000842f064900560078009177628dc4be81f70ff201a4000805f085e55e40d19895068e5f4a009c00f00122eec51b897d03ee0bbc3fc80690002017c21781492ada004c9f9979900c2262cc4a80c2802700243fc800f1776) (ReplayFast.packedGroup 6 0x4c04b65905e803b007402d80d9002601bc0068083084a0284043801700fa001401480350176078401684e3076a4174b6592fa806b14b4274812e803b0364009806f000a00a400680830a4a007405d84f309ee021c00b807d025e417c21284e305ca00b4af283872e9a0e642b785712a49007600280290a42119c27b8087002e01f403780d90f061acc274801d005a02e4af186d7097d0076009800509e2417499989ff2bca1094ba64017806a30f401580f301b200746238005188213ac14b96db1822000c5ff97b7115a219c0098015002e0ecc1de83bb083a0f740ae83a702da0a341269572806b03cc06c801d188e0014620829704023fe200ec01d006a30f401580f3084a568461c40358056007414b80f3084a30e4af283b32c1e21e44678314803b310401580f301b213ac14b96db00062ffc1008719020a22bc46a88ab11c21f544548013134661e460286790eba1acc39187251876488c07f836716f20074616401781e600e414b854909d6005c0098c832db622b44548c1110ce225407780030ff603d41f183e500c630fc01a805f0076119c2778334807730ec28d932b2b1e12ac0b98c2d150e641434e97a2806b417401a905e80730a5c2a4807701e6004c06c84eb2db6304407a8063187e15b40ca803589de146c61d403388ce14dc9f740218dae13743d7401f89d6177cbbb8c05069a159200ec8330f225e5437d95cd2c6e05a41ac93e114ca4fe434981ba80331b642f08994800b001400e879902de1914c7f95cb0e021d24384831b0306007c2eb841107d60084c984005803a15bca9a87990e921c240b7833d084a1d2c006818329e600cc06d800507820062019c74b0e6a104404e809902ca071200ec56f003a004c0b787990306558cc98402f800613140618ac8803b1e641ba83050e860c0c02f8abf0006060ca79817d0d4a040c0b0857d1805005e2f2811a800f089403784f7002e35d40038d7d003a2f1403c852b00660b040178d2d27c2097c477814d2afd00ce0038d7d044a01bc00b8d75003a2f14a8b88a9278601e46528ce50ca2034c165825f103e01bc6728651000e35f411280171aea00745e2951711524f0c295815314f629fc03c95870066029445788d50f2257c406982cb0bf2013c30c82cd00ba00d46b09537106600e201ac0071afa089403780171aea00745e29517115e23544548833278614ac03c8791037229fc53d803519ca194406981532b0e545416682cb2be200cc052805d0bf21864027802f007334b423785bd02d100d623380071afa01bc00b8d75003a2f14a8b88ab11c222a4419852b0f220b040178d2d08de4f8431686fb03fa12e4b94861904a21cba017c0071afa005c6ba801d178a14ac112806f295219fc6ab83e5029900760038d7d044a01bc00b8d75003a35842939459115e235401a864f2d2600ba01ac0171aea089403780071afa00746b0852728b222ac4708d57295234b435a802f994a008e064883a803b064c03780171aea1e44112801d1aae532421c844f1ad2047426f88ad111e0234689401d8326005c6ba822500de0074289844f335235a200ec06f0c9e064c0038d7d044a0f94a498879119e5a4c1218ca4800f061c00b8d75044a01bc003948b29720f946ab814d06ba14a46528ad71ac1001e00b822500de35d42b7800706ea63bc56b8d610a525164457815f01e6007403b817101f2036400980a3027500760f481df313a0084072401780de10946ab864f044a00345e281f9002e35f43c280d52a7a03ca00bc0170c8a0dd43804017801a2f1411281f90f3201bc2128d570c9e035465280ad01f61efc43c841b076a060c6b44007994a000e02f82890076008c003801709de13cc2b780152692011c22a802302fa008c00b84f30ade017c00393490512005407797c1326a5cec55080ed01d2003c0018ac7017e0c8c209803914b6119c7ee820f27ae59349a3849d0941000e003805f0046005c279856f2692005427782890006088c0298281003a025c04d4017800e00e402f80170ade296c04a9347091a1daa00bc0bb000e008c01d803900be005c2b7800f14b6186c05f817d060a3f7401a9346802f0bc401d4007805e00540038093004600ec144801701de55cc3368057008a056c2bf84d905b20164389804280b3271c22a404384fa067c22a4017851210340078043002e02ec30e802f0076001c01184d72c220dac07540178046001c14484ef005e005402b95010af2024c04a80390076014c20584ad2952119400b81e480af03bc336841f0089014e111827e808f0d4419b82228087102c01c97d508ce00bc00380930816008c01d80390512023c34e80430986005405a8333066e08b420085690ff65402021c03b000e03dc2008480805f0a24003800d036a008c278803b01ee102c2aa8425082a004cae0400788160a24206802300be276c0038021310a00bc0068046805f103402f840b13b600e40078059005e122c306402f8086017c2068023000e0084c42840b13b6003c05d861d005e135c1448139000a0244075404380be0a242068023000e0084c42840b13b600e4007805908ce124c053811500a6010a003c03905121034007805900be102c4ed80dd2706216c0118013310a001c029c1a1008f0014017c3d93145008e01180390816015c01c805f0076008c0298289008e))) (q (ReplayFast.packedGroup 6 0x17846cd4007800200141858003060601aa000c013000e000c002808900120884059800b08160002003c013000a000c3f0800703fe03cc5fd8001001e02240048221081600dc00686ad060a04944f08673004a05e2006c0050002102c00180890442053c006400b9bce37542f181b32b8215fcc824001800a0004009802e800b0014110800b057e102c0ba801a800b0014008800900160be40388221062e623c2ca89d90166000c3fc87791bb6044c01f400b860600141828003001208844e4800b08160054096400b801608840028003139200247ee822f002b1fc442c812104aa004c006c00303a5002e002800f0046095401040058442006415f80f3000a102c185822102ea000c12484e90029001600c8221057e004417c80710816005c26b801904420afc00882f900e2032420597f701e6001c01580030012278405884930d3a001452382d530c2039c0054005802200144c4800c803300641a6801b000e135c07986df005500662058013069a002411082b904be616cc1e8303060a0d9c7ee80ab000e0064139801d003e009c106842505760eb428080f0804f1fe4031401f801238043b394f302310076009802b0012135c00f84f3084a007200fc00700565ddc3078b831382565200ec055029e077200cc25f00165954001822b0fe21eec3f4885d00561944004958d003221149e182cb059254ac00f80d70f660072012c5f50e3e168a011c0090442049c816402180260092008c01108160bc4110856f05ea10a200fc0d301ae02ba00ecfe907da3f8a006c00716ea291c00698928023004400dc013002f00240d9401189ae15bc11082f70e360bd40048013010257043fc80b30056053c003801101e62a1c26a807e801305c40044015858608840079237073e28c2004c01300120004062802e8013004c0bb80170002000c2b782210432002411487e910ba0054026838707fa102c11f82b3047a1c1400f81ad026d0056000817d0ade01dc00d801500ce239c02586610ff2031c0b1401b800e00ac0028425003608f418280a30712188416a401b800a5c5c257801a802b0b940be8015003a0e64c98401fa202491c036924c803b104c001856f047a05441fa9717055d005e00e8017044215bc01082bf069a08d40b8817d000e000c0c28077047a6484158971714aa007c1c186e9123d0086001808902e205dc0be800700ee0004262810d10921ffc415801d011208d49da9989198a570c647401f84b6437400cc38b2db2042a00bc66100390036101856f0db21594b50400b800e005c00c801f00420a142f18005050e0034212828b001609c2010c001003e005c003879303fe67ec03e80190006008c6408ba7004e063456b8cff2e5e21243ff801f0032005c009802119f9009e0ff8cfd2d3e13a448b4023800e00142128cef17465cbc42487ff084a007c00b876119da008605982353311007e00c8007002e010401e8005004e0034018972f109a1f1430b84250115006600380192a46014200cc007003219d40c64019800e006400b82030f2a01f42f18065046a007600980b28033001c00187b901fe0a2c1348ad7050d005e00b8c19003200345b94019800e0a7c0fc802b002e30640028c1f0f0a5cbc21294e71825005e00b8c1f000e0a7c01580f30ade007a00bc007002e09a45b98023182e244a00bc00317f1004608d80132051002e327835f291d001e00880d90016005c0008117003235d4037800714f62f143c8845f33f635bc613807d19ca355ccd3898326b25ba4a3d866d01de22b406880cf01521d6443393df0a0a0f940de83ed084610fc42e83b310a623f41ef40198032004c10480168033002c00e80170002045c00880bd00d267ec6a9845f19c62f0406c80130ade1fec1f2813500c635ac1fa8d0f0032135c27184e9043e06ac6ae805f02ee05c49da85d32f160ab200cc6d900fa00646e988f311ea23c43e2886b100a235407c94bd04ba04a4c3b401d8022005c00e80010dd601d40058013002e05041d984eb00fa5edc45688672f720e9c00a811701b215bc001827930f2301406686490d5a108c09a98ef016e25ec82f95b500be21ec0b9803315c900760058001022e000c6508ca502020222008c2250002021c005822709d6005c08b97ab115a23b400c82568017005c0018005003a002c03b800d041a00a42f1807d042209ac12582950a5a004c11284e90d6600b411b893511e623ac448886b11c200840df81db052206740e68010805b1acc10684f102b66274999402980520034005801d000a005c03e8035044a078411b95a100f500a60058017002613cc03b8061084a01cc02f90128017002c014800d178900a6005801d044a00146be8785002e07e4cfd9914801700e40be803b007200a41d382e5008600b42b7800b03c257940a58410801700e4014803b008600b4006805f01b2004c00e80170006002c2748bbd04d607e43e39766801715bc8d5914921a64cc4bc89333060a488c0d2800a808721ec02f80d90026000c0218d5923564524bc893332cda0b9c990404388ce017c0098003084a5b2c4a0403b8072004c00b8049061a021201cc01301b240a201ac21103b614941254029802e0614014402d87325792014c0d9002648ca00ec4250142021c00b807d000a00a400680830026036400e84f109e600b405d83b50a5a) (q (ReplayFast.packedGroup 2 0x102cc3a400580be0dcc002801300020024205800d01c5001602f817d00260024002811b07aa061400340018002128a006c0012875002e0008122801300048bd4007800245ba002d177000315bc00180050112003c000800700260c2c0ba80030022002411083170b921a4c18189d9002e1c9420580210b52) (ReplayFast.packedGroup 1 0x9800300be0024061856f0026017c000817502e20c0c005840b057d0006002800700be15bc15f801308160002003c05f0ade0afc009817d0732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35948 : (runProg 6 (evenMask 217) (s35948,get4 s35948 0) p35948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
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
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h100 h102 h104 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,Z6753,(R u1 Z3 1)⟩,⟨(R u15 Z767 15),Z4340,(R Z7479 u110 110),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5200 u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2724,Z6008,Z2724,Z2724⟩⟩,⟨⟨(R u76 Z172 76),Z3697,(R Z6913 u110 110),(R u76 Z172 76)⟩,⟨Z1071,(R (R Z4548 u96 96) u124 124),(R Z7623 u110 110),Z1071⟩,⟨Z2149,Z5323,Z2149,Z2149⟩,⟨Z2886,Z6159,Z2886,Z2886⟩⟩,⟨⟨Z380,Z3876,(R (R Z7087 u24 24) u88 88),Z380⟩,⟨(R u92 (R u90 Z1325 90) 92),Z4765,(R Z7791 u110 110),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2312,(R Z5506 u124 124),Z2312,Z2312⟩,⟨(R u63 Z3138 63),(R (R Z6362 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z618,Z4164,Z7239,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5068 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z5818,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3264,Z6568,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3559,(R (R Z6798 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z864,(R (R Z4428 u91 91) u96 96),(R (R (R Z7518 u24 24) u88 88) u110 110),Z864⟩,⟨(R u104 Z2010 104),(R (R Z5235 u84 84) u91 91),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2774 u38 38),Z6042,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z244,Z3746,(R (R Z6956 u24 24) u88 88),Z244⟩,⟨Z1107,Z4650,Z7704,Z1107⟩,⟨Z2178,(R Z5369 u96 96),Z2178,Z2178⟩,⟨(R u113 Z2952 113),Z6204,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3954,(R Z7124 u110 110),(R u65 Z446 65)⟩,⟨(R Z1366 u28 28),Z4795,Z7834,(R Z1366 u28 28)⟩,⟨Z2354,(R Z5643 u91 91),Z2354,Z2354⟩,⟨Z3189,(R (R (R Z6388 u24 24) u88 88) u110 110),Z3189,Z3189⟩⟩,⟨⟨Z671,(R (R Z4210 u84 84) u96 96),Z7271,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5087,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),Z5844,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,(R Z6615 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3603,Z6837,(R u1 Z43 1)⟩,⟨Z940,Z4482,(R (R Z7538 u24 24) u88 88),Z940⟩,⟨Z2095,(R (R Z5264 u84 84) u96 96),Z2095,Z2095⟩,⟨Z2797,Z6079,Z2797,Z2797⟩⟩,⟨⟨(R u102 Z288 102),Z3808,(R Z6997 u110 110),(R u102 Z288 102)⟩,⟨Z1129,Z4682,(R Z7728 u110 110),Z1129⟩,⟨Z2214,Z5404,Z2214,Z2214⟩,⟨(R Z2991 u26 26),Z6256,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4006 u96 96),Z7149,(R u76 Z496 76)⟩,⟨Z1493,(R Z4851 u96 96),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5701,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3221,(R Z6436 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R Z720 u110 110),(R Z4252 u84 84),(R (R Z7309 u24 24) u88 88),(R Z720 u110 110)⟩,⟨(R Z1813 u100 100),(R Z5144 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2621 113),Z5863,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3394,Z6683,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R Z6879 u110 110),(R u1 Z104 1)⟩,⟨Z1025,(R Z4524 u96 96),(R (R (R Z7561 u24 24) u88 88) u110 110),Z1025⟩,⟨Z2133,(R Z5299 u84 84),Z2133,Z2133⟩,⟨(R u127 Z2840 127),(R (R Z6116 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,(R (R Z7039 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1247,(R Z4714 u124 124),(R Z7763 u110 110),Z1247⟩,⟨Z2248,(R Z5457 u96 96),Z2248,Z2248⟩,⟨(R u63 Z3037 63),Z6311,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4046,Z7187,(R u76 Z593 76)⟩,⟨Z1520,Z4893,Z1520,Z1520⟩,⟨(R u49 Z2515 49),(R (R Z5736 u96 96) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z6532,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4300,(R Z7392 u110 110),(R u79 Z743 79)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5181 u124 124),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨Z2665,Z5963,Z2665,Z2665⟩,⟨Z3463,Z6720,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z6761,(R u1 Z9 1)⟩,⟨(R u79 Z788 79),Z4350,(R (R Z7491 u24 24) u88 88),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5204 u84 84),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2738 113),(R Z6016 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3706,Z6919,(R u1 Z201 1)⟩,⟨Z1076,Z4624,(R Z7628 u110 110),Z1076⟩,⟨Z2153,(R Z5345 u91 91),Z2153,Z2153⟩,⟨(R u104 Z2899 104),Z6172,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 Z392 104),Z3880,(R (R Z7092 u24 24) u88 88),(R u104 Z392 104)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R (R Z4773 u84 84) u96 96),Z7796,(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2338,(R Z5594 u91 91),Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R (R Z6367 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4172,Z7252,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5072 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),Z5824,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),Z6581,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R (R Z6803 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R Z886 u26 26),(R Z4444 u91 91),(R (R Z7522 u24 24) u88 88),(R Z886 u26 26)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5243 u84 84) u91 91),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2778 u38 38),(R (R Z6048 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z258,Z3758,Z6965,Z258⟩,⟨Z1111,Z4657,Z7709,Z1111⟩,⟨(R Z2185 u110 110),Z5390,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u113 Z2958 113),Z6216,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3971,Z7132,(R u65 Z452 65)⟩,⟨Z1464,(R Z4802 u96 96),Z7841,Z1464⟩,⟨Z2361,(R Z5659 u96 96),Z2361,Z2361⟩,⟨Z3197,(R (R Z6395 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z690,(R Z4234 u84 84),(R Z7283 u110 110),Z690⟩,⟨(R Z1737 u38 38),Z5099,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2574 113),(R Z5848 u124 124),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3324,Z6624,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R Z6844 u110 110),(R u65 Z63 65)⟩,⟨(R (R Z965 u84 84) u91 91),Z4490,(R (R Z7543 u24 24) u88 88),(R (R Z965 u84 84) u91 91)⟩,⟨Z2107,(R Z5285 u84 84),Z2107,Z2107⟩,⟨Z2806,(R Z6086 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u102 Z293 102),Z3816,Z7010,(R u102 Z293 102)⟩,⟨(R Z1151 u24 24),Z4690,Z7736,(R Z1151 u24 24)⟩,⟨Z2229,Z5408,Z2229,Z2229⟩,⟨Z3008,Z6272,Z3008,Z3008⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4020,Z7164,(R u90 (R u76 Z501 76) 90)⟩,⟨Z1497,(R Z4855 u96 96),Z1497,Z1497⟩,⟨Z2454,Z5706,Z2454,Z2454⟩,⟨(R Z3227 u110 110),Z6496,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z726 15),Z4266,(R (R Z7315 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R u36 Z1820 36),Z5165,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2632 113),(R Z5868 u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z6691 u110 110),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,Z6884,(R u65 Z118 65)⟩,⟨Z1038,(R Z4532 u96 96),(R (R Z7565 u24 24) u88 88),Z1038⟩,⟨Z2137,(R Z5303 u84 84),Z2137,Z2137⟩,⟨(R u127 Z2849 127),Z6131,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3858,(R Z7049 u110 110),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),(R Z4724 u124 124),Z7767,(R Z1260 u26 26)⟩,⟨(R u36 Z2256 36),Z5484,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3085,Z6328,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z600 76),Z4126,(R Z7198 u110 110),(R u76 Z600 76)⟩,⟨(R u90 Z1532 90),(R Z4899 u124 124),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2526 113),(R (R Z5741 u96 96) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z6540,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4308 u124 124),(R (R Z7401 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),(R Z5185 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z5974 u24 24) u88 88),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3488,Z6729,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,Z6774,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4358,(R (R (R Z7497 u24 24) u88 88) u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5211 u84 84) u96 96),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u113 Z2745 113),Z6028,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3722,(R (R Z6946 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1084,Z4632,Z7694,Z1084⟩,⟨Z2164,(R Z5352 u96 96),Z2164,Z2164⟩,⟨(R u49 Z2920 49),(R (R Z6180 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,Z7097,(R u1 Z408 1)⟩,⟨(R u90 Z1334 90),(R Z4780 u84 84),(R Z7808 u110 110),(R u90 Z1334 90)⟩,⟨(R Z2342 u110 110),(R (R Z5605 u91 91) u96 96),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3163 127),(R (R Z6372 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4180,Z7256,(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),(R Z5077 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2546 49),Z5829,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),Z6591,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z35,Z3579,(R Z6814 u110 110),Z35⟩,⟨(R u90 Z908 90),(R Z4454 u91 91),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u90 Z908 90)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5254 u84 84),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2787 102),Z6060,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3762,Z6984,(R Z271 u38 38)⟩,⟨Z1121,Z4662,(R Z7719 u110 110),Z1121⟩,⟨Z2189,Z5396,Z2189,Z2189⟩,⟨Z2976,Z6223,Z2976,Z2976⟩⟩,⟨⟨(R Z481 u12 12),Z3986,Z7140,(R Z481 u12 12)⟩,⟨Z1473,Z4810,Z7846,Z1473⟩,⟨(R Z2370 u38 38),Z5683,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3201,(R (R Z6400 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z695,(R Z4241 u84 84),(R Z7288 u110 110),Z695⟩,⟨(R Z1762 u100 100),(R Z5127 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2593,(R Z5852 u124 124),Z2593,Z2593⟩,⟨Z3328,(R Z6660 u110 110),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R Z6852 u110 110),(R u65 Z67 65)⟩,⟨Z974,Z4498,(R (R (R Z7553 u24 24) u88 88) u110 110),Z974⟩,⟨Z2112,(R Z5289 u84 84),Z2112,Z2112⟩,⟨(R u63 Z2815 63),Z6095,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3827,(R Z7027 u110 110),(R u15 Z305 15)⟩,⟨Z1168,Z4698,Z7740,Z1168⟩,⟨Z2238,Z5412,Z2238,Z2238⟩,⟨(R Z3012 u124 124),(R Z6280 u110 110),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4028,Z7170,(R u15 Z524 15)⟩,⟨Z1503,Z4879,Z1503,Z1503⟩,⟨(R Z2478 u40 40),(R Z5727 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),Z6512,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4282,(R (R Z7319 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R u36 Z1827 36),Z5171,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2636 113),(R Z5872 u124 124),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R Z6697 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,Z6895,(R u65 Z129 65)⟩,⟨Z1051,(R Z4538 u96 96),Z7580,Z1051⟩,⟨Z2141,(R Z5307 u84 84),Z2141,Z2141⟩,⟨Z2859,Z6139,Z2859,Z2859⟩⟩,⟨⟨Z349,Z3862,Z7055,Z349⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z4751 u84 84),Z7782,(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u76 Z2275 76),Z5490,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3095 u28 28),(R Z6336 u110 110),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4140 u91 91),(R (R Z7206 u24 24) u88 88),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1536,(R Z5057 u84 84),Z1536,Z1536⟩,⟨(R u113 Z2530 113),(R Z5746 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z6552,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4312,(R (R Z7406 u24 24) u88 88),(R u79 Z751 79)⟩,⟨Z1897,Z5189,Z1897,Z1897⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z5980,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3495,Z6737,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,(R (R Z6793 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4368,(R (R Z7512 u24 24) u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5218 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2764,Z6035,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z233 65),Z3737,(R (R Z6951 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1094,Z4640,Z7700,Z1094⟩,⟨Z2171,(R Z5365 u96 96),Z2171,Z2171⟩,⟨(R u113 Z2940 113),Z6196,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3927,Z7102,(R u1 Z423 1)⟩,⟨Z1357,Z4784,(R Z7814 u110 110),Z1357⟩,⟨Z2347,(R Z5634 u91 91),Z2347,Z2347⟩,⟨Z3177,(R (R Z6383 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R Z4190 u84 84),Z7263,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5083,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),Z5838,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3293 127),Z6607,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z6831,(R u1 Z39 1)⟩,⟨Z924,(R Z4466 u91 91),(R (R Z7534 u24 24) u88 88),Z924⟩,⟨Z2083,(R (R Z5260 u84 84) u96 96),Z2083,Z2083⟩,⟨(R u102 Z2793 102),Z6067,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z277 102),Z3769,Z6989,(R u102 Z277 102)⟩,⟨(R Z1125 u88 88),Z4674,Z7724,(R Z1125 u88 88)⟩,⟨Z2203,Z5400,Z2203,Z2203⟩,⟨(R Z2987 u26 26),(R (R Z6238 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z3998 u91 91),Z7144,(R (R Z485 u12 12) u26 26)⟩,⟨Z1482,(R Z4837 u91 91),(R Z7850 u110 110),Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5692,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3212,Z6420,Z3212,Z3212⟩⟩,⟨⟨Z711,(R (R Z4246 u84 84) u124 124),Z7292,Z711⟩,⟨Z1791,(R Z5136 u124 124),Z1791,Z1791⟩,⟨(R u49 Z2597 49),Z5857,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,Z6672,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z87,Z3639,(R Z6870 u110 110),Z87⟩,⟨(R (R Z992 u24 24) u28 28),(R Z4508 u124 124),(R (R (R Z7557 u24 24) u88 88) u110 110),(R (R Z992 u24 24) u28 28)⟩,⟨Z2121,(R Z5294 u84 84),Z2121,Z2121⟩,⟨(R u63 Z2824 63),Z6108,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3831,(R Z7032 u110 110),(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),Z4706,Z7758,(R Z1179 u88 88)⟩,⟨Z2243,Z5416,Z2243,Z2243⟩,⟨(R u63 Z3025 63),Z6288,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4035,Z7177,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1510,(R Z4887 u124 124),Z1510,Z1510⟩,⟨(R Z2503 u110 110),(R Z5732 u96 96),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3238 63),(R Z6520 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4292,Z7360,(R u15 Z737 15)⟩,⟨(R u36 Z1834 36),(R Z5176 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2655 36),Z5955,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3456,Z6712,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3680,Z6902,(R u36 Z148 36)⟩,⟨Z1058,(R Z4544 u96 96),(R Z7593 u110 110),Z1058⟩,⟨Z2145,(R Z5311 u84 84),Z2145,Z2145⟩,⟨(R (R Z2882 u24 24) u40 40),Z6151,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3868,(R (R Z7082 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1319 90),(R Z4757 u96 96),(R Z7787 u110 110),(R u90 Z1319 90)⟩,⟨Z2300,Z5495,Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R (R Z6350 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4148 u96 96),(R (R (R Z7211 u24 24) u88 88) u110 110),(R u76 Z609 76)⟩,⟨Z1546,(R (R Z5062 u84 84) u96 96),Z1546,Z1546⟩,⟨(R u113 Z2534 113),(R (R Z5750 u96 96) u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),Z6559,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4324,(R (R Z7410 u24 24) u88 88),(R u15 Z760 15)⟩,⟨(R u102 Z1906 102),(R Z5193 u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2707 49),Z5992,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3501,(R Z6744 u110 110),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3514,Z6754,(R u1 Z4 1)⟩,⟨(R u15 Z768 15),Z4342,(R Z7484 u110 110),(R u15 Z768 15)⟩,⟨(R u102 Z1956 102),(R Z5201 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2727 113),Z6011,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3699,Z6916,(R u76 Z178 76)⟩,⟨Z1072,(R Z4550 u96 96),Z7624,Z1072⟩,⟨Z2150,Z5324,Z2150,Z2150⟩,⟨(R u104 Z2888 104),Z6163,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u104 Z383 104),Z3877,(R (R Z7089 u24 24) u88 88),(R u104 Z383 104)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4767,(R Z7792 u110 110),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2318,Z5507,Z2318,Z2318⟩,⟨(R u63 Z3139 63),(R (R Z6363 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4166,(R Z7244 u110 110),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5069 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z5819,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3265 63),Z6571,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3560,(R (R Z6800 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z876,(R Z4438 u91 91),(R (R Z7519 u24 24) u88 88),Z876⟩,⟨Z2029,(R (R (R Z5236 u84 84) u91 91) u96 96),Z2029,Z2029⟩,⟨Z2775,Z6044,Z2775,Z2775⟩⟩,⟨⟨Z247,Z3747,(R (R Z6957 u24 24) u88 88),Z247⟩,⟨Z1108,Z4652,Z7706,Z1108⟩,⟨Z2182,(R Z5370 u96 96),Z2182,Z2182⟩,⟨(R u113 Z2953 113),Z6211,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3955,Z7128,(R u65 Z447 65)⟩,⟨Z1447,Z4796,Z7836,Z1447⟩,⟨Z2355,(R (R Z5648 u91 91) u124 124),Z2355,Z2355⟩,⟨Z3194,(R (R Z6390 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z683,(R (R Z4211 u84 84) u96 96),Z7278,Z683⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5094,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2571 113),(R Z5845 u124 124),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3319,(R Z6616 u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z6838,(R u1 Z44 1)⟩,⟨Z941,Z4484,(R (R Z7540 u24 24) u88 88),Z941⟩,⟨Z2096,(R (R Z5265 u84 84) u96 96),Z2096,Z2096⟩,⟨(R u102 Z2798 102),Z6080,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z289 102),Z3810,Z7004,(R u102 Z289 102)⟩,⟨Z1141,Z4684,(R Z7729 u110 110),Z1141⟩,⟨Z2217,Z5405,Z2217,Z2217⟩,⟨Z2997,Z6260,Z2997,Z2997⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),(R Z4007 u96 96),Z7158,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1494,(R Z4852 u96 96),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5702,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u110 110),Z6444,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z721 u110 110),Z4254,(R (R Z7310 u24 24) u88 88),(R Z721 u110 110)⟩,⟨(R Z1814 u100 100),(R Z5145 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2622 113),(R Z5864 u124 124),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,Z6684,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R Z6880 u110 110),(R u65 Z115 65)⟩,⟨Z1027,(R Z4526 u96 96),(R (R (R Z7562 u24 24) u88 88) u110 110),Z1027⟩,⟨Z2134,(R Z5300 u84 84),Z2134,Z2134⟩,⟨(R u127 Z2841 127),Z6120,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,Z7043,(R u79 Z334 79)⟩,⟨Z1248,(R Z4716 u124 124),(R Z7764 u110 110),Z1248⟩,⟨(R u36 Z2250 36),(R Z5460 u96 96),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3056 127),Z6312,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4048,(R (R Z7188 u24 24) u88 88),(R u92 (R u76 Z594 76) 92)⟩,⟨(R Z1525 u26 26),Z4894,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2518 49),(R Z5737 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),Z6535,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4302,Z7396,(R u79 Z744 79)⟩,⟨(R (R u36 Z1844 36) u40 40),Z5182,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u36 Z2666 36),Z5964,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3464,Z6723,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,Z6762,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4352,(R (R Z7492 u24 24) u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5205 u84 84),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2739 113),Z6019,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3716,Z6931,(R u1 Z211 1)⟩,⟨Z1081,Z4626,Z7688,Z1081⟩,⟨Z2154,(R Z5348 u91 91),Z2154,Z2154⟩,⟨(R u104 Z2902 104),Z6176,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u104 Z397 104),Z3881,(R (R Z7093 u24 24) u88 88),(R u104 Z397 104)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4777 u84 84),Z7803,(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2339,(R (R Z5600 u91 91) u96 96),Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R (R Z6368 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4174,(R Z7253 u110 110),(R u15 Z634 15)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5073,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u49 Z2543 49),Z5825,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),Z6584,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R (R Z6804 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z887,(R Z4448 u91 91),(R (R Z7523 u24 24) u88 88),Z887⟩,⟨(R u104 Z2064 104),(R (R Z5244 u84 84) u91 91),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2779 u38 38),Z6050,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z259,Z3759,Z6966,Z259⟩,⟨Z1112,Z4658,Z7710,Z1112⟩,⟨Z2186,Z5393,Z2186,Z2186⟩,⟨Z2961,(R Z6218 u110 110),Z2961,Z2961⟩⟩,⟨⟨Z455,Z3978,(R Z7133 u110 110),Z455⟩,⟨Z1465,Z4805,(R Z7843 u110 110),Z1465⟩,⟨Z2364,(R Z5660 u96 96),Z2364,Z2364⟩,⟨Z3198,(R (R Z6396 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z691,(R Z4238 u84 84),Z7284,Z691⟩,⟨(R u102 Z1755 102),(R Z5120 u91 91),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2575 113),Z5849,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,Z6628,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,Z6845,(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z4492,(R (R Z7544 u24 24) u88 88),(R Z966 u84 84)⟩,⟨Z2108,(R Z5286 u84 84),Z2108,Z2108⟩,⟨(R u63 Z2808 63),(R Z6087 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z294,Z3817,(R Z7012 u110 110),Z294⟩,⟨(R Z1153 u24 24),Z4692,(R Z7737 u110 110),(R Z1153 u24 24)⟩,⟨Z2230,Z5409,Z2230,Z2230⟩,⟨(R u90 Z3009 90),Z6275,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z503,Z4022,(R Z7167 u110 110),Z503⟩,⟨Z1499,(R Z4856 u96 96),Z1499,Z1499⟩,⟨(R Z2475 u40 40),(R Z5707 u124 124),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3228 u110 110),Z6500,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z727 15),Z4268,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u15 Z727 15)⟩,⟨(R u36 Z1821 36),Z5166,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2633 113),(R Z5869 u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3415,(R Z6692 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3658,(R (R Z6887 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1045,(R Z4534 u96 96),(R (R Z7566 u24 24) u88 88),Z1045⟩,⟨Z2138,(R Z5304 u84 84),Z2138,Z2138⟩,⟨(R u127 Z2850 127),Z6132,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3859,Z7050,(R u79 Z343 79)⟩,⟨(R u90 Z1267 90),Z4726,Z7768,(R u90 Z1267 90)⟩,⟨(R u36 Z2259 36),Z5485,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3092,Z6332,Z3092,Z3092⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4130,(R (R Z7202 u24 24) u88 88),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u90 Z1533 90),Z4900,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2527 113),(R Z5743 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),Z6547,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4309,(R (R Z7402 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),Z5186,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z5975 u24 24) u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3489,Z6731,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R Z6775 u110 110),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4362 u124 124),(R (R Z7498 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z5214 u84 84),Z1977,Z1977⟩,⟨Z2750,Z6030,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R (R Z6948 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1085,Z4634,Z7695,Z1085⟩,⟨Z2165,Z5356,Z2165,Z2165⟩,⟨(R u49 Z2921 49),Z6184,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,Z7098,(R u1 Z414 1)⟩,⟨(R u90 Z1339 90),(R Z4781 u84 84),Z7809,(R u90 Z1339 90)⟩,⟨(R Z2343 u110 110),(R (R (R Z5606 u91 91) u96 96) u124 124),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3164 127),(R (R Z6378 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4184 u124 124),Z7260,(R u79 Z648 79)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5080,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2547 49),Z5831,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),Z6595,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z6815,(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R Z4456 u91 91),(R (R Z7528 u24 24) u88 88),(R Z913 u84 84)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5255 u84 84),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2788,Z6062,Z2788,Z2788⟩⟩,⟨⟨(R Z272 u38 38),Z3763,Z6986,(R Z272 u38 38)⟩,⟨Z1122,Z4664,Z7721,Z1122⟩,⟨Z2191,Z5397,Z2191,Z2191⟩,⟨Z2977,Z6227,Z2977,Z2977⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3988,(R Z7141 u110 110),(R (R Z482 u12 12) u26 26)⟩,⟨Z1478,Z4812,Z7847,Z1478⟩,⟨(R Z2372 u38 38),Z5689,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3203,Z6408,Z3203,Z3203⟩⟩,⟨⟨Z702,(R Z4242 u84 84),(R Z7289 u110 110),Z702⟩,⟨Z1765,Z5131,Z1765,Z1765⟩,⟨Z2594,Z5853,Z2594,Z2594⟩,⟨Z3352,Z6663,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,Z6853,(R u65 Z68 65)⟩,⟨Z980,Z4500,(R (R Z7554 u24 24) u88 88),Z980⟩,⟨Z2113,(R (R Z5290 u84 84) u124 124),Z2113,Z2113⟩,⟨(R u63 Z2820 63),Z6096,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3828,Z7028,(R u15 Z308 15)⟩,⟨Z1171,Z4700,(R Z7744 u110 110),Z1171⟩,⟨Z2240,(R Z5413 u124 124),Z2240,Z2240⟩,⟨Z3018,Z6283,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z525 15),Z4030,Z7171,(R u15 Z525 15)⟩,⟨Z1504,Z4882,Z1504,Z1504⟩,⟨(R Z2479 u40 40),(R Z5728 u96 96),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3234 63),Z6516,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4286,Z7343,(R u15 Z732 15)⟩,⟨(R u36 Z1828 36),Z5173,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2645,Z5934,Z2645,Z2645⟩,⟨Z3451,(R Z6700 u110 110),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,Z6896,(R u65 Z130 65)⟩,⟨Z1052,(R Z4539 u96 96),Z7583,Z1052⟩,⟨Z2142,(R (R Z5308 u84 84) u124 124),Z2142,Z2142⟩,⟨Z2860,Z6140,Z2860,Z2860⟩⟩,⟨⟨Z353,Z3863,(R (R Z7068 u24 24) u88 88),Z353⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4752,(R Z7783 u110 110),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u76 Z2281 76),Z5491,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3096 u28 28),Z6343,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u76 Z606 76),Z4142,(R (R Z7207 u24 24) u88 88),(R u76 Z606 76)⟩,⟨(R u90 Z1543 90),(R Z5058 u84 84),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2531 113),(R Z5747 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R Z6553 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4318 u91 91),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u79 Z753 79)⟩,⟨(R u102 Z1899 102),(R Z5190 u124 124),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,Z5987,Z2700,Z2700⟩,⟨Z3496,Z6738,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R (R Z6795 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4422 u91 91),(R (R Z7513 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),(R Z5219 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2766,Z6036,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R (R Z6953 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1095,(R Z4644 u124 124),(R Z7701 u110 110),Z1095⟩,⟨Z2172,(R Z5366 u96 96),Z2172,Z2172⟩,⟨(R u113 Z2943 113),Z6199,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3931 u96 96),(R Z7103 u110 110),(R u1 Z426 1)⟩,⟨Z1361,(R Z4786 u91 91),Z7816,Z1361⟩,⟨Z2349,(R Z5635 u91 91),Z2349,Z2349⟩,⟨Z3183,(R (R Z6384 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z659 79),(R Z4194 u84 84),Z7264,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5084,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),Z5839,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3298 127),Z6608,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z6834,(R u1 Z40 1)⟩,⟨Z925,(R Z4468 u91 91),(R (R (R Z7535 u24 24) u88 88) u110 110),Z925⟩,⟨Z2084,(R (R Z5261 u84 84) u96 96),Z2084,Z2084⟩,⟨Z2794,Z6068,Z2794,Z2794⟩⟩,⟨⟨(R u102 Z282 102),Z3771,Z6990,(R u102 Z282 102)⟩,⟨(R Z1126 u88 88),Z4676,Z7725,(R Z1126 u88 88)⟩,⟨Z2204,(R Z5401 u124 124),Z2204,Z2204⟩,⟨(R Z2988 u26 26),(R (R Z6240 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4000 u91 91),Z7146,(R u76 Z486 76)⟩,⟨Z1483,(R Z4838 u96 96),Z7852,Z1483⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5694,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,Z6428,Z3214,Z3214⟩⟩,⟨⟨Z714,(R (R Z4247 u84 84) u124 124),(R (R Z7293 u24 24) u88 88),Z714⟩,⟨Z1808,Z5137,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z5858 u124 124),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R Z6675 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z6874 u110 110),Z88⟩,⟨(R (R Z995 u24 24) u28 28),Z4510,(R (R Z7558 u24 24) u88 88),(R (R Z995 u24 24) u28 28)⟩,⟨Z2122,(R Z5295 u84 84),Z2122,Z2122⟩,⟨(R u63 Z2826 63),Z6112,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,(R Z7033 u110 110),(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),Z4708,(R Z7759 u110 110),(R Z1180 u88 88)⟩,⟨(R u36 Z2244 36),(R Z5417 u124 124),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3031 63),Z6292,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4036,Z7178,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1514,Z4888,Z1514,Z1514⟩,⟨(R u49 Z2509 49),(R Z5733 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3239 63),Z6522,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4294,(R Z7373 u110 110),(R u15 Z739 15)⟩,⟨(R u36 Z1838 36),Z5177,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2658,Z5956,Z2658,Z2658⟩,⟨Z3458,Z6713,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3683,(R (R Z6903 u24 24) u88 88),(R u36 Z157 36)⟩,⟨Z1063,(R (R Z4545 u96 96) u124 124),(R Z7601 u110 110),Z1063⟩,⟨Z2146,(R (R Z5312 u84 84) u124 124),Z2146,Z2146⟩,⟨(R (R Z2883 u24 24) u40 40),Z6152,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3873,(R (R Z7084 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1321 90),Z4761,Z7788,(R u90 Z1321 90)⟩,⟨Z2301,Z5503,Z2301,Z2301⟩,⟨(R u63 Z3128 63),(R (R Z6352 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4158,(R (R Z7212 u24 24) u88 88),(R u92 (R u76 Z610 76) 92)⟩,⟨(R Z1550 u96 96),(R Z5065 u84 84),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2535 113),(R Z5751 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3261 127),Z6563,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4326 u96 96),(R Z7449 u110 110),(R u15 Z761 15)⟩,⟨Z1923,(R (R Z5195 u84 84) u91 91),Z1923,Z1923⟩,⟨(R u49 Z2712 49),Z5996,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3506,Z6745,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3515,Z6759,(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4344,Z7486,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1957 102),(R Z5202 u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2731 113),Z6012,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3701,Z6917,(R (R Z190 u84 84) u100 100)⟩,⟨Z1074,(R Z4552 u96 96),Z7625,Z1074⟩,⟨Z2151,Z5326,Z2151,Z2151⟩,⟨(R u104 Z2891 104),Z6164,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u104 Z386 104),Z3878,(R (R Z7090 u24 24) u88 88),(R u104 Z386 104)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4768 u84 84),(R Z7793 u110 110),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2319,(R (R Z5587 u91 91) u96 96),Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R (R Z6364 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4168,Z7248,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5070 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z5820,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),Z6572,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3561,(R (R Z6801 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z877,(R Z4440 u91 91),(R (R Z7520 u24 24) u88 88),Z877⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5240 u84 84) u91 91),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2776 u38 38),(R (R Z6046 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z249,Z3749,(R (R Z6958 u24 24) u88 88),Z249⟩,⟨Z1109,Z4654,Z7707,Z1109⟩,⟨(R Z2183 u110 110),(R (R Z5371 u96 96) u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u113 Z2955 113),Z6212,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3966 u124 124),Z7129,(R u65 Z449 65)⟩,⟨Z1452,(R Z4797 u124 124),(R Z7837 u110 110),Z1452⟩,⟨Z2358,(R Z5649 u91 91),Z2358,Z2358⟩,⟨Z3195,(R (R Z6392 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z688,(R (R Z4212 u84 84) u96 96),(R Z7279 u110 110),Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5095,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z5846,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3320,Z6619,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,Z6839,(R u1 Z45 1)⟩,⟨Z962,Z4486,(R (R Z7541 u24 24) u88 88),Z962⟩,⟨Z2104,(R (R (R Z5266 u84 84) u96 96) u124 124),Z2104,Z2104⟩,⟨(R u102 Z2799 102),Z6083,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3813,(R Z7005 u110 110),(R u102 Z291 102)⟩,⟨Z1142,(R Z4686 u124 124),Z7730,Z1142⟩,⟨Z2218,(R Z5406 u124 124),Z2218,Z2218⟩,⟨(R u90 Z2998 90),Z6264,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4008 u96 96),(R Z7159 u110 110),(R u76 Z498 76)⟩,⟨Z1495,(R Z4853 u96 96),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5703 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3225,Z6448,Z3225,Z3225⟩⟩,⟨⟨(R Z722 u110 110),(R Z4262 u91 91),(R (R Z7312 u24 24) u88 88),(R Z722 u110 110)⟩,⟨(R Z1815 u100 100),(R (R Z5146 u96 96) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2623 113),Z5865,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,Z6688,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,Z6882,(R u65 Z116 65)⟩,⟨Z1031,(R Z4528 u96 96),(R (R (R Z7563 u24 24) u88 88) u110 110),Z1031⟩,⟨Z2135,(R (R Z5301 u84 84) u124 124),Z2135,Z2135⟩,⟨(R u127 Z2846 127),Z6127,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3849,Z7044,(R u79 Z335 79)⟩,⟨(R Z1256 u26 26),Z4718,(R Z7765 u110 110),(R Z1256 u26 26)⟩,⟨(R u36 Z2253 36),(R (R Z5462 u96 96) u124 124),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3061 127),Z6316,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4122 u84 84),Z7191,(R u76 Z595 76)⟩,⟨(R Z1526 u26 26),(R Z4896 u124 124),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2524 49),(R Z5739 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z6536,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4304,(R (R Z7398 u24 24) u88 88),(R u79 Z745 79)⟩,⟨Z1871,Z5183,Z1871,Z1871⟩,⟨(R u36 Z2667 36),Z5967,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3465,(R Z6727 u110 110),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,Z6763,(R u1 Z15 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4354,(R (R Z7495 u24 24) u88 88),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5206 u84 84) u124 124),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2743 113),Z6023,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3718,(R (R Z6932 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1082,Z4628,Z7692,Z1082⟩,⟨Z2155,(R Z5349 u91 91),Z2155,Z2155⟩,⟨(R Z2907 u88 88),(R (R Z6178 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),Z3882,(R (R Z7094 u24 24) u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1332 90),(R Z4778 u84 84),(R Z7804 u110 110),(R u90 Z1332 90)⟩,⟨Z2340,(R (R Z5601 u91 91) u96 96),Z2340,Z2340⟩,⟨(R u127 Z3154 127),(R (R Z6370 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4176,Z7254,(R u79 Z645 79)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5075 u91 91),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2544 49),Z5827,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R Z6587 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R (R Z6805 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z888 u26 26),(R Z4450 u91 91),(R (R Z7525 u24 24) u88 88),(R Z888 u26 26)⟩,⟨(R u104 Z2066 104),(R (R Z5247 u84 84) u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2781,Z6052,Z2781,Z2781⟩⟩,⟨⟨Z261,Z3760,(R Z6967 u110 110),Z261⟩,⟨Z1119,Z4659,Z7711,Z1119⟩,⟨(R Z2187 u110 110),Z5394,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2965,(R Z6219 u110 110),Z2965,Z2965⟩⟩,⟨⟨Z459,Z3980,Z7134,Z459⟩,⟨Z1470,Z4806,(R Z7844 u110 110),Z1470⟩,⟨Z2367,(R (R Z5661 u96 96) u124 124),Z2367,Z2367⟩,⟨Z3199,(R (R Z6398 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z692,(R Z4239 u84 84),Z7286,Z692⟩,⟨(R u102 Z1756 102),(R Z5123 u91 91),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2576 113),(R Z5850 u124 124),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3326,Z6656,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,Z6847,(R u65 Z65 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4494,(R (R Z7545 u24 24) u88 88),(R (R Z967 u84 84) u91 91)⟩,⟨Z2109,(R Z5287 u84 84),Z2109,Z2109⟩,⟨(R u63 Z2811 63),Z6091,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z300,Z3823,(R Z7023 u110 110),Z300⟩,⟨(R Z1154 u24 24),Z4694,Z7738,(R Z1154 u24 24)⟩,⟨Z2236,(R Z5410 u124 124),Z2236,Z2236⟩,⟨(R u90 Z3010 90),Z6276,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4024,(R Z7168 u110 110),(R u90 Z504 90)⟩,⟨Z1500,(R (R Z4857 u96 96) u124 124),Z1500,Z1500⟩,⟨(R Z2476 u40 40),(R Z5725 u96 96),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3229 u110 110),Z6503,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4270 u96 96),(R (R Z7317 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R u36 Z1822 36),Z5167,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2634 113),Z5870,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z6694 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z6888,(R u65 Z127 65)⟩,⟨Z1046,(R Z4536 u96 96),Z7578,Z1046⟩,⟨Z2139,(R (R Z5305 u84 84) u124 124),Z2139,Z2139⟩,⟨(R u127 Z2852 127),Z6135,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,Z7052,(R u79 Z344 79)⟩,⟨(R u90 Z1268 90),Z4728,Z7771,(R u90 Z1268 90)⟩,⟨Z2269,(R Z5486 u124 124),Z2269,Z2269⟩,⟨(R Z3093 u28 28),(R Z6334 u110 110),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4132,(R (R Z7204 u24 24) u88 88),(R u92 (R u76 Z603 76) 92)⟩,⟨Z1534,Z4902,Z1534,Z1534⟩,⟨(R u113 Z2528 113),(R Z5744 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),Z6548,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4310,(R (R Z7403 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R Z1894 u38 38),Z5187,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R Z5976 u24 24) u88 88),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3491,(R (R Z6734 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z6778,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4364 u124 124),(R (R Z7499 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1989,(R Z5215 u84 84),Z1989,Z1989⟩,⟨Z2753,Z6031,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R (R Z6949 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1086,Z4636,Z7696,Z1086⟩,⟨Z2166,Z5359,Z2166,Z2166⟩,⟨(R u49 Z2927 49),Z6192,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3903,Z7099,(R u1 Z415 1)⟩,⟨Z1355,(R (R Z4782 u84 84) u124 124),(R Z7812 u110 110),Z1355⟩,⟨(R Z2344 u110 110),(R (R Z5607 u91 91) u96 96),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3166 127),(R (R Z6380 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4186,(R Z7261 u110 110),(R u79 Z656 79)⟩,⟨Z1659,Z5081,Z1659,Z1659⟩,⟨(R u49 Z2548 49),(R Z5833 u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),Z6596,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z6829,(R u1 Z37 1)⟩,⟨Z917,(R Z4458 u91 91),(R (R Z7529 u24 24) u88 88),Z917⟩,⟨(R u104 Z2076 104),(R (R Z5256 u84 84) u124 124),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u102 Z2789 102),Z6063,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3764,Z6987,(R Z273 u38 38)⟩,⟨(R Z1123 u88 88),(R Z4668 u124 124),Z7722,(R Z1123 u88 88)⟩,⟨Z2197,Z5398,Z2197,Z2197⟩,⟨Z2979,Z6228,Z2979,Z2979⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3990,Z7142,(R (R Z483 u12 12) u26 26)⟩,⟨Z1479,(R (R Z4827 u91 91) u96 96),Z7848,Z1479⟩,⟨(R Z2374 u38 38),Z5690,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3208,Z6412,Z3208,Z3208⟩⟩,⟨⟨Z705,(R Z4243 u84 84),Z7290,Z705⟩,⟨(R u36 Z1770 36),Z5134,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2595 49),(R Z5855 u124 124),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3372,Z6667,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z6855,(R u65 Z70 65)⟩,⟨Z986,Z4502,(R (R Z7555 u24 24) u88 88),Z986⟩,⟨Z2115,(R Z5291 u84 84),Z2115,Z2115⟩,⟨(R u63 Z2821 63),Z6103,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3829,Z7029,(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R Z4701 u124 124),Z7754,(R Z1176 u88 88)⟩,⟨Z2241,Z5414,Z2241,Z2241⟩,⟨(R u63 Z3023 63),Z6284,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4032,Z7173,(R u15 Z531 15)⟩,⟨Z1508,Z4885,Z1508,Z1508⟩,⟨(R u104 Z2497 104),(R Z5729 u96 96),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3235 63),(R Z6518 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4288,(R Z7349 u110 110),(R u15 Z734 15)⟩,⟨(R u36 Z1832 36),Z5174,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2647,(R Z5939 u110 110),Z2647,Z2647⟩,⟨Z3452,Z6703,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3668,(R Z6897 u110 110),Z139⟩,⟨Z1053,(R Z4540 u96 96),(R Z7584 u110 110),Z1053⟩,⟨Z2143,(R Z5309 u84 84),Z2143,Z2143⟩,⟨(R Z2880 u40 40),Z6147,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3864,Z7072,(R Z374 u24 24)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4753,Z7784,(R u92 (R u90 Z1317 90) 92)⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5492 u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R Z3097 u28 28),Z6344,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4144,(R (R Z7209 u24 24) u88 88),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u90 Z1544 90),(R (R Z5060 u84 84) u91 91),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2532 113),(R (R Z5748 u96 96) u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z6555 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4320 u91 91),(R (R Z7408 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R u102 Z1900 102),Z5191,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2705 49),Z5988,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3498,Z6739,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R (R Z6796 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4424 u91 91),(R (R Z7516 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2004 104),(R (R Z5220 u84 84) u124 124),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2768,Z6039,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),Z3742,(R (R Z6954 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1096,Z4646,Z7702,Z1096⟩,⟨Z2176,(R Z5367 u96 96),Z2176,Z2176⟩,⟨(R u113 Z2946 113),Z6200,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3946,Z7104,(R u65 Z440 65)⟩,⟨(R Z1363 u28 28),(R Z4788 u96 96),Z7817,(R Z1363 u28 28)⟩,⟨Z2351,(R Z5639 u91 91),Z2351,Z2351⟩,⟨Z3185,(R (R (R Z6386 u24 24) u88 88) u110 110),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4202 u84 84) u91 91),Z7267,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5085,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),(R Z5841 u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R (R Z3316 u96 96) u124 124),Z6611,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R Z6835 u110 110),(R u1 Z41 1)⟩,⟨Z926,(R Z4470 u96 96),(R (R Z7536 u24 24) u88 88),Z926⟩,⟨Z2089,(R (R Z5262 u84 84) u96 96),Z2089,Z2089⟩,⟨(R u102 Z2795 102),Z6071,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3773,Z6991,(R u102 Z286 102)⟩,⟨Z1127,Z4678,Z7726,Z1127⟩,⟨Z2209,Z5402,Z2209,Z2209⟩,⟨(R Z2989 u26 26),Z6244,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4002,Z7147,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1490,Z4845,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5696 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3216,Z6432,Z3216,Z3216⟩⟩,⟨⟨Z718,(R (R Z4248 u84 84) u124 124),Z7296,Z718⟩,⟨Z1809,(R Z5141 u96 96),Z1809,Z1809⟩,⟨(R u49 Z2609 49),Z5859,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,(R Z6676 u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,Z6875,(R u1 Z91 1)⟩,⟨(R (R Z996 u24 24) u28 28),Z4512,(R (R Z7559 u24 24) u88 88),(R (R Z996 u24 24) u28 28)⟩,⟨Z2130,(R (R Z5296 u84 84) u124 124),Z2130,Z2130⟩,⟨(R u127 Z2834 127),(R (R Z6114 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,Z7034,(R u15 Z320 15)⟩,⟨Z1181,Z4710,Z7760,Z1181⟩,⟨Z2245,(R Z5436 u91 91),Z2245,Z2245⟩,⟨(R u63 Z3035 63),(R (R Z6294 u24 24) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4038,Z7183,(R u79 Z551 79)⟩,⟨Z1515,Z4890,Z1515,Z1515⟩,⟨(R u49 Z2510 49),(R Z5734 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),Z6527,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4296,Z7375,(R u15 Z741 15)⟩,⟨(R (R u36 Z1839 36) u40 40),Z5178,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u36 Z2661 36),Z5959,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3460,Z6714,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3684,Z6904,(R u36 Z160 36)⟩,⟨Z1064,(R (R Z4546 u96 96) u124 124),(R Z7608 u110 110),Z1064⟩,⟨Z2147,(R Z5316 u96 96),Z2147,Z2147⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6155 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3874,(R (R Z7085 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1323 90),Z4763,Z7789,(R u90 Z1323 90)⟩,⟨Z2303,(R Z5504 u124 124),Z2303,Z2303⟩,⟨(R u63 Z3136 63),(R (R Z6358 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4160,(R (R Z7213 u24 24) u88 88),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1553,(R Z5066 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2536 113),(R (R Z5752 u96 96) u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3262 127),Z6564,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4328 u96 96),(R Z7464 u110 110),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5196 u84 84),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2713 49),Z5999,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3508,Z6746,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R Z6760 u110 110),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),Z4348,(R (R Z7490 u24 24) u88 88),(R u79 Z786 79)⟩,⟨(R u102 Z1960 102),(R Z5203 u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2733 113),(R Z6015 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3703,(R (R Z6918 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1075,Z4622,(R Z7627 u110 110),Z1075⟩,⟨Z2152,(R (R Z5341 u91 91) u96 96),Z2152,Z2152⟩,⟨(R u104 Z2897 104),Z6168,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z390,Z3879,(R (R (R Z7091 u24 24) u88 88) u110 110),Z390⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z4769 u84 84),Z7795,(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2321,(R Z5591 u91 91),Z2321,Z2321⟩,⟨(R u127 Z3151 127),(R (R Z6366 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4170,Z7251,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5071 u84 84) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z5822,Z2541,Z2541⟩,⟨(R u63 Z3267 63),Z6580,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R (R (R Z6802 u24 24) u88 88) u110 110),(R u65 Z29 65)⟩,⟨(R Z885 u26 26),(R Z4442 u91 91),(R (R Z7521 u24 24) u88 88),(R Z885 u26 26)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5241 u84 84) u91 91),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2777 u38 38),(R (R Z6047 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z250,Z3756,Z6960,Z250⟩,⟨Z1110,Z4656,(R Z7708 u110 110),Z1110⟩,⟨(R Z2184 u110 110),(R Z5372 u96 96),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u113 Z2956 113),Z6215,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3970,Z7131,(R u65 Z450 65)⟩,⟨Z1453,Z4798,(R Z7839 u110 110),Z1453⟩,⟨Z2360,(R Z5656 u96 96),Z2360,Z2360⟩,⟨Z3196,(R (R Z6394 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z689,(R Z4226 u84 84),Z7282,Z689⟩,⟨Z1712,Z5098,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z5847,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3321,Z6623,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,Z6843,(R u65 Z62 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4488,(R (R (R Z7542 u24 24) u88 88) u110 110),(R (R Z964 u84 84) u91 91)⟩,⟨Z2105,(R (R Z5267 u84 84) u96 96),Z2105,Z2105⟩,⟨Z2801,Z6084,Z2801,Z2801⟩⟩,⟨⟨(R u102 Z292 102),Z3814,Z7008,(R u102 Z292 102)⟩,⟨(R Z1150 u24 24),(R Z4688 u124 124),Z7731,(R Z1150 u24 24)⟩,⟨Z2224,Z5407,Z2224,Z2224⟩,⟨(R u90 Z3001 90),Z6271,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4018,(R Z7163 u110 110),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1496,(R Z4854 u96 96),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5704,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3226 u110 110),Z6495,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4264 u91 91),(R (R Z7314 u24 24) u88 88),(R Z723 u110 110)⟩,⟨Z1817,(R Z5147 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z5867,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,(R Z6690 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,Z6883,(R u65 Z117 65)⟩,⟨Z1032,(R Z4530 u96 96),(R (R Z7564 u24 24) u88 88),Z1032⟩,⟨Z2136,(R Z5302 u84 84),Z2136,Z2136⟩,⟨(R u127 Z2847 127),Z6128,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,Z7047,(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),Z4720,Z7766,(R Z1259 u26 26)⟩,⟨Z2254,Z5481,Z2254,Z2254⟩,⟨(R (R Z3068 u91 91) u124 124),Z6320,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4124 u84 84),Z7197,(R u92 (R u76 Z599 76) 92)⟩,⟨(R u90 Z1531 90),Z4897,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2525 113),(R Z5740 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z6539,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4306 u124 124),(R (R Z7400 u24 24) u88 88),(R u79 Z746 79)⟩,⟨Z1885,Z5184,Z1885,Z1885⟩,⟨(R (R Z2694 u100 100) u124 124),Z5968,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3467,Z6728,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3525,(R (R Z6765 u24 24) u88 88),(R u1 Z16 1)⟩,⟨Z811,Z4356,(R (R Z7496 u24 24) u88 88),Z811⟩,⟨(R u102 Z1969 102),(R Z5207 u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2744 113),Z6024,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,Z6935,(R u65 Z221 65)⟩,⟨Z1083,Z4630,(R Z7693 u110 110),Z1083⟩,⟨Z2156,(R (R Z5350 u91 91) u124 124),Z2156,Z2156⟩,⟨Z2912,(R (R Z6179 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z406,Z3883,Z7096,Z406⟩,⟨(R u90 Z1333 90),(R Z4779 u84 84),Z7806,(R u90 Z1333 90)⟩,⟨Z2341,(R (R Z5604 u91 91) u96 96),Z2341,Z2341⟩,⟨(R u127 Z3162 127),(R (R Z6371 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4178,Z7255,(R u79 Z646 79)⟩,⟨(R Z1629 u28 28),Z5076,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2545 49),Z5828,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),(R Z6588 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,Z6807,(R u65 Z34 65)⟩,⟨(R Z889 u26 26),(R Z4452 u91 91),(R (R Z7526 u24 24) u88 88),(R Z889 u26 26)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5251 u84 84),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2782 102),Z6058,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3761,Z6983,(R Z270 u38 38)⟩,⟨Z1120,Z4660,Z7718,Z1120⟩,⟨(R Z2188 u110 110),(R Z5395 u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2966,(R Z6220 u110 110),Z2966,Z2966⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z3982 u84 84),Z7137,(R (R Z480 u12 12) u26 26)⟩,⟨Z1471,Z4809,(R Z7845 u110 110),Z1471⟩,⟨(R Z2369 u38 38),(R Z5662 u96 96),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3200,(R (R Z6399 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z694,(R Z4240 u84 84),(R Z7287 u110 110),Z694⟩,⟨(R u102 Z1757 102),(R Z5126 u91 91),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2577 113),Z5851,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3327,(R Z6659 u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z6851,(R u65 Z66 65)⟩,⟨Z973,Z4496,(R (R Z7552 u24 24) u88 88),Z973⟩,⟨Z2110,(R Z5288 u84 84),Z2110,Z2110⟩,⟨(R u63 Z2814 63),Z6094,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3826,Z7026,(R u15 Z302 15)⟩,⟨Z1167,Z4696,Z7739,Z1167⟩,⟨Z2237,Z5411,Z2237,Z2237⟩,⟨(R u90 Z3011 90),(R Z6279 u110 110),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z512,Z4026,(R Z7169 u110 110),Z512⟩,⟨Z1502,(R Z4858 u96 96),Z1502,Z1502⟩,⟨Z2477,(R Z5726 u96 96),Z2477,Z2477⟩,⟨(R u63 Z3232 63),Z6504,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4272 u96 96),(R (R Z7318 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R u36 Z1826 36),Z5168,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2635 113),(R Z5871 u124 124),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z6695 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,Z6893,(R u65 Z128 65)⟩,⟨Z1048,(R Z4537 u96 96),Z7579,Z1048⟩,⟨Z2140,(R Z5306 u84 84),Z2140,Z2140⟩,⟨Z2855,Z6136,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R (R Z7054 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R Z1287 u91 91),(R Z4732 u124 124),(R Z7772 u110 110),(R Z1287 u91 91)⟩,⟨(R u76 Z2272 76),Z5487,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3094 u28 28),(R Z6335 u110 110),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4138 u91 91),(R (R Z7205 u24 24) u88 88),(R u76 Z604 76)⟩,⟨Z1535,(R Z4903 u124 124),Z1535,Z1535⟩,⟨(R u113 Z2529 113),(R (R Z5745 u96 96) u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z6551,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4311,(R (R Z7405 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),(R Z5188 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z5978,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3493,Z6735,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R (R Z6779 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4366,(R (R Z7500 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1990,(R Z5217 u84 84),Z1990,Z1990⟩,⟨Z2755,Z6032,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3735,(R (R Z6950 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1093,Z4638,Z7697,Z1093⟩,⟨Z2170,(R Z5361 u124 124),Z2170,Z2170⟩,⟨(R u49 Z2932 49),Z6195,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3915,Z7101,(R u1 Z421 1)⟩,⟨Z1356,(R Z4783 u84 84),(R Z7813 u110 110),Z1356⟩,⟨(R Z2345 u110 110),(R Z5628 u91 91),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3175,(R (R Z6382 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4188,Z7262,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5082,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),Z5834,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),Z6600,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,Z6830,(R u1 Z38 1)⟩,⟨Z922,(R Z4460 u91 91),(R (R Z7530 u24 24) u88 88),Z922⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5257 u84 84),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u102 Z2791 102),Z6064,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z275,Z3765,(R Z6988 u110 110),Z275⟩,⟨(R Z1124 u88 88),Z4672,(R Z7723 u110 110),(R Z1124 u88 88)⟩,⟨Z2198,Z5399,Z2198,Z2198⟩,⟨Z2986,Z6232,Z2986,Z2986⟩⟩,⟨⟨(R Z484 u26 26),Z3992,Z7143,(R Z484 u26 26)⟩,⟨Z1481,(R Z4834 u91 91),(R Z7849 u110 110),Z1481⟩,⟨Z2401,(R Z5691 u124 124),Z2401,Z2401⟩,⟨Z3210,Z6416,Z3210,Z3210⟩⟩,⟨⟨Z708,(R (R Z4245 u84 84) u124 124),Z7291,Z708⟩,⟨Z1783,Z5135,Z1783,Z1783⟩,⟨(R u49 Z2596 49),Z5856,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,Z6668,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,Z6860,(R u65 Z71 65)⟩,⟨(R (R Z991 u24 24) u28 28),Z4504,(R (R Z7556 u24 24) u88 88),(R (R Z991 u24 24) u28 28)⟩,⟨Z2116,(R Z5292 u84 84),Z2116,Z2116⟩,⟨(R u63 Z2823 63),Z6107,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3830,(R Z7031 u110 110),(R u15 Z314 15)⟩,⟨(R Z1177 u88 88),(R Z4704 u124 124),(R Z7755 u110 110),(R Z1177 u88 88)⟩,⟨Z2242,(R Z5415 u124 124),Z2242,Z2242⟩,⟨(R u63 Z3024 63),Z6287,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4034,(R (R Z7174 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1509,Z4886,Z1509,Z1509⟩,⟨(R u104 Z2498 104),(R (R Z5730 u96 96) u124 124),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3237 63),(R Z6519 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4290,Z7351,(R u15 Z735 15)⟩,⟨(R u36 Z1833 36),Z5175,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2652,Z5946,Z2652,Z2652⟩,⟨Z3455,Z6705,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3670,Z6901,Z141⟩,⟨Z1057,(R Z4542 u96 96),Z7585,Z1057⟩,⟨Z2144,(R (R Z5310 u84 84) u124 124),Z2144,Z2144⟩,⟨(R Z2881 u24 24),Z6148,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z375 u40 40),Z3866,(R Z7078 u110 110),(R Z375 u40 40)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4756,Z7786,(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2295,Z5493,Z2295,Z2295⟩,⟨Z3124,Z6348,Z3124,Z3124⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4146 u96 96),(R (R Z7210 u24 24) u88 88),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u90 Z1545 90),(R Z5061 u84 84),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2533 113),(R Z5749 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3259 127),(R Z6556 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4322,(R (R Z7409 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R u102 Z1905 102),(R Z5192 u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2706 49),Z5991,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,Z6740,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,(R (R Z6797 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4426 u91 91) u96 96),(R (R Z7517 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R Z5221 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2771,Z6040,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z239 65),Z3745,(R (R (R Z6955 u24 24) u88 88) u110 110),(R u65 Z239 65)⟩,⟨(R Z1102 u24 24),Z4648,Z7703,(R Z1102 u24 24)⟩,⟨Z2177,(R Z5368 u96 96),Z2177,Z2177⟩,⟨(R u113 Z2947 113),Z6203,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3950,Z7123,(R u65 Z441 65)⟩,⟨(R Z1364 u28 28),Z4791,(R Z7833 u110 110),(R Z1364 u28 28)⟩,⟨Z2352,(R (R Z5641 u91 91) u124 124),Z2352,Z2352⟩,⟨Z3186,(R (R (R Z6387 u24 24) u88 88) u110 110),Z3186,Z3186⟩⟩,⟨⟨Z669,(R Z4206 u84 84),(R Z7268 u110 110),Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5086 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),Z5843,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,Z6612,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,Z6836,(R u1 Z42 1)⟩,⟨Z937,(R Z4472 u96 96),(R (R Z7537 u24 24) u88 88),Z937⟩,⟨Z2090,(R (R Z5263 u84 84) u96 96),Z2090,Z2090⟩,⟨(R u102 Z2796 102),Z6072,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z287,Z3774,Z6996,Z287⟩,⟨(R Z1128 u88 88),Z4680,(R Z7727 u110 110),(R Z1128 u88 88)⟩,⟨Z2212,Z5403,Z2212,Z2212⟩,⟨(R Z2990 u26 26),Z6255,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),Z4004,(R Z7148 u110 110),(R u90 Z491 90)⟩,⟨Z1491,Z4848,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5700 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3218,(R Z6435 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R Z719 u110 110),(R Z4250 u84 84),(R (R Z7307 u24 24) u88 88),(R Z719 u110 110)⟩,⟨(R Z1812 u100 100),(R Z5143 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2610 49),(R Z5862 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,Z6679,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z6878 u110 110),(R u1 Z92 1)⟩,⟨Z1023,(R Z4522 u96 96),(R (R Z7560 u24 24) u88 88),Z1023⟩,⟨Z2131,(R Z5297 u84 84),Z2131,Z2131⟩,⟨(R u127 Z2837 127),(R (R Z6115 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3845,Z7035,(R u79 Z328 79)⟩,⟨Z1235,Z4712,Z7762,Z1235⟩,⟨(R u36 Z2247 36),Z5447,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3036 63),Z6300,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4044 u124 124),(R Z7184 u110 110),(R u79 Z556 79)⟩,⟨Z1516,(R Z4892 u124 124),Z1516,Z1516⟩,⟨(R u49 Z2511 49),(R Z5735 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),Z6528,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4298,Z7389,(R u79 Z742 79)⟩,⟨(R (R u36 Z1841 36) u40 40),Z5179,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u36 Z2664 36),Z5960,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3462,(R (R Z6717 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3686,Z6906,(R Z162 u12 12)⟩,⟨Z1070,(R (R Z4547 u96 96) u124 124),(R Z7619 u110 110),Z1070⟩,⟨Z2148,Z5320,Z2148,Z2148⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6156 u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3875,(R (R Z7086 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1324 90),Z4764,Z7790,(R u90 Z1324 90)⟩,⟨Z2304,Z5505,Z2304,Z2304⟩,⟨(R u63 Z3137 63),(R (R Z6359 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4162,(R (R Z7214 u24 24) u88 88),(R u76 Z613 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5067 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z5817,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),Z6566,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4338,Z7467,(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5197 u84 84) u96 96),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2719 49),Z6000,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,(R (R Z6750 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35948 ok35948)
