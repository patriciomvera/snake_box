import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s18297 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135039060579942512) (lf 155653) (lf 155653)) (node (lf 128104447402121) (lf 927847081992372288) (lf 128104447402121) (lf 128104447402121)) (node (lf 66526963769369) (lf 9002956961756329164850) (lf 66526963769369) (lf 66526963769369)) (lf 8657969249)) (node (node (lf 1171471) (lf 8265105194513416765456) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 134155384815628) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1876163) (lf 3375425)) (node (node (lf 7896026202252887867526) (lf 8043564128240474112028) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1135012671898730652) (lf 666607514057605128) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7449731119) (lf 878301992559493136)) (node (node (lf 1826959) (lf 8855256906177794457646) (lf 1826959) (lf 1826959)) (node (lf 62128917192783) (lf 8117513229723985657876) (lf 62128917192783) (lf 62128917192783)) (lf 113643491687329514818043960) (lf 878307492667850806))) (node (node (node (lf 1597587) (lf 7084252365015470014480) (lf 1597587) (lf 1597587)) (node (lf 499755) (lf 131955220676686) (lf 499755) (lf 499755)) (node (lf 9224371956933029675162) (lf 127550597431352) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3285391)) (node (node (lf 114909770817673) (lf 7084306412609045069848) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220161174) (lf 122610311200804) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7047258181) (lf 3424599)) (node (node (lf 972865490711134356) (lf 123155772080156) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1153027620231151776) (lf 103358119837708) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7584161873) (lf 878304192119652376)) (node (node (lf 15100813469) (lf 136351119769646) (lf 15100813469) (lf 15100813469)) (node (lf 133605361377491) (lf 972880879511109668) (lf 133605361377491) (lf 133605361377491)) (lf 8389615707) (lf 1135014320964337722))) (node (node (node (lf 2617319431) (lf 95667175669776) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 138554572243056) (lf 131403384971431) (lf 131403384971431)) (node (lf 16980353243) (lf 1098986069003436100) (lf 16980353243) (lf 16980353243)) (lf 3490077)) (node (node (lf 14161207443) (lf 9150404799263056248856) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1004418178241675324) (lf 1531963) (lf 1531963)) (lf 15638257863) (lf 3178857)) (node (node (lf 14698373275) (lf 8264925063722461151272) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 107759387836428) (lf 1630279) (lf 1630279)) (lf 16577880243) (lf 13087506460)) (node (node (lf 88858040197222780681601030) (lf 8855274924974350483510) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51133264076869) (lf 1044953867785797668) (lf 51133264076869) (lf 51133264076869)) (lf 114852675792889672658288700) (lf 14362894422))) (node (node (node (lf 84122371432581) (lf 9150422809263519252496) (lf 84122371432581) (lf 84122371432581)) (node (lf 925737) (lf 9298240000213807661152) (lf 925737) (lf 925737)) (node (lf 106389051217826615441096736) (lf 9003002015344788996178) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3195187)) (node (node (lf 10268876933) (lf 981868287690965016) (lf 10268876933) (lf 10268876933)) (node (lf 4362575931) (lf 1004423677276291154) (lf 4362575931) (lf 4362575931)) (lf 136905372803241) (lf 3219847)) (node (node (lf 270359) (lf 927833887852838952) (lf 270359) (lf 270359)) (node (lf 120960239354052) (lf 882786895388934164) (lf 120960239354052) (lf 120960239354052)) (lf 2023543) (lf 1116999921246863400)) (node (node (lf 3825541159) (lf 9298023806540972556346) (lf 3825541159) (lf 3825541159)) (node (lf 119311441748119) (lf 7969876238833885413418) (lf 119311441748119) (lf 119311441748119)) (lf 2056439) (lf 131954482479188)))) (node (node (node (node (lf 1106053) (lf 6715299469142098378768) (lf 1106053) (lf 1106053)) (node (lf 15570641032) (lf 1008911876090396736) (lf 15570641032) (lf 15570641032)) (node (lf 136354476007638) (lf 945863679390810168) (lf 136354476007638) (lf 136354476007638)) (lf 17249050849)) (node (node (lf 9731956875) (lf 9150593946049359642640) (lf 9731956875) (lf 9731956875)) (node (lf 16443220117) (lf 1004410478975811604) (lf 16443220117) (lf 16443220117)) (lf 1892547) (lf 3522881)) (node (node (lf 48932092846101) (lf 7084369465202851627036) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 1044909887320260616) (lf 516143) (lf 516143)) (lf 16175194287) (lf 13087408144)) (node (node (lf 2214830097) (lf 9150422825756193669166) (lf 2214830097) (lf 2214830097)) (node (lf 15101206735) (lf 9003056024455457079316) (lf 15101206735) (lf 15101206735)) (lf 136905775554777) (lf 963877534855512118))) (node (node (node (lf 1409359877) (lf 9150287701274697891856) (lf 1409359877) (lf 1409359877)) (node (lf 499749) (lf 16107044948) (lf 499749) (lf 499749)) (node (lf 53332555817045) (lf 9002956967253887303740) (lf 53332555817045) (lf 53332555817045)) (lf 3211529)) (node (node (lf 114359947894926) (lf 8264898033328603856920) (lf 114359947894926) (lf 114359947894926)) (node (lf 35737953558553) (lf 122606687453222) (lf 35737953558553) (lf 35737953558553)) (lf 7315693605) (lf 3490139)) (node (node (lf 1269787) (lf 1008892084881096732) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 114354578292748) (lf 581699) (lf 581699)) (lf 140753663541480) (lf 107212584943640)) (node (node (lf 12953329809) (lf 1008901980485746734) (lf 12953329809) (lf 12953329809)) (node (lf 1089988771729391762) (lf 1044942872669356068) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16980599019) (lf 107215269298240))) (node (node (node (lf 13355786375) (lf 9297942718657935556624) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664227982) (lf 1008926169741606996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353181) (lf 9002983994349209714758) (lf 16980353181) (lf 16980353181)) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 105563317338136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 122608700719172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577781959) (lf 3457393)) (node (node (lf 51129237020685) (lf 9150404808059149271080) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035941177349128326) (lf 118754504278028) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007157) (lf 981891931620196380)) (node (node (lf 100617059377319) (lf 8855301946572114755638) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327403610133) (lf 1099005860212703268) (lf 64327403610133) (lf 64327403610133)) (lf 139104664395965) (lf 16644595832))) (node (node (node (lf 684626317392527492) (lf 8265006115321614434320) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4362412049) (lf 1004418174752014344) (lf 4362412049) (lf 4362412049)) (lf 123709890961617) (lf 3359031)) (node (node (lf 3691192343) (lf 9150548914451132366872) (lf 3691192343) (lf 3691192343)) (node (lf 8389107771) (lf 122610042896472) (lf 8389107771) (lf 8389107771)) (lf 1117024664621465768) (lf 3441021)) (node (node (lf 1319067) (lf 1008898681950863400) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 7231970434992514236436) (lf 1695823) (lf 1695823)) (lf 16712130775) (lf 864786796906020910)) (node (node (lf 57728185999399) (lf 136351925076026) (lf 57728185999399) (lf 57728185999399)) (node (lf 9076798002144061472918) (lf 7969930282029413957674) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023647) (lf 1008923977362178134)))) (node (node (node (node (lf 1597573) (lf 7895891089861657165840) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 8855401031261475225664) (lf 129205167055019) (lf 129205167055019)) (node (lf 1117015867454570648) (lf 1044949469739221048) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 17249018049)) (node (node (lf 11745222795) (lf 9298275985030361579536) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 122605479493652) (lf 1499191) (lf 1499191)) (lf 1925283) (lf 3260741)) (node (node (lf 84628054252200188107210760) (lf 105563585773596) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564847) (lf 747672312182259720) (lf 1564847) (lf 1564847)) (lf 16040911023) (lf 981891930814890000)) (node (node (lf 4362346521) (lf 8043645202929371578414) (lf 4362346521) (lf 4362346521)) (node (lf 132505178595473) (lf 91266713174052) (lf 132505178595473) (lf 132505178595473)) (lf 136905641238745) (lf 864793393975787578))) (node (node (node (lf 2483134469) (lf 92368640737296) (lf 2483134469) (lf 2483134469)) (node (lf 892989) (lf 136353804124246) (lf 892989) (lf 892989)) (node (lf 51133398294557) (lf 8560235113882099269700) (lf 51133398294557) (lf 51133398294557)) (lf 3277077)) (node (node (lf 3422724115) (lf 7084333434206809341976) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 122608700391480) (lf 66524279136281) (lf 66524279136281)) (lf 16443580645) (lf 3408225)) (node (node (lf 10537361555) (lf 8265123215508996046876) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 134148203511820) (lf 1663171) (lf 1663171)) (lf 140753663492304) (lf 1008913529116033048)) (node (node (lf 319523) (lf 8855446057362144362542) (lf 319523) (lf 319523)) (node (lf 48933972369477) (lf 108858899480612) (lf 48933972369477) (lf 48933972369477)) (lf 16846315707) (lf 1008911880586788928))) (node (node (node (lf 13356032135) (lf 7600878292670588829712) (lf 13356032135) (lf 13356032135)) (node (lf 925743) (lf 1117015860944044116) (lf 925743) (lf 925743)) (node (lf 778327) (lf 9002956974950468698186) (lf 778327) (lf 778327)) (lf 3309861)) (node (node (lf 10182981046451145187346) (lf 9150449835259330035736) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 102816351084699) (lf 1099000917913403462) (lf 102816351084699) (lf 102816351084699)) (lf 108807751488355205487820840) (lf 3309941)) (node (node (lf 85837127663781805736230924) (lf 8265006128515753967656) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14698537163) (lf 972858889278357524) (lf 14698537163) (lf 14698537163)) (lf 13724936103172250566740) (lf 1135014318951071772)) (node (node (lf 8486285992611741450374) (lf 138550679928886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327135043605) (lf 7969840207837843128358) (lf 64327135043605) (lf 64327135043605)) (lf 1056887) (lf 981897981551394894))) (node (node (node (lf 756688309946753156) (lf 113259361976336) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1466419) (lf 14965571596) (lf 1466419) (lf 1466419)) (lf 9445746397715736690848) (lf 3211577)) (node (node (lf 10268893319) (lf 9150666008041444212760) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311901) (lf 1098999263142838335) (lf 68723839311901) (lf 68723839311901)) (lf 16040943819) (lf 3383707)) (node (node (lf 1826977) (lf 8265123222106065813544) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929432590) (lf 7748515297854340235284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577650871) (lf 107214061338670)) (node (node (lf 7046766629) (lf 113262583201856) (lf 7046766629) (lf 7046766629)) (node (lf 66526426882133) (lf 972870985248866346) (lf 66526426882133) (lf 66526426882133)) (lf 2105473) (lf 1008926176385433690)))) (node (node (node (node (lf 1597575) (lf 9297843639466133225488) (lf 1597575) (lf 1597575)) (node (lf 1053937981793255562) (lf 9150593972437638709312) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 104576584825608357357895706) (lf 1098993765584617528) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162371)) (node (node (lf 1140957193) (lf 702645110390882328) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730988573316399126) (lf 122608700391460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 8929278100447367282850) (lf 3162443)) (node (node (lf 119307817394325) (lf 8265006121918684200988) (lf 119307817394325) (lf 119307817394325)) (node (lf 96718788228421268288241696) (lf 81371108376588) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 62129856946281) (lf 1135014318145765392)) (node (node (lf 6510092321) (lf 9298023799943902789678) (lf 6510092321) (lf 6510092321)) (node (lf 132506252353681) (lf 93465736462372) (lf 132506252353681) (lf 132506252353681)) (lf 1153058410315284696) (lf 107214866645050))) (node (node (node (lf 4630814725) (lf 9297915697060171284496) (lf 4630814725) (lf 4630814725)) (node (lf 7315169293) (lf 131956428636256) (lf 7315169293) (lf 7315169293)) (node (lf 68725987057693) (lf 9002983993249698086980) (lf 68725987057693) (lf 68725987057693)) (lf 3424537)) (node (node (lf 10403094675) (lf 8855220865286147522584) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 122610042732600) (lf 66524279021593) (lf 66524279021593)) (lf 7047274567) (lf 3514795)) (node (node (lf 12550627475) (lf 9298167905236374257692) (lf 12550627475) (lf 12550627475)) (node (lf 1459221259480481796) (lf 93465736462348) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7718199347) (lf 783715955829489692)) (node (node (lf 1400995) (lf 9298239972726016966702) (lf 1400995) (lf 1400995)) (node (lf 51132995624981) (lf 114356457701412) (lf 51132995624981) (lf 51132995624981)) (lf 9298289549712696230074) (lf 1135012670153392192))) (node (node (node (lf 9740061028098481635332) (lf 9297978747454954586128) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7583834159) (lf 9150593984532266614870) (lf 7583834159) (lf 7583834159)) (node (lf 1827031) (lf 9002956978249003581520) (lf 1827031) (lf 1827031)) (lf 3309863)) (node (node (lf 86321931657363) (lf 131951596797976) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029082) (lf 1004421478118785104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136904835915945) (lf 3449251)) (node (node (lf 990895282853224602) (lf 117659019165736) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14832771275) (lf 7969741118750436147220) (lf 14832771275) (lf 14832771275)) (lf 139104933028069) (lf 927848736896958504)) (node (node (lf 2751782949) (lf 9150666024534118629430) (lf 2751782949) (lf 2751782949)) (node (lf 48934106587207) (lf 9002983976757023670310) (lf 48934106587207) (lf 48934106587207)) (lf 2105591) (lf 1135020368882270286))) (node (node (node (lf 11476787339) (lf 136349106503696) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 122608834625548) (lf 12282388627) (lf 12282388627)) (lf 106994141370981130044981282) (lf 3391803)) (node (node (lf 14429642899) (lf 6715398554930970476572) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 666607512983797768) (lf 16980091067) (lf 16980091067)) (lf 8389533805) (lf 878285499884830736)) (node (node (lf 1237135) (lf 9298239969427482083368) (lf 1237135) (lf 1237135)) (node (lf 8191291231262545068174) (lf 9002893894868871446548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528305946681) (lf 1080971124630487086)) (node (node (lf 3825541129) (lf 123158187999296) (lf 3825541129) (lf 3825541129)) (node (lf 66526426882073) (lf 7231970451485188653106) (lf 66526426882073) (lf 66526426882073)) (lf 8658067521) (lf 1080987068958376032))))) (node (node (node (node (node (lf 286725) (lf 1135043458626453624) (lf 286725) (lf 286725)) (node (lf 11342758024) (lf 9298086860234290741312) (lf 11342758024) (lf 11342758024)) (node (lf 123709622509721) (lf 9003001997752602951730) (lf 123709622509721) (lf 123709622509721)) (lf 8657838145)) (node (node (lf 3154255887) (lf 9150548910053085855760) (lf 3154255887) (lf 3154255887)) (node (lf 12685041813) (lf 1004393986301149204) (lf 12685041813) (lf 12685041813)) (lf 1876131) (lf 3408193)) (node (node (lf 1253401) (lf 8855220867485170778140) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 747672307484622856) (lf 532543) (lf 532543)) (lf 16175194347) (lf 878304191582781456)) (node (node (lf 8191210140627507527822) (lf 9297978763947629002798) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750412305) (lf 9002956945263654748180) (lf 53331750412305) (lf 53331750412305)) (lf 113643749955258445145505848) (lf 13087719478))) (node (node (node (lf 7158066364012550996100) (lf 85771570872336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352269) (lf 136353267253326) (lf 352269) (lf 352269)) (node (lf 9224371956933029609626) (lf 7305793462074738245692) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293443)) (node (node (lf 87970662170760) (lf 92369177608216) (lf 87970662170760) (lf 87970662170760)) (node (lf 1107989974220062870) (lf 127558314950692) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7047258149) (lf 3490135)) (node (node (lf 972861642219094152) (lf 131951865233436) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140750441922720) (lf 107756703219724) (lf 140750441922720) (lf 140750441922720)) (lf 111225898279995991999184976) (lf 878307490654584856)) (node (node (lf 10805780625) (lf 138550143057966) (lf 10805780625) (lf 10805780625)) (node (lf 133605092909203) (lf 103361341259812) (lf 133605092909203) (lf 133605092909203)) (lf 8389615675) (lf 13087801408))) (node (node (node (lf 4764803079) (lf 8264925050528321617936) (lf 4764803079) (lf 4764803079)) (node (lf 855780147877691534) (lf 138555109113976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832853149) (lf 9002947965552190685254) (lf 14832853149) (lf 14832853149)) (lf 3522845)) (node (node (lf 12013756563) (lf 102264782405656) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 1004421476776607804) (lf 33539064487979) (lf 33539064487979)) (lf 15638257831) (lf 3211625)) (node (node (lf 8043618171440365453450) (lf 8855220874082240544808) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504384708614) (lf 972886377069330444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16846315699) (lf 927848736091652124)) (node (node (lf 88859811120685952419553314) (lf 105565330604086) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51133264076821) (lf 118754504278052) (lf 51133264076821) (lf 51133264076821)) (lf 114852675792889672121417788) (lf 14631329882))) (node (node (node (lf 92918464454789) (lf 105562780467216) (lf 92918464454789) (lf 92918464454789)) (node (lf 532497) (lf 9298276029010826690656) (lf 532497) (lf 532497)) (node (lf 106390194929471084095537184) (lf 9003056058540317540434) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3277107)) (node (node (lf 10537312389) (lf 1008889885857841176) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026781) (lf 122609640243282) (lf 35738222026781) (lf 35738222026781)) (lf 1117024664621465828) (lf 3375485)) (node (node (lf 221207) (lf 8855364989270316662824) (lf 221207) (lf 221207)) (node (lf 13960298692) (lf 945837291111645204) (lf 13960298692) (lf 13960298692)) (lf 8121147479) (lf 878301994572759086)) (node (node (lf 2751782921) (lf 117660227125306) (lf 2751782921) (lf 2751782921)) (node (lf 9076798002144061571270) (lf 7969885246033140170794) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056431) (lf 136352529055828)))) (node (node (node (node (lf 1138821) (lf 6862873421732043227152) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1080969471202066496) (lf 1400875) (lf 1400875)) (node (lf 123159866687640) (lf 972885277557686328) (lf 123159866687640) (lf 123159866687640)) (lf 17249050817)) (node (node (lf 9731956871) (lf 9298167898639304491024) (lf 9731956871) (lf 9731956871)) (node (lf 12617924756) (lf 1004411578487455764) (lf 12617924756) (lf 12617924756)) (lf 1892515) (lf 3547567)) (node (node (lf 48932092846089) (lf 100066027552796) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581247) (lf 74774038741000) (lf 1581247) (lf 1581247)) (lf 16040943823) (lf 927848735286345744)) (node (node (lf 4362346525) (lf 105564793733166) (lf 4362346525) (lf 4362346525)) (node (lf 16174948559) (lf 91263223513124) (lf 16174948559) (lf 16174948559)) (lf 136905775456473) (lf 981891933365026870))) (node (node (node (lf 2483101701) (lf 6420223621556246741008) (lf 2483101701) (lf 2483101701)) (node (lf 303117) (lf 16643981396) (lf 303117) (lf 303117)) (node (lf 68725987057755) (lf 7969885260326791331908) (lf 68725987057755) (lf 68725987057755)) (lf 3260681)) (node (node (lf 936836693155233928) (lf 8855193843688383250456) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023607) (lf 1099000915765919782) (lf 66524816023607) (lf 66524816023607)) (lf 7852564549) (lf 3539291)) (node (node (lf 3959660571) (lf 1080949679992766492) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 118753161674764) (lf 614467) (lf 614467)) (lf 132507124957392) (lf 963859940656201752)) (node (node (lf 15100813457) (lf 1080959575597416494) (lf 15100813457) (lf 15100813457)) (node (lf 1089990970752647314) (lf 107759387836452) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16980599003) (lf 963877535526600768))) (node (node (node (lf 11208351879) (lf 6863008529720864587792) (lf 11208351879) (lf 11208351879)) (node (lf 385065) (lf 1117012562409111636) (lf 385065) (lf 385065)) (node (lf 1135030266232520860) (lf 9003002008747719229510) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178789)) (node (node (lf 1220629) (lf 7896071238244798824472) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1099000917779185732) (lf 103916399648939) (lf 103916399648939)) (lf 16577781927) (lf 3482023)) (node (node (lf 85837127663781805736280084) (lf 8855274917277769089064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575395639430) (lf 127550597431308) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727597867109) (lf 1008913529384468508)) (node (node (lf 96218610196615) (lf 9150449851752004452406) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327672045637) (lf 134148204101668) (lf 64327672045637) (lf 64327672045637)) (lf 1153060609606975708) (lf 16913031292))) (node (node (node (lf 756683911430455428) (lf 8855301925681393827856) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834153) (lf 1004421473286946824) (lf 7583834153) (lf 7583834153)) (lf 141302345441489) (lf 3424567)) (node (node (lf 5838675991) (lf 9298122867041077215256) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 1098997064119550015) (lf 68723570860061) (lf 68723570860061)) (lf 1117024664621449384) (lf 3506557)) (node (node (lf 1319063) (lf 1080956277062533160) (lf 1319063) (lf 1319063)) (node (lf 44535523139655) (lf 7748479269057321205780) (lf 44535523139655) (lf 44535523139655)) (lf 16712130743) (lf 878307492130979886)) (node (node (lf 57727112241161) (lf 9150566947541339553850) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076798001593970114710) (lf 936842188229836842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958111) (lf 1080981571400237142)))) (node (node (node (node (lf 1138823) (lf 8264825971336519286800) (lf 1138823) (lf 1138823)) (node (lf 129204361715851) (lf 8265123235300205346880) (lf 129204361715851) (lf 129204361715851)) (node (lf 136354476007576) (lf 114356457701432) (lf 136354476007576) (lf 136354476007576)) (lf 17248952545)) (node (node (lf 11745222791) (lf 6420169582758764707864) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 1099000914557960212) (lf 31339772796967) (lf 31339772796967)) (lf 1990851) (lf 3293509)) (node (node (lf 84122774184073) (lf 7600923335263932383260) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581121) (lf 7231889363602151653384) (lf 1581121) (lf 1581121)) (lf 16040714415) (lf 1008895936393117712)) (node (node (lf 6509830169) (lf 8265006131814288850990) (lf 6509830169) (lf 6509830169)) (node (lf 16175079633) (lf 93462246801444) (lf 16175079633) (lf 16175079633)) (lf 141303956185305) (lf 878307492936286266))) (node (node (node (lf 4630618117) (lf 7600815242275805528080) (lf 4630618117) (lf 4630618117)) (node (lf 892941) (lf 138552827412566) (lf 892941) (lf 892941)) (node (lf 68725718605853) (lf 9002956971651933814852) (lf 68725718605853) (lf 68725718605853)) (lf 3293461)) (node (node (lf 5570207763) (lf 95667712540696) (lf 5570207763) (lf 5570207763)) (node (lf 35737953443865) (lf 122608834625592) (lf 35737953443865) (lf 35737953443865)) (lf 15638241477) (lf 3440993)) (node (node (lf 10537361547) (lf 9298140883638609985564) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 91266713174028) (lf 1728707) (lf 1728707)) (lf 1990771) (lf 1080971123154092056)) (node (node (lf 352291) (lf 9150593962542034059310) (lf 352291) (lf 352291)) (node (lf 64327403610195) (lf 1098987168514752548) (lf 64327403610195) (lf 64327403610195)) (lf 16846250203) (lf 1008913531800387648))) (node (node (node (lf 1122313) (lf 8264961079325340647440) (lf 1122313) (lf 1122313)) (node (lf 4362461225) (lf 1135030259721961556) (lf 4362461225) (lf 4362461225)) (node (lf 778319) (lf 9002983996548232970314) (lf 778319) (lf 778319)) (lf 3326245)) (node (node (lf 10182981044251920580612) (lf 10201235480) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001260109995) (lf 1004421477716131914) (lf 138001260109995) (lf 138001260109995)) (lf 13282196222757368004648) (lf 3342709)) (node (node (lf 103914654638229) (lf 8855301938875533361192) (lf 103914654638229) (lf 103914654638229)) (node (lf 13893197963) (lf 1044916484390027284) (lf 13893197963) (lf 13893197963)) (lf 139104933028083) (lf 878297596123529256)) (node (node (lf 8486322021408760414342) (lf 8855364996966898057270) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102762974726248130400632852) (lf 7969876236634862157862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1007735) (lf 1008919579315667022))) (node (node (node (lf 1138699) (lf 9664364560) (lf 1138699) (lf 1138699)) (node (lf 11289920813158002606098) (lf 122606686879756) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 843877) (lf 3277113)) (node (node (lf 12282175639) (lf 9298275989428408090648) (lf 12282175639) (lf 12282175639)) (node (lf 8389107741) (lf 1099000919389798492) (lf 8389107741) (lf 8389107741)) (lf 16040943787) (lf 3408255)) (node (node (lf 1269911) (lf 8855446054063609479208) (lf 1269911) (lf 1269911)) (node (lf 131405666967751) (lf 7969876226739257507860) (lf 131405666967751) (lf 131405666967751)) (lf 2039929) (lf 963877534318641198)) (node (node (lf 31338833158153) (lf 12885590080) (lf 31338833158153) (lf 31338833158153)) (node (lf 48934106603545) (lf 9003001993354556440618) (lf 48934106603545) (lf 48934106603545)) (lf 8658067577) (lf 1080983770423492698)))) (node (node (node (node (lf 1204363) (lf 6198808649475800924176) (lf 1204363) (lf 1204363)) (node (lf 1053944578863022218) (lf 9298167925027583557696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510733439131) (lf 118754504278072) (lf 121510733439131) (lf 121510733439131)) (lf 3195139)) (node (node (lf 5435957261) (lf 8264843990133075312664) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 122608834625572) (lf 100617327796375) (lf 100617327796375)) (lf 1876069) (lf 3359055)) (node (node (lf 119307280490633) (lf 8855301932278463594524) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115624304800) (lf 91262015537164) (lf 106115624304800) (lf 106115624304800)) (lf 7584211049) (lf 878287699444989976)) (node (node (lf 10805813401) (lf 11677630510) (lf 10805813401) (lf 10805813401)) (node (lf 1080987069898670224) (lf 118753161838628) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1121531563521933528) (lf 963877535123947578))) (node (node (node (lf 10000343173) (lf 6715398548333900709904) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (node (lf 68725718556701) (lf 9003002007648207601732) (lf 68725718556701) (lf 68725718556701)) (lf 3490073)) (node (node (lf 12013707411) (lf 9297942723055982067736) (lf 12013707411) (lf 12013707411)) (node (lf 11511056563710617518104) (lf 14966161464) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 7047274535) (lf 3539297)) (node (node (lf 14698111123) (lf 7084333443002902364200) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 118753161838604) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16577896691) (lf 878297595318222876)) (node (node (lf 1466531) (lf 9298276001523035996206) (lf 1466531) (lf 1466531)) (node (lf 64327135158341) (lf 972892974139195428) (lf 64327135158341) (lf 64327135158341)) (lf 2072701) (lf 1135014321366990912))) (node (node (node (lf 84122371432583) (lf 7084387473004291375120) (lf 84122371432583) (lf 84122371432583)) (node (lf 7583686673) (lf 9150666042126304673878) (lf 7583686673) (lf 7583686673)) (node (lf 1827023) (lf 9003002014245277368400) (lf 1827023) (lf 1827023)) (lf 3326247)) (node (node (lf 10268876947) (lf 136349643374616) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150619963546) (lf 1098992666072973375) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 136905372803301) (lf 3506553)) (node (node (lf 990895282651873428) (lf 123156577386536) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14832722117) (lf 9002776801278559600660) (lf 14832722117) (lf 14832722117)) (lf 16980582645) (lf 107213658685480)) (node (node (lf 31338833174565) (lf 9298239977124063477814) (lf 31338833174565) (lf 31338833174565)) (node (lf 103367511432038939215151126) (lf 846770192461004842) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105583) (lf 117660831105108))) (node (node (node (lf 11476885643) (lf 8265069165716397735952) (lf 11476885643) (lf 11476885643)) (node (lf 16308953267) (lf 122609640030220) (lf 16308953267) (lf 16308953267)) (lf 1892581) (lf 3506491)) (node (node (lf 12282159239) (lf 7084333436405832597532) (lf 12282159239) (lf 12282159239)) (node (lf 12953559197) (lf 74769206706184) (lf 12953559197) (lf 12953559197)) (lf 1957999) (lf 878294295977984016)) (node (node (lf 1564823) (lf 6863008546213539004462) (lf 1564823) (lf 1564823)) (node (lf 8781650092566125297806) (lf 7748569341049868779540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66527500640313) (lf 1116999921649516590)) (node (node (lf 7046897705) (lf 131954281152576) (lf 7046897705) (lf 7046897705)) (node (lf 66526963769429) (lf 7748479285549995622450) (lf 66526963769429) (lf 66526963769429)) (lf 8658034801) (lf 1117015865977405536))))) (node (node (node (node (node (lf 155655) (lf 5756068777307456864272) (lf 155655) (lf 155655)) (node (lf 15570641062) (lf 963875879145603136) (lf 15570641062) (lf 15570641062)) (node (lf 136903762043033) (lf 972880879511109688) (lf 136903762043033) (lf 136903762043033)) (lf 17249050873)) (node (node (lf 5301739535) (lf 9298140877041540218896) (lf 5301739535) (lf 5301739535)) (node (lf 16443220147) (lf 1004400583371014164) (lf 16443220147) (lf 16443220147)) (lf 1925351) (lf 3440961)) (node (node (lf 31337759285257) (lf 9150368772665060474908) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 936823494652755976) (lf 516155) (lf 516155)) (lf 16175194343) (lf 864780748316999696)) (node (node (lf 1318945) (lf 7084387489496965791790) (lf 1318945) (lf 1318945)) (node (lf 62127843434513) (lf 8560280123490093989908) (lf 62127843434513) (lf 62127843434513)) (lf 113643749955257345633878072) (lf 927848737836482614))) (node (node (node (lf 1089541) (lf 8264843985735028801552) (lf 1089541) (lf 1089541)) (node (lf 892971) (lf 14362001492) (lf 892971) (lf 892971)) (node (lf 9224371956382669815962) (lf 7748515319844572790844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3350935)) (node (node (lf 936836693155233928) (lf 756688305919426584) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653868811560468630) (lf 14966161444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852630117) (lf 3359067)) (node (node (lf 972865490711134344) (lf 136349911810076) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1597507) (lf 108856349065228) (lf 1597507) (lf 1597507)) (lf 132507192074449) (lf 13087473688)) (node (node (lf 12953329817) (lf 9150512897748741242926) (lf 12953329817) (lf 12953329817)) (node (lf 1089990970954113218) (lf 909834881834975268) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8255135803) (lf 927848738507571264))) (node (node (node (lf 4765048839) (lf 8855220860888101011472) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 8855446074954330406990) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980386013) (lf 7969939304621831503942) (lf 16980386013) (lf 16980386013)) (lf 3359007)) (node (node (lf 14161240211) (lf 7896044216647034552344) (lf 14161240211) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 1004418178778546244) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16040911047) (lf 3260777)) (node (node (lf 1286173) (lf 9150368779262130241576) (lf 1286173) (lf 1286173)) (node (lf 1035945575865442498) (lf 108858899480588) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16309182643) (lf 107212853379100)) (node (node (lf 88859811084653856798556166) (lf 864791189650931766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327403610181) (lf 1098997064119549988) (lf 64327403610181) (lf 64327403610181)) (lf 114852675792886373586534460) (lf 15033983072))) (node (node (node (lf 92919001325701) (lf 864770298930003984) (lf 92919001325701) (lf 92919001325701)) (node (lf 925761) (lf 122604673400840) (lf 925761) (lf 925761)) (node (lf 106390194929471084095471648) (lf 1098997064119713880) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309875)) (node (node (lf 702645114753925252) (lf 8265105198911463276568) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723839311931) (lf 1099000918718709842) (lf 68723839311931) (lf 68723839311931)) (lf 1080992019110461608) (lf 3391869)) (node (node (lf 221199) (lf 9150512894450206359592) (lf 221199) (lf 221199)) (node (lf 14765605060) (lf 972858889278521364) (lf 14765605060) (lf 14765605060)) (lf 8121147447) (lf 837765199141748782)) (node (node (lf 7046766631) (lf 123157785346106) (lf 7046766631) (lf 7046766631)) (node (lf 8191327264458147414166) (lf 891806191956049962) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056415) (lf 138551552344148)))) (node (node (node (node (lf 1204357) (lf 7084234350616960499728) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 1135012667535818816) (lf 3959808043) (lf 3959808043)) (node (lf 1117015867454570648) (lf 1098986069003108408) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 17249018097)) (node (node (lf 11745239183) (lf 9150666003643397701648) (lf 11745239183) (lf 11745239183)) (node (lf 16376103090) (lf 1004413777510744084) (lf 16376103090) (lf 16376103090)) (lf 1990891) (lf 3178821)) (node (node (lf 84628054144109948558278664) (lf 8855256896282189807644) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564859) (lf 1098953083654012936) (lf 1564859) (lf 1564859)) (lf 16040943791) (lf 107212048072720)) (node (node (lf 6509830173) (lf 7600923345159537033262) (lf 6509830173) (lf 6509830173)) (node (lf 14027448465) (lf 972868784883023908) (lf 14027448465) (lf 14027448465)) (lf 141303956283625) (lf 1008913531129298998))) (node (node (node (lf 4630585349) (lf 6862945479326081286160) (lf 4630585349) (lf 4630585349)) (node (lf 892965) (lf 123159664394326) (lf 892965) (lf 892965)) (node (lf 53332555816989) (lf 9002947964452679057476) (lf 53332555816989) (lf 53332555816989)) (lf 3293449)) (node (node (lf 114359947894920) (lf 9150341748868272947224) (lf 114359947894920) (lf 114359947894920)) (node (lf 31339772715033) (lf 1099000916571226162) (lf 31339772715033) (lf 31339772715033)) (lf 7852564517) (lf 3318163)) (node (node (lf 6107144219) (lf 1116978477548601372) (lf 6107144219) (lf 6107144219)) (node (lf 1614019) (lf 127550328438796) (lf 1614019) (lf 1614019)) (lf 140753663541456) (lf 963877532842246168)) (node (node (lf 15101075617) (lf 1135002771931168814) (lf 15101075617) (lf 15101075617)) (node (lf 8929206034056095482002) (lf 1098986069003108388) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980598971) (lf 981890282822516800))) (node (node (node (lf 13355835527) (lf 7084369458605781860368) (lf 13355835527) (lf 13355835527)) (node (lf 532527) (lf 1135026961187029076) (lf 532527) (lf 532527)) (node (lf 794719) (lf 1098987168515063878) (lf 794719) (lf 794719)) (lf 3195173)) (node (node (lf 46730922074131) (lf 8265006119719660945432) (lf 46730922074131) (lf 46730922074131)) (node (lf 103916399583387) (lf 1004417079401119814) (lf 103916399583387) (lf 103916399583387)) (lf 15503777959) (lf 3178869)) (node (node (lf 85837127663781805736280076) (lf 105564391079976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466157489704943750) (lf 134148204101644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68727597867093) (lf 1080971123422527516)) (node (node (lf 127005338443943) (lf 9298023804341949300790) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995510293) (lf 7969759143044550311974) (lf 51132995510293) (lf 51132995510293)) (lf 1153060609606975676) (lf 113262784577614))) (node (node (node (lf 756688309476966532) (lf 9150449830861283524624) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7583637521) (lf 1099000913752653832) (lf 7583637521) (lf 7583637521)) (lf 9445746397716005191840) (lf 3506487)) (node (node (lf 5838921751) (lf 8855446045267516456984) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 1099000919121363032) (lf 4362575901) (lf 4362575901)) (lf 1925227) (lf 3539325)) (node (node (lf 1319055) (lf 1134999473396285480) (lf 1319055) (lf 1319055)) (node (lf 61028331806795) (lf 9002857866071852417044) (lf 61028331806795) (lf 61028331806795)) (lf 16577880279) (lf 13087653934)) (node (node (lf 3825541157) (lf 8855446063959214129210) (lf 3825541157) (lf 3825541157)) (node (lf 1777753) (lf 7969939289228668715050) (lf 1777753) (lf 1777753)) (lf 1958079) (lf 1117010368419266646)))) (node (node (node (node (lf 1204359) (lf 8855121781696298680336) (lf 1204359) (lf 1204359)) (node (lf 837765199679471754) (lf 9298140903429819285568) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1794139) (lf 1098992666072973368) (lf 1794139) (lf 1794139)) (lf 17248952513)) (node (node (lf 13892968591) (lf 7084252369413516525592) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 14965735460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990819) (lf 3342661)) (node (node (lf 119307280507029) (lf 864776895999770652) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575929) (lf 765686710691774472) (lf 4362575929) (lf 4362575929)) (lf 8855513644349823500462) (lf 1008913528579162128)) (node (node (lf 4362346513) (lf 8855301942174068244526) (lf 4362346513) (lf 4362346513)) (node (lf 15101206673) (lf 936842186350477348) (lf 15101206673) (lf 15101206673)) (lf 9445854497302812360920) (lf 13087752250))) (node (node (node (lf 2483200005) (lf 8264898028930557345808) (lf 2483200005) (lf 2483200005)) (node (lf 4093943821) (lf 123159932829786) (lf 4093943821) (lf 4093943821)) (node (lf 68725987057749) (lf 8560262135479863541828) (lf 68725987057749) (lf 68725987057749)) (lf 3326229)) (node (node (lf 5570453523) (lf 7600842268271616311320) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 122609640030264) (lf 66524816023593) (lf 66524816023593)) (lf 16443547845) (lf 3473761)) (node (node (lf 12550643867) (lf 8855446047466539712540) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 93462246801420) (lf 1613893) (lf 1613893)) (lf 7852679251) (lf 1116999920173121560)) (node (node (lf 417827) (lf 9298167915131978907694) (lf 417827) (lf 417827)) (node (lf 48933972369429) (lf 945866977925742628) (lf 48933972369429) (lf 48933972369429)) (lf 16846250171) (lf 1080971125838446656))) (node (node (node (lf 9739988966106397196292) (lf 8855256889685120040976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154452497) (lf 1135039055815114836) (lf 3154452497) (lf 3154452497)) (node (lf 1843423) (lf 9003002010946742485066) (lf 1843423) (lf 1843423)) (lf 3162407)) (node (node (lf 10182981046450943836164) (lf 117657945423896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010609527555859234970) (lf 1099000918181838922) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 136905372803303) (lf 3375481)) (node (node (lf 121508719730837) (lf 9150449844055423057960) (lf 121508719730837) (lf 121508719730837)) (node (lf 14698504331) (lf 81371108507668) (lf 14698504331) (lf 14698504331)) (lf 16712114419) (lf 878301994170105896)) (node (node (lf 8486322024707295297670) (lf 963870381587464246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762974726248130400518164) (lf 7969939287029645459494) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 115457138689183988937637950) (lf 1080977173353726030))) (node (node (node (lf 2885787659) (lf 123154966773776) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357025861650) (lf 14965735436) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 942181) (lf 3309881)) (node (node (lf 14429659287) (lf 8043537106642709839900) (lf 14429659287) (lf 14429659287)) (node (lf 12953559227) (lf 127558314983528) (lf 12953559227) (lf 12953559227)) (lf 16846250155) (lf 3506559)) (node (node (lf 1269903) (lf 9150593959243499175976) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 8117450179329202356244) (lf 131405532717255) (lf 131405532717255)) (lf 66528306077785) (lf 981891932828155950)) (node (node (lf 57728185999397) (lf 117660629778496) (lf 57728185999397) (lf 57728185999397)) (node (lf 66526963769431) (lf 1098971775352274986) (lf 66526963769431) (lf 66526963769431)) (lf 8658067569) (lf 1117012567442522202)))) (node (node (node (node (lf 1597579) (lf 6420169578360718196752) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 9150666030031676768320) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956933029675210) (lf 1098997064119550008) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3219847)) (node (node (lf 5435957257) (lf 9150287705672744402968) (lf 5435957257) (lf 5435957257)) (node (lf 855784546461073558) (lf 122609640030244) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315726437) (lf 3424597)) (node (node (lf 119307817394313) (lf 113260167282716) (lf 119307817394313) (lf 119307817394313)) (node (lf 140750441922748) (lf 93461307228172) (lf 140750441922748) (lf 140750441922748)) (lf 7584194665) (lf 878297595049787416)) (node (node (lf 10805813393) (lf 123156980039726) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 127550328602660) (lf 1728595) (lf 1728595)) (lf 1153058410315186392) (lf 1008913531397734458))) (node (node (node (lf 13221568645) (lf 6862972500923845558288) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 138553498501216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101305051) (lf 1044942872938086468) (lf 15101305051) (lf 15101305051)) (lf 3375389)) (node (node (lf 14161191059) (lf 7084369463003828371480) (lf 14161191059) (lf 14161191059)) (node (lf 11511308769138242404392) (lf 134155384815672) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 6912794663) (lf 3162467)) (node (node (lf 12550627467) (lf 95668786282536) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 7248216076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16846332147) (lf 864780749122306076)) (node (node (lf 10773348921001831055364) (lf 7084387493895012302902) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 46734814781461) (lf 1044950569250865188) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792889672658419804) (lf 13826023502))) (node (node (node (lf 92918464454791) (lf 8264979093723850162192) (lf 92918464454791) (lf 92918464454791)) (node (lf 532521) (lf 9298167939321234718810) (lf 532521) (lf 532521)) (node (lf 1843297) (lf 1098992666073202768) (lf 1843297) (lf 1843297)) (lf 3359023)) (node (node (lf 86321931657349) (lf 138548666662936) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227823600260169882) (lf 1099000918584492112) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 132506789388457) (lf 3539321)) (node (node (lf 990895282853224596) (lf 131952670539816) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 14832771269) (lf 7231925398996240449556) (lf 14832771269) (lf 14832771269)) (lf 16712114405) (lf 1008913530189774888)) (node (node (lf 22542605918217) (lf 105565599039546) (lf 22542605918217) (lf 22542605918217)) (node (lf 103367511432038939215052822) (lf 972870983906426922) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105567) (lf 119859854393428))) (node (node (node (lf 13624500363) (lf 981863889644453904) (lf 13624500363) (lf 13624500363)) (node (lf 16308986035) (lf 122610042732556) (lf 16308986035) (lf 16308986035)) (lf 1925349) (lf 3522875)) (node (node (lf 14429642887) (lf 95667980976156) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 972852292208394248) (lf 16980123837) (lf 16980123837)) (lf 7584211023) (lf 783715955024183312)) (node (node (lf 1826967) (lf 7084369475098456277038) (lf 1826967) (lf 1826967)) (node (lf 8781650092016033906830) (lf 9002947938064399990804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 113643749955258445950943320) (lf 1135014320159031342)) (node (node (lf 7046766601) (lf 136352327729216) (lf 7046766601) (lf 7046766601)) (node (lf 53332287332377) (lf 7748515314347014651954) (lf 53332287332377) (lf 53332287332377)) (lf 8658034785) (lf 1135030264486920288))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6420151563962208682000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127554691580040) (lf 981890277923520576) (lf 127554691580040) (lf 127554691580040)) (node (lf 136904298930329) (lf 103361341259832) (lf 136904298930329) (lf 136904298930329)) (lf 17249050865)) (node (node (lf 5301985295) (lf 8855446040869469945872) (lf 5301985295) (lf 5301985295)) (node (lf 16443138197) (lf 122605479067668) (lf 16443138197) (lf 16443138197)) (lf 1990887) (lf 3506497)) (node (node (lf 48929945329673) (lf 9297942725255005323292) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 972852292208590856) (lf 516151) (lf 516151)) (lf 16175194319) (lf 878307490117713936)) (node (node (lf 2214830105) (lf 8855274920576303972398) (lf 2214830105) (lf 2214830105)) (node (lf 62128917192721) (lf 9003001981259928535060) (lf 62128917192721) (lf 62128917192721)) (lf 136905775554793) (lf 107214598209590))) (node (node (node (lf 872488965) (lf 8855139796094808195088) (lf 872488965) (lf 872488965)) (node (lf 2885984269) (lf 15033172052) (lf 2885984269) (lf 2885984269)) (node (lf 1810525) (lf 9002893916859104002108) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 114358941237384) (lf 7895963151853741735960) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953558569) (lf 134155384815652) (lf 35737953558569) (lf 35737953558569)) (lf 7315693637) (lf 3391835)) (node (node (lf 972865490711117960) (lf 981870486714220572) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 565315) (lf 111055640756236) (lf 565315) (lf 565315)) (lf 141303419314385) (lf 927848735823216664)) (node (node (lf 15100813465) (lf 981880382318870574) (lf 15100813465) (lf 15100813465)) (node (lf 981902380672499858) (lf 972885277557686308) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980599027) (lf 105564055699520))) (node (node (node (lf 11208302727) (lf 9150368766067990708240) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260750) (lf 1008923970718318676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101304989) (lf 9002956972751445442630) (lf 15101304989) (lf 15101304989)) (lf 3490079)) (node (node (lf 14161436819) (lf 9150422813661565763608) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1004421477313478724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040911015) (lf 3285391)) (node (node (lf 33537050976269) (lf 7084369471799921393704) (lf 33537050976269) (lf 33537050976269)) (node (lf 963883583311200390) (lf 114356457701388) (lf 963883583311200390) (lf 963883583311200390)) (lf 9224480056519836713138) (lf 963877533110681628)) (node (node (lf 88859811120682653817520134) (lf 8265006136212335362102) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933972254741) (lf 127550597431332) (lf 48933972254741) (lf 48933972254741)) (lf 139105067049149) (lf 16107724912))) (node (node (node (lf 92919001391241) (lf 8043645186436697161744) (lf 92919001391241) (lf 92919001391241)) (node (lf 925713) (lf 122604673761288) (lf 925713) (lf 925713)) (node (lf 106390194929471083827036192) (lf 1098999263142969436) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3326259)) (node (node (lf 1237015) (lf 8855401009271242670104) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 1004423677678944344) (lf 4094124061) (lf 4094124061)) (lf 1117020816129425576) (lf 3416479)) (node (node (lf 86441664369572614215221262) (lf 981877083783987240) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14765654212) (lf 1098959680723943444) (lf 14765654212) (lf 14765654212)) (lf 16712130803) (lf 878304193596047406)) (node (node (lf 31338833174537) (lf 131953878499386) (lf 31338833174537) (lf 31338833174537)) (node (lf 9076798002144061571222) (lf 7969903260431649685546) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023663) (lf 981902379597906006)))) (node (node (node (node (lf 1335429) (lf 83572547584016) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 8265105220901695832128) (lf 102816082649227) (lf 102816082649227)) (node (lf 136354006220952) (lf 972891874627551288) (lf 136354006220952) (lf 136354006220952)) (lf 17249018081)) (node (node (lf 13892722831) (lf 9298239956233342550032) (lf 13892722831) (lf 13892722831)) (node (lf 16376021140) (lf 1004418175557320724) (lf 16376021140) (lf 16376021140)) (lf 1925315) (lf 3195205)) (node (node (lf 84628054252200188107210772) (lf 7084387479601361141788) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564855) (lf 8560036922513145774088) (lf 1564855) (lf 1564855)) (lf 16040911055) (lf 963877532305375248)) (node (node (lf 2214797329) (lf 864786791604420654) (lf 2214797329) (lf 2214797329)) (node (lf 123709085573265) (lf 1044926379994693668) (lf 123709085573265) (lf 123709085573265)) (lf 141303956283609) (lf 1116999922186387510))) (node (node (node (lf 1409392645) (lf 7084306408210998558736) (lf 1409392645) (lf 1409392645)) (node (lf 499725) (lf 131955757547606) (lf 499725) (lf 499725)) (node (lf 68725718605909) (lf 7969939303522319876164) (lf 68725718605909) (lf 68725718605909)) (lf 3326217)) (node (node (lf 1204243) (lf 6862972505321892069400) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 122608163455032) (lf 66524279136297) (lf 66524279136297)) (lf 6778560549) (lf 3375457)) (node (node (lf 6107389979) (lf 1134992876326518812) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 7248052236) (lf 1630403) (lf 1630403)) (lf 1153054011731804368) (lf 981891931351760920)) (node (node (lf 303139) (lf 9298140893534214635566) (lf 303139) (lf 303139)) (node (lf 51133264076883) (lf 972886377069330468) (lf 51133264076883) (lf 51133264076883)) (lf 16846315739) (lf 981891934036115520))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (node (lf 385041) (lf 1080987063388209236) (lf 385041) (lf 385041)) (node (lf 778331) (lf 9002947967751213940810) (lf 778331) (lf 778331)) (lf 3260709)) (node (node (lf 46731190542357) (lf 8855301930079440338968) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393259) (lf 122608834936902) (lf 138001394393259) (lf 138001394393259)) (lf 1908841) (lf 3277173)) (node (node (lf 85837127663780156267462668) (lf 7896071247040891846696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12175328519692063694914) (lf 909808493555646484) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 13724918087124272316500) (lf 1116999920441557020)) (node (node (lf 100616656707719) (lf 131953610063926) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045589) (lf 1044926379994841126) (lf 64327672045589) (lf 64327672045589)) (lf 1153060609606779068) (lf 963883583041880142))) (node (node (node (lf 756688309946753158) (lf 9298023783451228373008) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7583834129) (lf 122605478772748) (lf 7583834129) (lf 7583834129)) (lf 9445746397716005126304) (lf 3178809)) (node (node (lf 10268893331) (lf 9150593950447406153752) (lf 10268893331) (lf 10268893331)) (node (lf 8389140541) (lf 122610311331932) (lf 8389140541) (lf 8389140541)) (lf 7315742795) (lf 3359103)) (node (node (lf 1564833) (lf 8855401018067335692328) (lf 1564833) (lf 1564833)) (node (lf 61028197556295) (lf 7674728321559367811092) (lf 61028197556295) (lf 61028197556295)) (lf 16577880247) (lf 927848737299611694)) (node (node (lf 2751766537) (lf 9150593969139103825978) (lf 2751766537) (lf 2751766537)) (node (lf 53332287348821) (lf 8560262121186212380714) (lf 53332287348821) (lf 53332287348821)) (lf 9445859000902036996286) (lf 1135024766928781398)))) (node (node (node (node (lf 1335431) (lf 9150269686876188377104) (lf 1335431) (lf 1335431)) (node (lf 1053944579064422562) (lf 8855446067257749012544) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 104576584825608357357961242) (lf 972892974139195448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17248821441)) (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 122608163455012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1597603) (lf 3293511)) (node (node (lf 119307280507017) (lf 8043645193033766928412) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543137) (lf 81366276538380) (lf 4362543137) (lf 4362543137)) (lf 1974385) (lf 1080971122617221136)) (node (node (lf 6509830161) (lf 9150449847353957941294) (lf 6509830161) (lf 6509830161)) (node (lf 16174948497) (lf 972870983906312228) (lf 16174948497) (lf 16174948497)) (lf 1153058410315284712) (lf 927848738104918074))) (node (node (node (lf 4630683653) (lf 8855193839290336739344) (lf 4630683653) (lf 4630683653)) (node (lf 7315365925) (lf 136354072559706) (lf 7315365925) (lf 7315365925)) (node (lf 53332555767837) (lf 972885278900027460) (lf 53332555767837) (lf 53332555767837)) (lf 3375385)) (node (node (lf 10134659219) (lf 8264925054926368129048) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 118760074313784) (lf 66524816023577) (lf 66524816023577)) (lf 134155989721284) (lf 3490145)) (node (node (lf 14698127515) (lf 9150593952646429409308) (lf 14698127515) (lf 14698127515)) (node (lf 1459221260487139394) (lf 972870983906312204) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 7852679219) (lf 1135014318682636312)) (node (node (lf 1368227) (lf 9150666020136072118318) (lf 1368227) (lf 1368227)) (node (lf 51132995625029) (lf 1044949469739221028) (lf 51132995625029) (lf 51132995625029)) (lf 16846119099) (lf 1116999922857476160))) (node (node (node (lf 9740061023700435124228) (lf 9150404794865009737744) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362461201) (lf 8855446079352376918102) (lf 4362461201) (lf 4362461201)) (node (lf 1827035) (lf 1098989367538319434) (lf 1827035) (lf 1827035)) (lf 3211559)) (node (node (lf 10182981046451145187332) (lf 123155503644696) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9224227824150620029098) (lf 1004418179583852624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 132506789404841) (lf 3424633)) (node (node (lf 990879889489084564) (lf 113260972589096) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634058124478159274122) (lf 1098959680723779604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980549875) (lf 13087604776)) (node (node (lf 1384489) (lf 8855446061760190873654) (lf 1384489) (lf 1384489)) (node (lf 1761367) (lf 8560262118987189125158) (lf 1761367) (lf 1761367)) (lf 2105595) (lf 1117005970372755534))) (node (node (node (lf 5033271307) (lf 131951059927056) (lf 5033271307) (lf 5033271307)) (node (lf 12550856883) (lf 122608700391436) (lf 12550856883) (lf 12550856883)) (lf 942183) (lf 3359035)) (node (node (lf 12282159251) (lf 8855193845887406506012) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 134155384815724) (lf 12685107357) (lf 12685107357)) (lf 15772246187) (lf 3539327)) (node (node (lf 1826971) (lf 9298167911833444024360) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125297862) (lf 8560172037099036901396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528306077753) (lf 1008913530592428078)) (node (node (lf 57727112224777) (lf 119859653066816) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332287348761) (lf 972875381952938034) (lf 53332287348761) (lf 53332287348761)) (lf 8658067553) (lf 1135026965952036954)))) (node (node (node (node (lf 1335443) (lf 6715317483540607893520) (lf 1335443) (lf 1335443)) (node (lf 352293) (lf 123159127523406) (lf 352293) (lf 352293)) (node (lf 8191345281055680184474) (lf 1098999263142838328) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260675)) (node (node (lf 114908697059465) (lf 6715371531134182948888) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974220161190) (lf 122610042732580) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7852597349) (lf 3408215)) (node (node (lf 720660063086346376) (lf 117658213859356) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1153027620231151776) (lf 3758391308) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7584194641) (lf 878301993096364056)) (node (node (lf 12953329821) (lf 131953073193006) (lf 12953329821) (lf 12953329821)) (node (lf 50033618231379) (lf 7248216100) (lf 50033618231379) (lf 50033618231379)) (lf 1153058410180968664) (lf 1080971125435793466))) (node (node (node (lf 13221666949) (lf 7084333429808762830864) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 136355548954736) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709890977949) (lf 9003056050843736145988) (lf 123709890977949) (lf 123709890977949)) (lf 3391773)) (node (node (lf 12013723795) (lf 8855256894083166552088) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 1004410481660166204) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 16040927463) (lf 3342691)) (node (node (lf 14698111115) (lf 783718699776720936) (lf 14698111115) (lf 14698111115)) (node (lf 125357547602052) (lf 103361341259788) (lf 125357547602052) (lf 125357547602052)) (lf 16443662547) (lf 878307490923020316)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (node (lf 64327135158293) (lf 115455969345572) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658419772) (lf 1597524))) (node (node (node (lf 92919001325703) (lf 8855274904083629555728) (lf 92919001325703) (lf 92919001325703)) (node (lf 335889) (lf 9150666047623862812768) (lf 335889) (lf 335889)) (node (lf 106390194929471084095537232) (lf 8560262143176444936274) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162419)) (node (node (lf 10537345173) (lf 963853888913047576) (lf 10537345173) (lf 10537345173)) (node (lf 1548349) (lf 1004421478253002834) (lf 1548349) (lf 1548349)) (lf 136904835899561) (lf 3187075)) (node (node (lf 270363) (lf 136350717116456) (lf 270363) (lf 270363)) (node (lf 120960239354052) (lf 7748434233061047418900) (lf 120960239354052) (lf 120960239354052)) (lf 1135043461982863588) (lf 1080971124227833896)) (node (node (lf 57727112241189) (lf 864793388674187322) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311441748167) (lf 93465736577066) (lf 119311441748167) (lf 119311441748167)) (lf 2105535) (lf 123158389325908))) (node (node (node (lf 1946296333) (lf 1134986279256752144) (lf 1946296333) (lf 1946296333)) (node (lf 133603213598867) (lf 127558314950668) (lf 133603213598867) (lf 133603213598867)) (lf 1990885) (lf 3350935)) (node (node (lf 14429905047) (lf 783712102706954268) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 74774038544392) (lf 16980091037) (lf 16980091037)) (lf 7584210991) (lf 878297594512916496)) (node (node (lf 1564815) (lf 8264961095818015064110) (lf 1564815) (lf 1564815)) (node (lf 1712209) (lf 7969939277134040809492) (lf 1712209) (lf 1712209)) (lf 113643749955258445950812216) (lf 878304194132918326)) (node (node (lf 57728185999369) (lf 138551351017536) (lf 57728185999369) (lf 57728185999369)) (node (lf 66526426865689) (lf 9002893911361545863218) (lf 66526426865689) (lf 66526426865689)) (lf 8658034753) (lf 1117024662070427760))))))
set_option maxRecDepth 524288 in
private def p18297 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1afe36386ce8ce71b1c33946718dc219c223cc6df08f1105e36f84168bab1bdc2ea46bd8de61752324c6f50ba9191e37785d488f31af423c46458d7e11e20b3c64702cd188e32481668c3f19140b340078c46001a30dc61f000d186630d8006882f186400342c5860a0b12163c305058d0b2618282c887bb113c20b43db88a20f6a1b8c45107b90d3e229837086570cac1a74463889a118a22fc44d08bd1186226846087830f1c1e04cd18332334219fc32d067d0c8e0d68322997b06dc65e4ca388b2328a4e5c1b9139532de1868cb699830ccc6604ce98352324264bc545192d0cf6193833c98f7012463d434386520d0a57fc31115fd32ee2598c6a848b0c44122437d88b60df210ac1b9042908660dc8218842f06e410b441d88ae10721abc33106ad0de622d837886ef116c1bb429f861e0a7a151c30f05450a9618782a4874b0ccc1d242dd861a0b7216bc30d05ad0b5618682d483a706dc0e941d5836e075210dc1b904350eb619983ac874f0ccc1d3434b865e0d2a1f5c45907d50fa622c83e887cf11641f3429d861e0a72150c30f05410a060dd8280843b06e410e4349865e0d221a2c32f06890d1e197834687570ccc1d543e388b20f8a1f2c45907c90c76185831c86370c2c18d446d88aa11b2212c4570849108622b8420883f115c20f442388ae108a237c45508dd0d36197834c995f0ccc65d4955837232ba24bc49712a931de22c8c7698370c3c60d4ce7821e339635986398db218e264fcc9f06751a8e35c86a28cd71b643354ce38a1214a2670c1a30155337e2a7833b19bb1a4c3684cdb833e0c8266cc1a50641335e31986d0869b0144266834c8127024c048802286770c9c19d4cd5891200640e84cd3861e15ac07982a099a311343018462999b097c130886a96ff180c1fe8437019e227c31f8ccc96e72dcc1d983c9078a2dc25b9cb7f077e0eec5b94b7f96fe0f446174ccf8622023457f4ccd83160b8c665c12b029530c61e883bf1861332609f80890305331e2fe845118760e7c35286a70de21b9c357869f193605841ed4cc58bfa0fec21b889f031a1aec0a586438d16190a61dc12f0b4a0e7c20b4c398346047a233c44d08cd0cfe01e833e91cb0ffc1fd83f111c930ce28285030931251e18780f3053922f635986d78db21b5a44fc44d031a10dc23142af855e22f445082ab113d22f615b82b1128d0abe15c82af056a22f25bccb7918720ed46194b87970e30ec1de8c6091a30c9c01b80d3193e0cea456c8d11159330e5498ae5077a2b2a5b6cb6d18520ef461349cb866213dc24c4955891200640e942d9861a0b624a4c16902e6047a468c8d105660aa44a448d192aa0ab44e548c182e205f408f48ad918222b415388d0998302f41d54cbf88b211542064cbd808e074a65dc45708b20e92265c4cb098e17ba139c1b504e532e60cd811e996f16b416c43a986660ea2316c6ad0c5932d60d18124996700ec08d806c99630cbc2608348863f0c2c0d282fd063d0b6e18682da995f13dc03e821a84930c441244cad8616067c18d4cab8942134a654c5110a1a1262653c3f907ee28ea191c617064532964d089fd04ae21e2651c0f507cd1a4e3568692994305a40b981248c671ab43194c9f8d2a18d633f8634993b121424385b8984313346104c9b87f6118a64cc617035a0c82648c08d015131063058320975b17e418c465f83520c822d3c5a70c0a17ba252c1ab192111c630b8470815b1b7c32f40a7815a05b4053447188aa06b42384127824e12b42548c40824f2eac2528bac8247048c0b58126992f031c1d64295860e0a5264ac6290d1d324e01683388cbb1bc432e463f8d6216a6373863e80e3100403845a78b52169c24c4c91811a02aa647c4f10a2907460db81d0984306dc6104c8d861618441914c8b86160c8a1bdc45b012a0dea644c6870d6f1ae435b4c8781e60694092415d811a06a4051415b82b605a40ae4c85894606f21a1c4bd008a0d0a641c1390045320602b8c7f8c9a18a637086288b3f1424296459b8b3e17642cd4c7d835e07dc0de4c7b890211ec1a44c79834a04825eec21f17b9306e2b880ff05412cee60d8b9b04722cea19ec4ab006e0f4419e4c778ae203fc1f34c75831a059c23186450de21aba639c64f0c631b1c31845878b0e16342f74c6f8c761ae436d4b0b82da05ac12485e705452bfe284824880e30c1c0748565052e160c33486f10da901be037822d04562bfa037cafb04662c2a004c071001201ba298c45508e114ae2c585930bdd02e629585db0a61000e001800118dd02de05c80b703050dee289837a848f0c441234c7188b6144c1be4c6f8a6e09ca361c0f3023d196e22d837a8c4b189432d46978d5a1a5a34cc6df0d31198e07a81828c3b187436146218c42198a32bc6570dc21982636c6e10cad090e18882428cab1b7c32a4c6b865a0cfa07ec0f901fa008a078c0f101de008a190c30b0641308602881d2979719dc37886e2970301740318022967308b4115821f16712cc65e1823316552c065e58233166123a61fe83fb07de23a257cc5210a3e30823dac1b7003212240ea47178e2e1ed4383825b0ed51c5e57c877904ae1c5a57cc25904de1bfa025c04b009e060a1e0c3b107822e02013cc6b15f2009c0158b1695f331ac580803115f131ae014802f006a2bea634c1990631) (ReplayFast.packedGroup 6 0x92410082b9027628f446e83a913a104ee1bf813b1242342c029889706fe0ea4485413b9a16014c09d89e5137e230c1d4c2b1195904ee10585a31a5619dc37183a9087204ea1d4c5c30b822d242bb8b2c8277109c2198a3512aa018c02e81b90276108c19980c100f62e0215cc20b057227bc52f8a63126e168c69584f90cee1b8c2e1843b14a10ae615c88c7113a23c447985a3031a10e44ac42b98416290c49281931a5a1abc33b8d2b13d10a5e2d1812b0de5044e15880e90aca0a5a077c1a9011a05746b18ce918820c2c6b385f10bb2175c2ed85dd0c22185430b8249008e13a415c831b05f60bd41c683a901de01b4005821b090a074c1a48d7908222cc459d891f11dd03be023820b00c204ec4f1818301e6045c0778113197a121c140828f0a922cec52f8a6309f216fa59dcb3116762d242bd8b2d846608b45964b49846608b458f4b3b946e15ec523cb3d04562e7a51bcbc704562d2a519c3f907fe291a2dfc9ef14c624dc2d182eb02560b245e585be93d7235c48fcca714590ae60ae8d67011a176c12481a91ac60ae41d4831a875b35ac46d43a9861606a42ee80c10666011c2ec81b905f60bd41d689eb00c2008c36c80f501e6247c1d449eb92aa03040238d6f00da002c10d8485091a074c1b2841b075203fc0c143ad8182011c4f5806d0016086c0a18485091a060c0e980ff075927ae060804713c6060c07a80f3075a247e2438cbc857333a41c6815d1ace184430a808d0bb6092402385dd0bae17640d48d6306fe310418582b900c20c6c17d82f50276278c0c180f5008e278c0c18117123e2cc24f1c07b0436050c24280c31a0e074a09dc9550372109403d813b0436123c011491f92aa0b7c1f68d69197a121410d807b084a28dc4f583f513c628bc48f8a330b462cea4f5c925148628fc4f58b3a946f2d241fa8a370856290a5a4c91f087228ca59dc18d12b313e464d42b98c22176c12480470c2e17646b1806d00160c6c17a821b090a074c1a48d7908222cec59889591ae228c415c88d492b335c44ac4b31966208b41158b489ae713e42e24b3b9af235cc59d4d7981fe0faa6bbc5a1193535d60c981109ae735c4518840111a935c61fa83f711b533962b1857e995b03a467240c585f632b2060c0c50182060a6b7c03d00d935b61fe8a2a9ad70fec4694d699a0e03cc14181209acf06a46454d658016004c0364ce58bfa064c2008ce49ac7091c2ed8c8a9ac306a46afc6151915310617e8c409abb137405c4d3f8432142c69f415382a602da6a1cd430671288e10c8079015113ae43c8383144513a6274847b09d530ee22683f701d630ec2334d5b8082071a1bdc51306f5356627a821a9aaf16842e14d4b9a96052a6a9c4350326354a6aac0ff07d1354e1fe8c9388c6324c2e04c9b8bee326a20fc3330662107a1bdc09504910d561bd8955199904fe1aa813f0845353e1a88d4e9aa304ec0c14d4f8bae176c21181750cb527ae2d185a113d5353664585d90bb635226a5c6410cf5340e09585a31a0605326a3c1c9048a090c2f38d469a9307241248d4782f20a8a6a2c4cd00a20d2a666c0951999350e269861d0d1d081e02981bf099e081a6a0cc9308c534fe27b865a9a0b086410a84f71a0934f635386b08cbf185432f4621826204cc5c0461b8c42186a694c12b1a5134ee0988133004534a61758d28988306a462045418a8217ba69cc19f1a6f18541904d3589a618743264d338d0e34c635b84669a5f04ac171814c9a5b10e42fb84649a5704ac694c5a30591349e25a8c6a8cc711643314d258c2631d2691c6150a5d348636386829a3f037406c80229a3b08341644ce588ce33940884d1b8c1211146774d1984860924286821a9a2f12bc19bc039066e34560de86530d29344e0bc811e9a230e4c2cf4d0f834e11b2676c31919da04421a7c087069d34362db84249a17019c684c1a30145341e07982a084ff16c409c827f05b934160a084229a07170c376c6430dd9340607982a299ff086416e4c9b9936119267ec44508dd31d60d08c748833168420c4cfb86a20dea67cc0cf029533de046824699eb18fc0a64cf3811a337a66ec12b0299154666e855099e319040a64cef83560e542374ced8c761a1a675c12d07bb16841cf83dc99bf14241234ccd8a26091a664c4c31979331e2d083dc9937170c649c6c70d613216185832298eb111c2374c698c8e1aba61dc61f0d5d2eb60cf8c8a96f306946454b0b82ce1922456c4ab19bd1bde01b8cde8deb142412246f385921bc633e86ba8ddf113463a46e78ac6331a372cb7316f11b862fe8c9a80e30ac403846df84ba333236cc45719911b3e2278c3a855f0abc45646cb86062eb235cc32719251ab60b78b0a8d5306bc6424465889a119214bc307052d071e0d881c6838706c40e141c5836207120e0c1b103810a661838298847b0c2411e41bd835e06f213ac1b504e91a2e1818c6886330c0c18c4339864e0ce219bc327066d106622784188c471a2c31146898d161a2233ec68b0cf9059e35c81668c831ae4320467f8d721aa231dc6b90c75194e33f86528c5f19fc31746678cfe199a003c6ad000d1b2636586c88d3b1b6434e46a18db21a82363c6e70dc91a9e37386a68cf31b9c33c46478de2191a30fc6f10c3d1a9637886a48d371bc434d46778de219da334c6f10cd1)) (q (ReplayFast.packedGroup 6 0x13c41ab46d9898a0d220e7c1cf05450f2e1e583d117091a5621684628ccb1cac39684988a1715cc4f5446f91d223bc47483f314b1108e285849886a310f41a88d4f08de05a40b684230bc6196a31ac5db0bc6172a269c6050b2911fe0d186d900b6115c6a844618c222de21e4c3b507920f1c5658d8315890f3e09683ce882f0fbc3678d3d08c10f3e0c6814c86b7062c697433b8a6e09ca0d7caa514f900360068aa50bd2133c2ee859d14fa06bc2bd8a74835f115422c8a3114760fbc51541078212041c533400d801a04ec564800d027608b454c413b896a04ec0a3ca1f14e504ee0658af481ab25844b4838112d500360a381af01aa00d4250800d154a105c53883c3007233d2006c4a1001a00dc059833b0d2a18d432981bd027503561ad83cf0786105c1ad80350942003401b80b306761a5431a8653037a035220bcd8d14e50f3e250802d154a33d453843c3954a29921adc147035f07d40a4caa514e1035606a845508ae05146c58a7102922a8209dca7102762a5a0a3caa514e904ee0a380d4806b360c5528a7a804f17f409d400d835e360c0138035094600341de8ab503ea32aa006c1af1b06009c01a84a3001a115422c8ac5076a2b1c55881f5037a0d6c326861d0946364426941af801a032c22c8457035e2b2c1df8ac50666325c14741af804e00d4251800d0196363c22a845908ae0f441e38cc315562bb41998c97074e32bc55680af002a121c29981af04e60a440e981d719fa0d6e2b98408835f2cec3324027801a009c54c83d1154d009e0138d831539009e00683bd15310036006847f096a32bc0138aa7077e2a72013c00d08fe32bc25a8027077e0332006c33f00190336540823915ed009e53d823915c500366c7845908ae0f0c00680cb004e29a41df83b514da2bd453540278196009c1ad80cd153a0efc1da8aa715ea2a7a066c0430652128c0fb80cd1a0618a43268c7c819b07dc25181af1b22040c08380cd037a192c32684170c3a134c2b98cbf15a601dc53e43c395ce0f0c0658af5079e2bcc1df8ae0879f0f3c1dc8ae495cf116422b800d801a0e9a1e1cd951b060f0c57983c915cd0f0e1e783c315d936566ca8adf87860ee456f4d9595c20ed45734d7d899e14a269ac0b3076a34d223cc0ad036a11e413a84ed1af9364e12381d49b2312e425d8d8f954a249a559c1f503791aa60fb86a8924f116422d89268c4f19543134a85807232aa539caa514dd29265478a73150910ce219843914912a96115823315492aa61ec8ab283d712ec02081eb03890d3622c845b00860104567834d1551292e0aa845508ae362a496ca4b14a210b4496400d801a31aa6c6c45508b2046c2054af5896a0cfc460c8c11b1128ce2008a329547040c6c44a7f88b2115c1d38caf001a11fc6354a5388b2116c1a34a4d954629fa497c45508ae24bc526842d14a52a8e57a82391545362e2e4844a81a700dc069833c9b13115422c840a91c71b5c2c1489988aa115c44c48e188b2115c539489991c2238c216889881a7034c34a4d8781be112a6c2cd210b811b1635f86c49b03116422b8d809b0714fc6574d81817a0e9a539c333192d249e53c834d14e50d1e02483468b8b17dc2e246d18856249a001c4ab0d9a1b44056869300060cea692c3931a4932de0db82048dc3113421a854d0dc222f42bf491d85f232da15cc2b91239220e306859c910322044414d7d8582086a6bcc0450389191609b84248c4b189432240d38c6a034a32bc5711af111d6636864c88e702b432541c39afa192c0de847508e609cc32b81c29afb19540568d7c9aff32b432446dd8d121b726bec1c308ee09ca485c04103ba242a6bdc3bb0a9d35be2bb854e9ad70ef419d4d6380360a0269ac10901a534c61278263132934564a68257127932ae68a83388d1f270c317c2b113f907fe0ff802d0d2a1a3c317861d00b20ac46554d2b861a0c3c1888c93842e324c10a4d27808e0752672c0eb19ca31be637810e99fb00e467e81bc9a07010c02c4cfd8c9a187451a4cf5837a194434986b88d5300ac3544cd79a6219b265dc4a31a6a1aa2440c3f908022202441c883102e0fdc4444cad88a6021c0b3480990120aac4064c93890a004c0ea4c73821601625a5c04906952cee3498338807f00fc65d4633943a0ac44e440b18a6e02c459d82730cca02b431986cd01a60adc2a74b3b85560aa4531c0d319ae153a521c03f1a4d28f601a80d318e606f251ac4b9195528862a786bf0c9d287e01f8c6a93df12d419f49e989660cfa4f2c3050b46191a438c6690d010e164f28871143e0e1443a4871870e0e0443849e590ee28841c18a3893c7121c1a489be93a306e40db8244937f0e8c1f549598c2a2de22a1c60d09c214a22a0c5430a81170e2d185c2926f184c0d5839908dd24960d583990c2614c2491c19d02b124860d2831a923f00ac0f984ad1217016463f81bc8b6f05042db842091e717dc64948dd8112022c01148c38c1e230a463c1330262016e030805b004518263048cfc858f04ac2d182c691870684236489d8352323244bc2f3041a34aa379c43902991bc60d4831a8b7f10e41758d0286471bc423142b98702248a09dc18d025a10b467a846281df310404681a9061633a40ae837f00a6358c0778d4d1a16322c191831b0be2175c2ed85dd0c22185416f82fb05ea) (ReplayFast.packedGroup 6 0x2c44559823b03ae126c259820100612c46104820309be09040e48bdf139e27ec1558a3e94fb176c59d894a8c5f0b440c144758b7e32242ed894b1ace0994128809b0456087c11685bf162211d41028b3d048207243478bde88eb176c6b38b2d096629f410084750c5d2cb620089fc96230994128809b0456087c116894b0b7e2cfc5888205165a2cf62ed8b3b9ace254a588c4b314fa080423a85db1ace18be4e1862f16790e3e047838f035602a223ac05d03ae126c23d85e712f20d2c018cb33168a00c423a4a7d8bb6359c04b81d70936080c0df8b3b0a26072c1208a9f0db229f45f28b1103792cee23e847b0a2a2cec4c94b3f8bb6359c11684fb03262c5429184cf040a254c596c24116712c56132838119ca144c4f845238c02148c2334b138186060a588c043190100c601c80311681252e4a5809a88eb258c23a81bc92f303fc151494b92962ce463d847d1622144c4bc4b11845608b463d8c85070a0e6c5a34af985ea3462553c03903792a7e58a824116212a66120820294fb00ac01c8b1292c712f46bc45bf8b7e258c657497985ea085a4b1c1a919d20e3423e847b01de145241cc18b05e21b2a41bc0c1075520d60d58395015120b623084e882a3176c6b3414f829e057c0a845bf813616fc0ec822d167208ac53e8b329037058c0a545bf995a144c0f585db063a32146458185033e0b7c0f582f505fa20dc40d822d0456099c4168835107218042df494b845223de116822b167d20de4b1883712f2252c47b8973045a296e1c188ef8b4610e464d481b84c2099c40d41c583a20144553409b88fa176c54e809b038a359c5bc8b1d15921a5e17a821a8af3297c47883f714b507165db809b08fa11ec63d805d00ce2e7c10088ef153e026c5db8c7b00ba019c5cf820111de0e540e2434393fa099451f41c581362edc63d805d00ce2e7c1008ce711de2a64675804503ae12f411d81c50cb21a5c2588b0109be2be42bc834291df339c5cf84b11602137c2598af9163a075c23e847b165a06ac2bc8d2d0476144c1a48ceb097a011463e81c48af30f5c2088b310af2329c6b888ee973f2c745cf8204965b11f423d8c91165934b610c807d06c533b64fd89cf05522362609c26504ce2192608c26504ce21b209cc13917012ede04d85db176e32ba53dc2cb051d26de2ff8cec81372a7423e847b0bb6179c6088c8b02d6026c1018b1d048229ec10c82cb00260a840ea4833936e093c446409b9822176c6b38c85195a144c0378af903f220cc41b839b013520ce0fc8267106a20cc1c0839b165130466578203163a2e7e120895295f32d245cf486b90d609941338251107d147657c8c130a3a3042027c04f03a52cbe072828e963b2c745974ce988fa11ec6748b2d965a02a2676c19119d932564dc824f111d31ee63d8c9499eb33d45d54cfd807a01a267ac233164533ae59282331761339e5c88233163532b6656826704a2098441541eb83d61b7c5dcc26504ce20ba594cbb904662ca24a9c95319cb0994128898a927711042e546b98d72099412882611275330e65f895d0496267a65fc25104c224f2657cb09195d28be5178a3907ee2362584c26504c225324a9c99f049a27ea4a1c14105b91ae635c8953049a250a0e8c05103a12c0e58181e5161132be4ae825d13f52e665e18225172d2cbe5cc8223165d2e561338830963b08cc1128b1c90e317fc0c888708dbb2ee41128b948b070c6436e858298f7099c1328862848705d463d8242995b32b441b824b108932b6127825f128532ae40a824f117121de43b824f133d325e4ae825f10ed325643b826313f529462008a3e875b29941d649958a9a1684472486b9a6221ac12688448d730974125899483d71ae436f8836805300a40f5450b8a1629425d1c401004d2dde2f185db17452cee1c78b3a87972ddc1e58b88976f322c6b381a500112c162b280e91615026e04d8b2901322c1228fcc950a3e2eda64acbc70a422ee257dc19915f50dce1b9805106912ede28e8bb69593002c5644871822621c418c4c898bb6179c2ae84df0b2d2cee0d5847d08f6129459d4c7d8cb21a5c1a14c7b859a01ec68c4c3b99ce119a5d1c4450b952e160bc80a2967702ac596c08f0a292c866688c890d152bee3018d330d152bd6021802c95e716946344aed83923402471c5650b05015e2b288e2805b00b402b4ae782821092570c04919611ae6131825f12a5015e02b8c950d711b2609a82d88d6b023412145238d6a1b242914ad384821452564c01300d1189e0b48175014507ae02081eb0c4e015a559c04906912a9e28986d8953f0e3428a4a9d953a08c41178b2e953b2c841198ba295330dcc63d4a7d88fa11ec53e4a97833a028a53ec24103a2004c10c4a7b8482085a53ac3f919c929c60c98c3a893f127c6b744178852105a370c5f30dc129b62158d7694d7128467e4a37965a28da2fac5f51ae51bce0c686f291cb17dc6a946e787ea1b9a34ac18d0d2911be472846e879f10b41e74a69861232b2532c4011ad9073e2188cea80e317f403840fb81f6073a4dfc56d137d0b1e17582c694b30634696468b8c061a2a1a8c38906a10c7e305831e8137026c04e8afa801f003c0088c3293d7128435c49e39a3208524b5c4a100722aca474c5711aa91b861fd86e08e5b05cc0b58156802b005407c89e28e57))) (q (q (ReplayFast.packedGroup 6 0x61c1ff80cf0a9a248a098cbb104562d1204bc029190a2cf2014c0290a12236404b80290935025e0778509005223640148267101d00a62848029147e00a413289fd01de2cec014c225052e08c41d4851103ae16fc0148509012e17442008513139e27ec3e380e9014e014c4db82ef05da290409882b88053142411d8028812f0ac415b89c88053025c4e782b100510ea61188297044a07bc28485110f020ac415b83a913911e0628881d706fe0a5c11280970a1208ec2df80298052273a2dfc51103de0ea4112451184621424657429783de08941188b0904ca0a5c15889c30753174404685e71a9d0a5e1188b1504ca0984112809704760a5c2df89c2852f07bc11285d104620a5c6978b08852f09943d18ca8846303bc112c50918f6144c284845d07360e1420085fd032614442ed85e7044a08c43568af919160c74208819f05be0bd417e8c0f05620a5c42a42318a12325c112c5130a1211741cd83850802064c28885db0bce099c5ca86ad15f2322c18e8411033e0b7c17a82fd181e0ac43c0409b813608c41108bde81372f6c1128c068053064c65386b30dae10042fe80e9013600a41d448519692291a364c2f70d9116fe0c98ca70d661b5c20086010b7d04c617f81308d9309f4364481f819e331214bc9d3121a296c4e089db1b52089414b42078562081a3c0c851103e212c42c838109f223ba391c72305621e026d7c4bf09c9005e00b8348996b019c0798cb49b5b047c6d5c0db01c223726bcc0db023d048e6bc81229b53065c1c184669b4f2c8421385ca9b4b121c24685149b470be416b481b830e206c18c4da19a6603fc20742d78a06178c13e82d69877033c0c882f108761b2c40dc6850d0e18e4320881a924703a42b28c3a82631124491813302622e043134d9f872e112405c836713d2029a6cccd3305b705ac6cc4135826a0bdc16d42d785b60b5c09e82189b3b288c16e4d9b82f202aa6ccc179015122f61cb80a6840f064c65388bd040d365e2ab85cc840f10042fe82069b2b34cc6194d8d8bb60bd416d816906410b6e28185e305b20b6c0dd827d0432007461946ed88761bb26c5c1d5040535e607a84089aef123c28a4d73833a023c6b8c38d01511b860c986e09adf06dc0dd829e9037206c0874d6d8bc6176c17f85cc9abb27942d182eb0dc617026a5c6a70d79307e16382eb0256352a60acc15183a11a460f450f897e138a211c50f084531de2098c769aab17cc2a6857e9a5f179c6974cef888e33ba6a9c5ed0bd602dc0724d4f8392353c14f4d51811a20d2697c1c91a5d14fe29f85989a5f09ec14f48e38bb6179c697463b86660cbc1f145bf81d218ec2df80298052238a6a7c27b04ee32a400e8d189a9b06ec199854509312be65bc831d191605ac0b68af908260fa26a0c5a302562c2a356cd4d03921ab257cc3490026072c57c42078b7e0ea410388e29a730bf418e4d3384f60a82697c5550b2d34b613d8d0697d715542cc45d1837206dc35a458581fa0fa22c0c5850ba216020fec1fd1331262e699824d13151b765f586dc97cb335c127899283df2f9401885091a5e07bc01885091a5a34e41268be5006234f6284898a9a7307bc01885091a7234b60d18d2c9a732f9401885091a67262c12788629a5b11f41cb8d2d14462faa698c21900f2342a697c37f1aba24f24c5c98b04c621025f2cbe503dd34b623e839714461b7268ac37f08bd33f62d483ce99d701e410c4ce9872e02e25ccc42502e60faa587cb0f1731339e2d48a7c99cb168409686ed8b821bb40a541fd932e15344c741ef83fa07bc0188d5d00623376284893c98df0bbc15b86ca97e335042e14beb843e08b45f5493d927a0974125898a927b24f4126894c961f087c1168bf0905f07c40ec8b0e83fb054441741ef905e0e5c01841e383fa078c0f78b8e9673085c58ecb39163920be0188509105e31bc431824d1081174e0c986e10a9a174c4724cd790d20934421480d900e09344064c6f905e00c42848263049e262a61dcc6f0afd20be0188c3b09ba142423d85db0bce0c746458209040a05ac02381d505420a144174ca78802326e2fe8466905f33f425b482b993620ac12e824b107d20ae64d882b049a20ba64dc25f1a2930ee0188509187631f2089c0cf0a9a044a640c277183531f6420824b106130ee0188509049e182612f893c835b0e4c0d6860897eb0bec69c45c5830e17cc21c84011a8217125f2c5db16f12cd659a8972972703b41ed4a5b90aa274c4ed89c114b62432014c02918752cd612f88868c7f18fc2314b1f97262c7c10f8b34972708ac1118b92976f221c12789b0973f209c1278902972b09845ca4b5b84a2099c4234b5784a2099c41d4b3f84a2099c420463b81d217ec1d48d750a4218ec36d88e2967b099c43a4b3b84ce21e2596c5f7086a118a4ecc2b705522762588c43905e22c8254fc1c904091866314861894fb06341738cdc929717f42dfc1930135044e5ad821f16ad026e089840119ad00c62ed894b1ace16fc4a5809b00ce00c4259c8d909370994464447588ea094413288b088eb233c12688b8813700c404d821f045a16fc53e85130412080c25881bf039609045fa8a9f0db22f7c48f804317c900c62ed894b1ace11d404d822b043e08b42df8a7d0062081412081c917be27ec15489ce806311ec28985db1ace) (ReplayFast.packedGroup 6 0x1e42086c5030a0a0b7c17382f30f761ee44f082d70931009e191839702d2061c04b824d005207bc2f3802714361ec43d98a090be610ec2a68c33019e3394509810d044a29d44e38a0f074231da086c2b11b32271a013c1870a06141c12681ef0bc613ec2f385fd0802043450087a70f5228340438c330b7e10e44ef84630d661abc35881510c721974363802704fa281c0a082dd04160d6411e80a702d606fc02982a51aea03a44e241518bc6179c15889c504f634cc0b9816b1b39043620085fd030e033c44f881f0d66058c31c81850219025e0a88029012e267a0c2c053014d05461918151005206144d041fd8ece1d946194185830a0c8c01481fd09d5145e39c873b186513ae6cf88fc83fb061419183970172133c68d8029133a061c2f185db0bfa10040fe82b705da0c645908685084e1b5c2e585490b0107f60f785e30bb61da43b58c33131e07f416f8d9683fb07bc3b587691866207c0958da31309061601489a1030a0c8c01481fd126e3494213843d120e23ec47f89010be606441778c6f0a9a16846c241fd805213ac0fe89a289d700a44ce41fd830a00a40f781fd056e0bbc2e9899a83fb178c3b4876b03fa263c47d8c3304621b244c242318b460ba44724185864600a42758557126e24941f68427087a06144cc89ad135e17fc15b8230830b061c2f982f30a2e263c4d38c6f025a1a1c34186410d8e06140a645178be6061c067854d0a2e33944c8427f892a124c1cc81ab0a0a178c13e827f05ba05d409e80ab1702139c05c4557932626d44d48517856e155a275c0291346061c2fe84010872118c35d868918de1ac42d482f303fa263c2e280cf0466053a191c0290bb60c8c2758d390a2e0c8c1278251102a00a4275881917ea20142fa8c85102517d61918517049e205c2f98251102a07bc01484eb0b7e363440545bf8872225c2e1867b0466190453e451780520c8c2758517190a22da28bc1ef100e099c45c84eb0bb634e445d851717ea224a28bc507116a0e0c03f843914b21ac42d48a7d1b1a22ba275c80d049e098c45843238052262c64280291316145c2df824f012e20cc1918bf510510c8e19180291316145c2df824f1122025c419824f1112141c27585f48b870bcc44b8bcb0b8517d60f7824f111229643578677112e363443045bf8052025c191898b0a2e20cc4238c85005207bc4dd89b30b7e2fd448245bf8a0e26941c1807f087229643588d8d0b5229f44c445b7849e0934431455787fe30ea191c02903de0c8c4358507194a16dc2fa8263131a1da43b58c330b7e2f942fe84011b521ac42d485571b4626146b6863511f6109c03f8a7c8b7f1da43b585be8beb16dc0148323194a21ac0f785e30bb61bfc41f86fd18660adc2fa8cd70802155c6d1883d05c2369a2fac6fd0dfe16fa2dbc02906463294435824f049a16dc43481ef0e0a1c1c2dfcc330aae2dda2dbc1ef049a093c382886b0e0e30cc2ab8da310b616dc6b688208b6f04ac173881f10c9145e642849a8a23182442044cb87fe289a24dc32302d10ea62268af30d290c8e2ed8d3882d305a401485db06460ea46b38507049e0c240f785db09f6179c44587150e2621ec2f98c3308a62eb46c68825191621740b588970b4634cc33c88530aca1af21d4c323012e00a42ed8d67176d0c8e0b4824f0bb60c8c6b385db175a208a191c169012e00a42ed8d67080217f40c9824f03de176c24d8d8d07520ac4645816b0996216442584390646225a265c5e71a660a846b78c3304e21c6438182c708720c8a24dc24f0bb6223c21c8463063a1abc17a8677112e217a210c42d025a1bba1acc5ed0bd6086404481830146039c0298110804f10e42fe8027030b08cc6ab41698bb634e42ed8d67012e00a40f785db0bce0d641588c8b02d6067c0b488f9173e1cec39c8d9482d3176c18e82df191605ac0b4818503de108424d897f1076260c2fe840100fe36341ce812b12f5126e28182df0bda178c2f585db0bce35bc15082a3099635346998c3306621bfc212807f0eea2e8c3bb442185be26c44dc88450bfa100403f82f5073a04ac4c34359812e00a41ac439d887218fc37943598bb60e741d48358873b0e741d4c1ef1b1a052c58f439d830e176c4d889b9108a17f4200843900fe118c18e82f50d62339c4c34359975a240a0a5c4f3042d025e28b802912a6176c6b38b3e80531424014809702960d6446788ed04c6354440a43598296025c24d423185da033c218881a8297052c6a882308297052c01485091471052e0a582311a36099404b802913f1052e13280970052176c0a5823119de27e2118c0970a1231ea0a5c029012e09941188d510bc6286448c8a1b1412061c17983ff019e153421d85f50dd21bac31c869d0c820f4c0a5839d02c604a4096810d1426014c212842106b2029a118c26704ca025c0148c1110d221bc4108c13030e0bcc1ff80cf0a9a10ec2fa86e90dd61a7432083d302960e74095812d10b6219c21e85b6812f03bc11880290a12025c64288ec8463142401482310752321452f43a981de099c1188029190a2222118c5db175a321411880290bb603bc69c83a8844b17cc11243a98a12144c2ed84fb166a24d45228a61110e1ab40c384530be602144eb831d060e159407482f51a8227b215cc22d04562c6214bc62512c508c60778096844b)) (q (ReplayFast.packedGroup 6 0xfaa063c95f12b610044514007800e00a6014800e80e7090408640298bb6179c2bf40079a36075c2f185db0bce00a403180670826102c2ad8c890b0216146b685cd0b960cfc25f820105f225e4063823b0a2617440468d190d6a2acc039801b003a25540728ca9024614cc0038127046608b45918b2716362c9419384ef036212f414b4007826204fc19481b1008a258c32c8007168208ac5d540078d260a2c1158033177e2d54059800685172c6419e8b4c827f2ccc1158b90818f019c03180c7071a027c0508da51aa60c8c14540c788820cfc2f3836305b60a942788c8f06a60dd41f583a3092a031a014c029040602961208b1c8053029c2ed85e31a3602942ad85cb0882109c2e682f905be16042678d6d071a0e5c1bf8d6707da00a418b8373027e13ec23a841b075a27ec300846504a2148c358899111f608cc67e4373835a30e46d58d0a818f3304063828a814b029c1cb86270bda104c20481a30cc6080c04680a4845f00dc1e888ac824711041458545075503ee25481bc814b131c0db8123022a038406d81a30bce10241b983eb0666029446e838d1b4a03ec647858318d608bc1b24373898e06dc19783730149048e0d1812285170a2c2e4828e824f129c093458589c216022bccb29045a2d1c1158b28893713cc511441b849a09944c3890313622dfc4d5413f8af204fa052c1a3014a05446d6422f8bda198c20d849a8247048c08f413f845e04fa2c1c5ed0bd620da237c49108dd0616467818512350e8e24c83a317010eb64c98251142d007e1d6801f11ad124624882b70e4516062ed85e70ab6165a2bfc55b0b3115e611781910316226a191c323050111be23787348aaf058c16245178a9a0fec21a88f2838f01140e34511887633e2287cc6518ba11a463340c7818e0eaa285c0df197109f62b282ab04f914162828809056e0ac4426450590da205c154885689971db412b87a2803f040c1d684cb003d13ae081888080e31484038449b8bc6179c5cc44918e460aac38f446f8f6e0aa43c743f9872e0d8a1d0c43917e10d6653689f6864717b42f580bf162504e609e8138837706ec0618b80862f122c248851485cf17fc18c42a5865e0a9216bc57905ce0b5c47642e788020fe452b42d787ea239a152c331005209fe047837884fb17fc2c1427b917e0aac467423d93b218ca117c199031a064c44a422191d2044a0fec4c5068906b60b58b8481f711ec07d4185819e282a0b4c63b0b0905460b58d9a827f23340c38918822711bc1d6850a81f711f428a402d894e00b2014c4891aed003e07d8029001e176c089850916f207aa09acb95192d01360268348822700a400780fb0bb62de4415410f8a22093c63e410d89e6086207dc02901f6176c6b38cae81f700a42ed8d6719b9022e03d81828053003c01485db16f2022c63d40ab886e2c8204dc0f11af2008a045c1ef0052003c033850f041100a600780fb001e022c0d385030a0a142428385db16f207bc2f184fb0bce34c40338399126e24940558427080605e40148d6f0542047c1388277050e34b4065828301be126404d85cd021e04343db410f8a1207bc126831703fa145c60f877c821b1eec3d287ab0f521cfc3c985f30a9a114c2b18d5c80531424282808b0732003c0d38067005202aa045c00f011603ee2ed8b791a7a176c5bc85b6811707bc00785030a0a141c2f380670116341c65a820901f603cc6a68cb107d61022045c5050a120e5c0338ce10053022c6c5400f821a003c01488b3049a2322086c5db1ace0c8a007c00f0bb60c8c6b3802912a5025e13b891d02e60a82007c00f012e093419185db1ace27f200fca651475003e00f8097049a003c08784131661009e00d80e4801f003c68d8322803f003c0d6849a801f0c8c2ed8d67012e09344ff800f012e0934191802903de009c0d585030732288c49283090bb631d41f685f30a0e178c27d85e7122a244c39e873f0a9a114c6198da112120ac42b2857f0daa191c4f285a1121e007c48b4027804e0ba4117822105be025c126810f001e140c191802903de04340ce83971446104c59b410d8e7a1cfc48782d71865009e013800f0a0e025c126832303de0e5c0868113033a02a40538089067e1cac1b04113922a24644ca8916821b009c04b824d021e00a42f1813f1a0a04341068413166e08ac5cb410f88020ffc504410d882a09340f785e302a205a4619801f13b9009e1918397001e140c2828507012e093401481ef0bce009c225819d026a288c05480a702f20224395841315660fa451989dd041a2fa45f18be706d627c2013c3970a06178c2f38443122a1cf439f89190ba6153461982b1046224244878d33003e05ac511400f8646176c6b38323004e24941f68937030e141c04b824d061207bc2f3800f0f761ee45018a0d1866114c04380cf1b42273415880e9021e18dc30f812d087a285200fc27d1285003e04b824d03de00a408681870646009c49b84270be608f40d585030732288c21e818504f60c8c01381ab0052140c1cc8a23028a025c12681ef001e157c619801f0f4e0394089427b8be6061c3d787a9019e15346724185924a179c13f89df030a08961588224847b225c09585c30cf608cc67841859b4226f20b4c33306621ebc5738792804f07bc0148097049a05a4086802682a306e40dd87ad1286) (q (ReplayFast.packedGroup 6 0x1840c180c100f61192064c1d91a8a308407f817507ce005c0288ccd0b8a06dc1888a5300920cbc06481a303d503260c1807b0aa6048200bc017017b002465689591055005e02480171aca1c0c37e80f9017a147c05c8391027902f637e80c9001e1c0c2e880bc83a323dc54e4175899215c45a5413d8692121410c8b1c81ab0e5c69140c98e0603e40ec40bd997e257200bc017071a005c0478089834602a200bc7130d7203e43818713068e01241a484850992035404f8089065e005c03088dd03b205fc0ba80f514a6074409e8329017a32cc1ef86f101920d0410e86dc86830b2c58e40bd81ea01840d180bd02410ca64ae838112ad07462018470827b25cc128894081ab1c0c07c81d900920d24264848708f60d1c07a86d9002e1c4c03081a30e061bf45298341065e1ae4185866308fe34ec09e85c707da32cc1ef833f16f217c4305855f089603540e8897512e225dc25f896883a30ca40e840d592ba035429083ca83a3117c357869b0e0e04fc1e58b870aee25140e889648b8f068c18580f508fe121c41b8ca2827b0c2c0d186171932100c236813d0b8e17ba389c3970e2504f607a8061034617bc331847f193a04f464147138e0602e2383c96103a224fa381c6fd09d22b841c8808f0152068c6b28d3f16391bf637e80a1191a1c0c35c4705899215a45a54703872e1bf209ec6630bde04f464e46fd8dfa227435c46fd8c1a14b4262c5070989147e28f86b88c5f030c011451f83d6003c2ac451d88960d9a286c5d919150a6e14d862e893b09741328972877f233c1df8a168427084c2868cf68477147c0f6851c83cb179c2ed859c836306c411d8bab093a2ea20ecc1d903f607920ecc6fd03b22e3a37ec1e103c91bce4b9824b04ba26c40778a1685f322ac125825d117203bc46741f1865e06dc26682f9184107960ec8b8b03ca2e720ecc1f103b11b9e5e28ba105122d4217cc2f909311b960f68d168dab06946b489208ab3023412444d389a6108e21185590b4d1b260cb8c9a8c0f181c671404f81e6013a000cc9f00011af616f822915391ad60858d028d4f01040f38c7289cf028408e8ac8808f00ec0238201199201b466984e68d3f0724124468d8ad63402341c12b05d6053233cc61119b10eae24683aa8cbf184c1c9852c8cbb184c1cc852c816714d40598a628cb308f447845538076154a18ec30701d2188a152c6110639022e30a831c80f3085403c808a827f04fc15244bb816a12ea31fc4e1017118de26c84df093102f631d83e7030602f446e431789420c5a31acc0b182e0ef45b245d38ba630aa271c48508fa138a319c4e1110503de18780f71626070e2b582a0838312346b140058386192c0028655038111062ad84408c4f060422a817108b602a41c245f58bea2a821a2c45908b60d12312c9e9149918262c881228beb08b457745d398920eec62245d18c2a14a22e2c0f9012a01422e1c42f0d9d16de0b58c8a8b671a9c34f45af851204821a2c4c106890b9e2e08d2105cd167e2608b4a888318142cc437986ee0de42f3817907d505060a08d0c883b110420e45858b5e16cc24c40278016009a2a9c0bd004512ee29c827283ff12ec020868d03fe19546ad44238aa615642114581861e15ac2f7405180a216022c1c5690b2d012e02581d48b0313341a4457f859e35622b6c50915fe15b4122456f890a11f42734013802602440e98afe8adb024410d455197960b222a2c5f30b4634a429ecbcb0b8114ee29e853b0bdd14c62d0842f0b79122e306859e88cf2ae455b818287d318445d641ab8356185c64541fd8ad62bb20d0c601032e0e1c233415b8ad20fa206ec1a1088e037c0ab8d2501ba056c39682fb03fa20d4285848b00ca07aa245c52503d6017c69d848b0906138c65b41fd8342111c0ba80df02ad04ce6a282490a2607f206ec60f080e11b206cc0dd01b20c4404981830266347a232c9d10046024c02382488797119461883ca83b307640f68bce8a5f157c147452586620cb41b244ef84a21db2263c331065a0d7a232c465187d005e2458016897f10bc2a68b8689370124035400d801a29320d3c1a7080e183c29840d789c2183429740d1895e0ef40598a3c8003035c00080d08747130427243739abe05b457f4329865225b42158966865310dc194435388521b9a1a7c4f3074508ee257823a8673182c69c42f98ade34ca0e8c501069d00562b68014824f15c44bc40f9899a0742018c0f9137d00a6277812714760fbc51840078052346c1a98007034600c4284852509362c72018c4bf0061001e19c80070bc6176c6b283730b9a0be458e84f30435071626381c48a472f4c0ed8ba689e307840fd8bd6824f13bc1fd812689df289c51583f51449131602486d889531b945b983c707622e0a216ca09122a10b45034375898a0dd45594495895e2a12232cc63077a2e22191c4ab006e0f44191441b85fa197a19cc33906a6149405343bf87ee28421d6c8ab07ee25ba1d1c4c715a50dce2ad841286a7160400743399882001c6574329885223d2191c55106710c5e2558bc8854b2d845b383bb16c50a5e05983bd11a10a2e1dd88ac83c7078c4178b028477129c2508bc68363128c25484af187904fe09f83d1077a306209fcc0d077e3022098c39f019e2dea018c00700621392093c3f11459048e209840901ea) (ReplayFast.packedGroup 6 0x123c3da8219171a087c5e640038526011c001802d06660aa4132831503aa08045ec8b8d17aa2f44068828916b1075619981c717762f041a080b50942234437341c7803a123c19984af043e2a9c325864d015a18740ea8c5f17de02d429c81c683ab0074247832f066628d42688c4517c611dc05a81c784360b0413a4047805a006400e8325065a12241978333185630bc5d380b50a72011c0e3829105262f4c24b81d5040201fc61a821f04ca12e42518be109a211e436041c7865a011c5d38333185e0cbc6158271005a12ec3308c6d0c3a19c40e382bd17a60a341008c350972128c13284d0851b00b400c801103b71d843aa8cd300d9011e19681ed174d000e001804703b607d666a825d00fd076e0238537065a0ccc29184ab03ea0a4c0ed8bbb0976199c3698d7a83eb07b45c64047800614dc2a4827106661d842cd828f03ea0a342558047171a2f5455383bb1441011e01684810912011a146c02d09020cb4244833883eb09c40df82930eaa02662b5829e8007000c016832d065e0ccc0eb8099185630bc61a820117a60a4c058c0b1097502660eb80030a6e00b425580990776153c36686d3015a194c25d8293154e2e341008bc08133075c016832f066631145dd8c5f007208040de8bd50c960a4c32a81c6800714dc196832f0666000c0eb8099188a30bc5358bba8007152413884cf0b360a3416f8537065a1d840fa84f1174e0d0424b849f0522000a04cc32f03ae02641dd8369093e2ebc369865312d50da61dd8a350d8a127a1b3c07f0ee102c63308c6d038d00be01780b086930cb4198836286830ccc5dd83bd07761b9a19cc04717a50cae190846e8637132c384402d805a02661968ba7045a30da016c02d00fe1db43d1824f04a21c246b087c6805b0c6c0eb832f005a12bc115826315fa2bd45a1402d865e2c1c5d78b2b008602640168bc2865317dc1ce431b865a0cc43ab826904d61c241fc87c6862f093c131831684ab09a412a831780fe1db217cc56b0c650bce3078d0e838f12f40e342d38626132a162c30706121d8a15dc32d08920d9a13fc3ed095103261c5832f06620322122c0f5048909e61c6827e84db142432e40c584da0b2c18d407f80fe03bc3d1407f8f4601fc0628bf50e81031638480c504ce1d3203fc7a30a4a07c403f426d834a03cc28682a0848f0cbc199844d08a2114c3e987270f9e100c0c24245865e0ccc20183e480ff321438481330f8a1ef40c487cb05e601fc213838314b21ac42d48683079e07ea11dc72f02821c820fdc33106661e540a087c283e30ce43d141d98f1a195c3f441c58e02195c38741c383861fec30087fe838717ec2fe87f8831f063c58241b1836210ec21c87de83631d1421a874a830b03d41f241758ad218ea09ec43f016504de19883330b561072099c513065e0cc404a837c81d30cbc198850706f903262838376816704dc20f404988020fdc02487e30ad21f6a02dc32f066603a4075802480930fb41fb863b0fb500963c386570fb5005e2b582a102d63232005c00b002e0094024805b0166333c0b68d5f018320c4131894c80b7009400b8c2100a200f41c58c8106a9002e01284c50192014402d80170622294c6108175001617bc2938355190200f2005cc2102ea131406084f50015016e012805b0193005c1bd8ae103b1002e26280c1007a274400540c18dea1714123400b8b8a308407f800b04360b4c150409185ca145a02dc051071602e201ecd4506f60d1a012c02509d213045a5801715c20dec6648705012a33341d18483001611f4640821a80170124197800b1aca030424d4025802e0094004808d026601240598c2100a232041c68354804b005c024832f01220dec04a8ccd036e35146108175018207ac024832f002e02441bd81b7012a35146108175199a0304035803d007600940058d0704f2320414883690206016c1888313034a1b54490866307be086c4aa82fb09da06c40a1841510a20aec33786750ce61a64349864f065606f45d28bb51ad62d3a048c01700b601241a480510db212140598245012202340648697124103265dc895c81830c440d180610cc601ec3178d0681670dec36c824880b7076402d80b3018209841978a53002e0c440db8051099a30840ba84d300120e3c37982f914a22cc2060c1d900a2016c0048049071e01b401e80170b8a0304054819d19f61472060c38d00a102ce02d81d90166002406080a10475030602885c51ae102ce02d8009018222740ec85c500a2016c0048d71065e294c00b81d90b8a014426681c5184205d46a280ff00b60024024806d007600f41ef80c10ae60fb41c78025199a06dc18880a1033a196c27b813d016615740f840b3819207ec0f68ba9062e2d4c5e48bbd030a0f4415980b2819304fc0648a4e827b1814211858282530a6c0e140f984ee070a064c13f14aa282c588892a81830764028805b00120e3c209405b802e07640288ccd0416351461080ff02ea17140db831114a60cbc060811d1a0e060c14d8129018601ec02d86df04e2100c20283ed16f2248419c85f105be032413080f91472065c4f382c50cf61adc5968a4081f3221c446885f111e0b142d1854d086a14f2064ca2904da21ca060c1d91a8a308407f8175002e014466681c50b8a294c024832f07ce030403580c9007631e2060c3110346))))) (q (q (q (ReplayFast.packedGroup 6 0x1f242fe812f0b4a113c18281c3083601220e1c0050f920a7c35d818d025e113c0e1876f02ea021418e833883871f242fe8305000a0cbc19980830842039c0e181db0a020ea42b083eb063e10320e1c005053e1aec0c685fd025e113c1828565063a0ea4280831f0e4d012638586ff038a0c7c0438501160a1be2023c7c70386011c3ee87f100921f44099824b0eea096c3884049889a0c14002832f06660e040eb8749031a04ac44f86bb04ca01fc3d18775063e021c3978a71063a01220ebc4490a49011e02387c480af0e7c5c9404783861f2400280470e12092c0eb84fd09fe1f343b78353085201fc0ed82ab19a21acc28d805683af075c3df40258ac6159401241d78386011c38481d70702169422783050f920014197833306a610a422f86af0c8e15943c186570f81075e12585a5089e0c143e480050f9a0d4c21481db0aca191c1d486af0e86117c1bf82ba808f04bc2d2844f060a1f240028197070e068435780470ac6105c0eb4047808e1f220ebc64709fa13fc0eb87cc808f113c023800503421aec3578197065e0ccc13783670c8e15841f580e70c46020c042834086cf13f427f834183b604cc0ba426f800a068435785650c8e13fc3b6826f00fd0ce618f871c865713f4280877886130cbc19985630aca0122179c56102450afe5be83bb16dd0af618f87a2811f0cbc198808e853f17f434a429580d200b20e7c3310666191c4f285a1039d0a362498481091e122419783330ac6159433286570e3d0a163d1895900fe13bc3e3427f80ce30e213cc5650f11076619783330ac615940ec427588a2113c3f3424b865e0cc413c423b856e20e2114c395098d07b61988333047507861758cca83b70cbc19987850cae1f3a0e2c32f066607120eac6f10e1105d619783330ec6195c3b940d18a0235fa056c005161d01263f386570f1500e619087a2800b0fb40688039000a012400283ed01a200e40ba80ac800b0fb4197833301a20f940b580050c761764236803902ea1cc43fd83ff03a903460f083ed000a03440ed82f30f89076e0ed87c083c307b43e040d1800a0fb42498481091e122406881e10cca1fa411488c30fda0ffc3ed422983c21d1c24784890902124c332800500420cb400883330fb6039406783c116ea0ebc5b840d181a21f0210fc6030bf21ff20edc1db0f9103461fb8724815b0ff4068404980921ca2047c08f06f9001600280ad0f8907d6181830900fe1dda056c0ad03db0fbc3df41cf8fe205043ce41a789fa13fc3e981330eed03b6137825b00fe1e8c38e84610ef5001605681e1000a09c42288445088e10f43e587bf0e821f0c0e783f1025a1aac3e48cd3034e1e0c1ca8389060e03b438487bd0312021431141e18e4a0fcc3df40ad8f8202b43df41d580921f7a0c2c0850e1903461fd8734815b0fb40ba80ad07fe1f22056c3ed00721c92023c26f04b60612002c0470f8202b400281d5043e07b40fa81e101a21efa0f6c1ed07de11243a241ed88921d2a0f0c1ed03c20fbc1f887fa83c3087c0f681e10fc5087e10f87df07ee1ca210fc3ef07e61cc20fac7fd07de1f920f6c67905de1e8a0f0c3f50fbd07562238740815b02b40ea81db87e21efa0eac0470f81061603f8772815b011c0028185015a1f6c06881d5038f32643d140d1865a0ccc06881c7184a2fe45b483b3050e309a0eac2f1088a1fba056c185000a02b464c81d50f45075e099877083ab0bc422287ca815b001405687bf038f0ccc0e34185808e001419987c1030a02b43df81c781a20ec41e28bfb16d60a1c6144185838e1f8c3ef80490e5219e43d182e305e21e640c287e4838f0fbc1f987fb0e6219e43d182e305e21e743fe81858b5a18142ad85cc81a30cb419983b5078e3092056c32d065e0ccc61283d91845011e00283ed065e0cc419986570c760f940ba80390ac217642f085e701ce05cc0b58179084a0df419580ad052a19b4334868101a21cd43fa87d7030a1d3c0c3812d14d21dec03f8839008e200a0c2c3ed02ea00e439a8185088e1fea0c2c3fd009103461f6803901a210041fd872881a303441f680390e620ffc3ef40d1808e03441f68039030a111c38d418587fe1efa068c3ed066605d401c8493004212041968011028a157c072827f0f7d02c627f87d4815b0fb41978333007205d432b871f0f1e0ffc3c3404787da00e40ba87bf008e1cd41fd84450e61011e1f6817507fe0ff422287fa80730cbc1998184800b1efc199800507620f1c01c8289050a2d7a01cc005078a0ec4196833304fe0a0c6004005865a0ccc002827f05060cb41998bfd07662ffa002c32d06660a241428b5d076a2ff2001c00500060cb41998b9b1816305c60e80390a720a2a002c003000a011c1448c04808f08a45cd400580060ccc5cd832d181618d468b825d04960d9a001c003000a07b40f08b8c800b000c0eb81f48007007424783330006001403f82bd043219bc05684bb1776087c5f640058006011c138802d00320044132824d000a034405881c70402076a058c0470006093400280d1005a0064008832f06662eec5d784bb0cc218743388a35057e2f04081820100d900161978333000a2eec0588bae800b12bc01c8005154d03461998b8d17aa12bc25d8473154d000e00c848905220a4c068807f04c6099400186fb0ebe074c66740d1803a) (ReplayFast.packedGroup 6 0x1563e480550f7d00e63df87c900aa02443e287bf00ea00943e480050bfa1f2c21a803900861ac4363853103f500e601281fb000a1f2403a87bf086a010c35886c70d661b5c2fe808b0122124c240855f0b42170416f80ad00721efa056c005046e2f1201cc7c9000a0cbc1988333024610242b085d90bce195c6aa837d0f060aac0b68038811702443df8075004a1f24002833106661f643cb87d30be60504226843500861f4435986af0d621adc2d086a10dae1a9436385310b820b7c04581db0ac60e7c1ed8163198d022e2f98005060e15942be86491aaa146415587d501161e8a048c26f0f7e1f2402d8091088e131a02dc7bf00ea124c240855f004a1f2419987cb008e153462c40218f7e01d401287c9004200441988333015a15343d087ef0e6e050402d87f701ca04c43a840ad8f7e01d424984810abe00841968011066630b462c83bd076e0afc62d844701c90246197833106660f5c1bc824503b61f643a182250e4d01d6198837f065a0d8a02bc56500ad01562a687ca808f1f041cf81fa808717f422f402f800a0cc46278c5508d2314a012c7bf004a00bc2238229065e0ccc02d865701ba04f43e48055008632143d140438b460c4c1728491008606540c886f8808715342f9800506320b9c342842f0dae0c246aa402f805e1d02012c025005e1f2402a874b0e8a15340d885f30b46010c17485170b82057c2a84043805e1f2402a874b0e8a010c03f820d0e7500963e280250f7e02cc3e480550be6168c2498481008e157c160800500420074247832d0662153421a8043015a01fc140821d18062fcc16185c10dd60d8435b8d1480af0ac437040258f7e109c2218025015a1f2402a85f30b460c14002832f066615343e2844d008601fc3d180570ac2159418483eb0ec604bc07380f5051a064c472846305be1abc30f808303a9015e021807f0886109c03a80570eea140427f87d101921fca03ac44d0be6168c1828005065a0cc432486b708be0dfc1b1405780861e8c03f854d084e17cc2d18005065e0cc419984fb00ae01d41bc837d06fe05e422f83eb0d62176436385c105be336a03ac32b01621dba02bc12f00861e8c0cf84270b46032402b82df1a6d015e30a854d0be6001428b85c1032e1bac35b867f08be10641b68d670e15010e2d181990121009605680550f92001401280430fd207643f8878d00ae16cc2e1404380aa1f2405680250a9a168c2498481008e157c247832d09120ccc03a82e90462145c332819901be1e8c17d8b6c804b09d43e480550be6168c1828005004a1f7c3ee87db0f0e02d409787cd01a21a1c32485010ee201fc1728042815b1f2402a85f30b460c14002832f0666195c13a80ad004a1f7c3ee87db025e02d43e680d10cf61a1c32485010ee201fc172868b056a0b243ad820b1a8d034635b86a30cfe118c22f841902c20dac1b840b5800a04cc12580c90ee21c343f081a109fe31a2056c32f0666195c13a87c900aa17cc2d184930902011c2af83050662153405687e903b21fc42e1839f0cfe3144623864906de069c3e980c90ff102b602a87c90a9a0cbc1998657052217cc2d180750fce04bc17485170b820664371807f0cee34740ba407584ea01543e482e906a6158c2a685f30b46145c2e0819703321b8c388807f13ca092c3ba85010fa1016e06e844704520aea02ac0470f95010e155868a805f011c3e5802f08761efa017c043005e06340c581890fbe1e8c0d5870c805f015402d824700861f3401287c90be601d43b8807f005e13f405680430fc201fc3e485f3000a1aec23187df04da098c38640ad85d604ac321867d029a088c694402f85d617cc2d1812b060a17546ae86430d1219f42a5814d03c220e401782c680eb168c18285010baa19f444b405b808604cc12580c90ee21c3412d87e080ab010c01282eb0f9217cc2d1812b060a061c02d80550ee201d43e680ad0496020c38640ad800a0cbc19883330dde1f7c1c4835106f20ddc13a84fb161501d622980d080ab016c0c387c9000a04cc03f87cd056e2c8411d84530fbe1a1c0b38d510309010e17587c90be6168c2498481008e157c2a685c10dc619dc1638271008600840a28011165d010e2498481008e157c3e4804305d615342f985a30b821b8c33b82c704e20a3a021c4930902011c2af812b0b461f242f982eb0a9a15142e086e30cee0b1c37586410dd21a7400280cb0dda0f541e9814f031202d400280430236089c5e24043806601d408181b3064a0cbc1138b0d1766010c30c8054808f04dc3df8047015a1f0c12b87c9060a169468d829f072604bc218818f0b4a113c18287c70f8217ec27e85631a961b3a14fc047053e0aec06e87408577001400c8011081e0a5214fc0ad008e0c143e185a504ae0e4c097818f889e1f2419783330cae091439287c70e121e0c2fd84fd010a063a137c3890f79095e3de80ad0712011a056c049008d00963e4832f06660092024c32d066211141af4047808e012405641c3865a0cc41fc40ad865a0cc405683f90e2102b6131807f049e1dd2024c0470f8a1efc1968331009211241b240498e8210a409785a50f92001414f86af0d6219dc2d4804900fe0b8c1ad82230591012621480050f920d4c06482c1003a123c1968331043a02b402487a305c62c8415583f902ea095c0e24049831a)) (q (ReplayFast.packedGroup 6 0x842b9800304ee2fda021c005005a008400c801105f201b201cc021004a001400c801d091e0044669868d01e61f1c01c802d05f201ac66a81a319e6023410d82d108cd00e601084070f8a1efc021802101e60a1407c850b0f2a1d041718038808700843df83330d1a015466a80f3037e0c3c0128019065a004408e811b00d604fc679808d0b220034094804280ab0084669856b00ea0a1c01081fd01e60a14189827f063500e601280050155009602a80250e4a008401c889d0f4602043e382590eda0234685408180aa008401287250072019c02bc4e10411015601c8025004215cc3928709050a0c4c07684cb0f8e18342708ce2807300e4384804984aa1d5a01cc03900421d5c3c182a700e500e601c8021004a1c943ab8cd30d1a335413b804304d61f1a021c01d091e086c6794025809200943ab82b30073010c3d140258092015c01287c701160082012c049004222743d182a9004a1e0c02a803880af015c0128005005a040c19783330cae102a03ac60d09c2165a02bc07500ae1e8a03ac043009101ce44e87a2804b040c0248021113a1e8c154802500e6004400c806d0f8e0074247821b0f06351c277407380920e5c01081030022006403684e1009201cc06b85e703ca0cbc19982db07d6102a039c049072a0d22024c10300321204244801100d201240398cd50eae0acc15687a300ea13940f1407580421834645816b008e1e0a039c04900fe0acc3ab4049803200440818069009201fc154878300ab072410140498eda093c3844025804a0aa43c18055004215ac04b80f9004a0acc024875700e60cbc199865700ea1c24010860f19de1d0203ac0e706660cc40a0827503220c0c03a812d0c3e18f43e582f101021444386408182f220d203ac2c103f501ce16081fb004209dc04c81c900e609343bb4073804215ac04b821f01f2039c18180050842008413b8099039203e40b9801d091e086416a82f7049a1cea02ac021004a0acc02a82d300490126024802500af0aa43c140498206009415482b300ae012202dc39702a1015e010805584ee02640e4875680930084024856b00ae025c02a40578102008400e848f065e0cc404180850ede03e413b807280ab0084024832f0666195c0b280810662050402a805701d2016c03a845d011e021c3ac840b05f1023e002877502ea10ac66886af0d4a0f743b84075804201d43bb875301170e6431f4075810203a404387bc80b71bfc043870a80af01240408021003a123c197833100b61bfc07c827700ae01ce0b9837d0bc633fa02dc24b0eda015e04382590fa90156010801d0efa1c6404380f904ee1f640b98099011e178c03982dc80931d8c04180870e02092c3c240478ad60a8a021c89d004100963d182f5054a0086012802103861f1a01cc2590ed90086010826503e1009601281d7004100be18b8708804b1d040128005005e1024598402f805e0094010803906920e6c099831f0e2d00e6292832f066600bc07a83eb0bc2179c2ec85610cae0f5c2968021005e0dfc15e80210072173416f87c9004a00140218afb04c60aac0e2404384c61c5201cc4270a9235f40c587c90bfe0094002857d0db61adc021878d05da09f2017c025000a00640088413052900960128d1b00410096010870900920e4c13387c680431f2c02b87c9000a124c240855f00ea1efc2a68025085e0084287402580421efc3e4854d0be6015401c8453092612042af8025065e0cc4199879d03ea07640a087f10a62313437181cf06de315a010c0210f7e10bc02b4021808e022c0568005092612042af80750f7e1f242a6805b016200bc01c809106de17cc229832f0666170437186470aca008432b87828043001400c8011081e0084016839500d102b600284930902157c03a87bf0f92153402d80b1005e00e4048836f0be6114c12280570b42170405686e30c8e158c13c40ad80b6001424984810abe01d43df87c90a9a02c4017803901220dbc2f984530b821b8c056864681632bac578846915b502b612280250f9215842b18d0704ee1e6a048c005065a0cbc19985d3189611a4621405b8f7e1f242a685f300aa00e42298025000a0cc4199879d03ea07640a087f10b42170437486e30dae073c6aa85010eee01fc15582b7056a1e34398875d04ee07244a3404780aa1f1424984810abe1efc3e4854d015a0b7c0e3805b0f7e1f242a68075092612042af80050626011c12284911829011e3df87c90a9a011a02dc7bf0f92153419783330cae0244023c04708d2016a023c7bf092612042af80250666011c6304091865e0ccc32b840880ab1f2c02a808b8b42015e01281fa80ab1f2400287cb00ea1efc21a80430bfa0154197833300ae195c35886c708ba124c240855f0b8216f420480ac80af00143e480750f7e1f2c21a80430d661b5c012808b0efe159402b8d550e420aac03f87a30ece2564128879e811700143e480750f7e1f2c21a80430d661b5c35b85fd0072114c012808b060e159402b8d55055601fc3d180910c9216840f682f512410246280832b12b21c72045c3330662050400287c900ea1efc3e5843500861ac436380550bfa1e2c2d085c101160bbc03f408b892612042af80550f9217f43e587bf000a01d421a80430d621b1c29885a10b8202b435b845d0072114c1978333058a1d8c28082f30c91) (ReplayFast.packedGroup 6 0x6c299848d00320d5c0168a93150e2a2c0788a83151a06d4149804514de0cec0198004805b116c22c802b068e00fc1938037045e2b4455e8aad15562b540da8293008a2a04139800580ee186a000c03f000a17d422a845715ca2a3c2558323006e0f442dd802d0001003602481030ae600fc01585dd0bd2360c02c8a4d0b3a00346c884a1023629cc01b8297156a07a46a140598b220162024c0351b1206ba020c53514de00cc45640358bba17a41f6803500820f640248d830b3236041f6817d08aa11640b880cc809300fc19a845508b2035c54780cb01da0fbc1f980290092235a06bc03f066a0f2406540cd8242044a065c3ed08aa11640148a2700b2032a01ac0cd0056294c5268d8f006a2a6c06b803e819b00ac22d8ae114f22b3c015845b15c208e454d40418082036201ac03f066a03b41d8803480830fb402c8459144a00fc19a80050bea03b41d883c91b062a3c5258ac100822ad202cc0050bea05f422a81710bd2115c220844b01be048201fc0fb00b217ac2ee852d01f600fc02c8626807f03ec01f805915b2033453f8ad6807f03ec01f802b0bba115422c85e9081227a42cb40cd81f601640158a53159a0f6431283ed01f6016401f8add0bba11642f484cf0aea1654518403f807e03ea024c0050bea115422b855b1b0d01062ee8171000a17d452583210bca11640bb80410092232c143855b05b223ac17288c48093115422c83fd145901062ee8171000a17d4525832102fa11642f48a0511be0a1c15482a113a900fe4f7802b80560f0a016c145089500ae024803f02922a8c0668149005a07cc01584ad037a1944316891f0082340c1a68239124d01260a480e70bd2177401f859902fa05c409280ea807f00b40a481f3007e038c5218049092a2b1a024c02d01c6290c6c184550bd203e402480fb954a29da07cc3450c11038e01f81491182039a01fc0e3029200b4085803f1b0607cc015834501f21a9c35a892704722b3a07cc02d029207cc015862b0c5218c432680fb152234d457140e3829200b4085803f096207cc00285f5149612540718a77046a2afa071c17d02e20fb409280050bea115c22a85e908b2044c220844b01c631aa078c45908ae2922076c3c901da2b2c54983b11b022b92076c3c9078a0ecc5448d81158903764fa83f71191032e1fb88d2805b05c40be802d0196047c5338a95030211640bb8d8908ce03740838d83007e235455a8345155100b654a8a67030205f422a845902e205dc54380ed08ce00b420440418056242a01fca4d001a0104354402d950e360455a802b0ae603c42c8803f157a00b455840f1805629346c881f7197503b600285f5152a05f42ee845508b205c42f483ed024a044c2cc8a4b155e08dc55d40dd830205f42ee845508b205c40bb85e90b320372075c45508b2044a02cc00506ba17d2020cc7f005601040ee805881d3204c40883f5102d035e25180d681bb044c23340d783be0cda002c0dd01ae001422a84590ab61022073c22d15d1035e22b845501ce035c2ee8171191610b40c0817d02ee03ac07480d908ce0c5456140e981ba06040be845508b205c40bb80ed0b5e03a408982b708cd03b607380d708aa115c49640eb81ba156c00240e981ce035c44c40e781ba03a425a80e70772051a074c0e7076e0ee42f280050bba109c2e780dd05122a22073c5e5000a177421385cf01ba360c0738ac5079a0a245474049949a003402489ea81cf03746c184b501ce287c54740e781ba360c09d8ade81bb17742f284270b96001606b800501ba24ba002c45508ae00140738429085e24e2073c45708aa001449984351261037606b845508ae0374368892881bb115422b843281af05c4213817701ae055a06cc45508b200a206bc0d70bba115422c85e901be0a246c48599022606ba06bc42702e205dc0ac40d190fa10d444240c98aba155403640c58b5624ea00ec393003a197a05ac07d09ee0862059c1970a2d02c626181b7096216342c3853b015b13d40364003800618da055c0030b09026e00184648133000c69d409780060362049c003027102460018620811f000c04d408b800606ea043c00308fd021600188c68107000c65440818006169a03fc00301e101d600180fc80e7000c5c040238006008a036c003093101ae5ad883280af015c580405b845608b45a04057845608b45a64039831a00e202ac18d0651014e0d280c48093079c0ff40478a121a7a021c0030042024a01cc5f7074100be2fb85be804b0aa4438402183722c7200ec63f001d00662618201197900462c4858f0bdd0016218843b086e2972001c00300420994039802e80070014001802100221f1c306820519c61ed2008c021003a001602480030eae1f1c38480210c1a006424481d3199e359c3d182530ed9000e3e38025000a000c3ab82690e11000e012800300720cbc01083330cae00440238cd504da102a008c011003201b402d402d8a6a0a2a012c7c700720064008802500d20e5c31f8020804b015c010400580421e8c308807f000a33542db8046800b0014010801d89c21f1a002c20900421e8c01c8019002222740344003804a001400e848f1736000c03f821917b9000e01c80430e660cbc19986570fd603ac002802d00a60094010856b0322044431c80030d0a1e7c17084410d962002001c005004a))) (q (q (ReplayFast.packedGroup 6 0xb6c0ad8ae106f6254a028c093014e06b41c6805102b5024e0128085801e00a40088201024e156405888508007137c2c584d90066016418085b10b6a000a028c051040500960148025072a12944a94025801e00a404c82df068603ac25989530ab207240df8024805322f400884e1001e08042ac8b1d016a27a41fc4011812a00a400880bd005200446618d61127900a6042802907da024c0f285428127024c0428011019d02de4d0824f10f100a60148b30815b25644c540298126021404a8011013202e406b8b1d015a150c29485d90c26035408b811d040a012c16582cd1a0e00a405b40d58022024c04a80991592104410c8215090a0b2c1028c1b1a4d02b6281814b021a33ac16680ac812733a4042c093010a004444e8952810b0254042806701250216042809380222cfc04940d185ea0852042c099010a0c2c0d482f5190a03540688113166103560428c8501320c2c0d482f5082203460088b1d040a324c07f804a819713d40654093802221da03ac09300ea0062067c00f0ba2262a04ac011012a082408740cb859e085a064c16f02fe028a04ac095019206a4646800f01a9032610480111279030e061885f049e261a061c26704a220f204dcb57013502ce64a826704a22122052ccab04ce0944403409b90aa093c4c0403981320b7c04d802f049e26c44dc89030072261a04dc09905be099c128881d109220f401c8842812b08240088cc2810b00444a940299a5605b4675848500810046014809508c2003c2e88011010902560088029012a03bc00440958052057400880950c22338c09a4095801e174409a4085826a03bc0144045855e2142014c0110052011405c407f869631c202fc49d12a101761f68220808b03041cb8cae805332bc008cb1d0022181c00885090ba200a201dc09905be02fc01d826313f227fc4fe89f70b4202ca01dc0a9007500a604c820900ba017c0328205047e00442848ce30c2617642a180b900420e2c028807f060201142048029166101fe04c8021041e00f408e8b3102d200a202ec05d002214242a18a9f00d30364428401f8826007c598405d99d2004201dc8750076218a00ac015081100ee59080d1085210ac43f402d82261044598402386fe037c04280e7040e2cf451c401180420c4404c8011005a08141048c85039a072c02e8a37163a0294040802308c2184456480690afe00ec015870501e231c201ec0210622083c166807f0031008e6428081163a0084188809905fa0bd44aa8c71007a02540d280650cc601ec011821b01b6030c23e848d0a5d02564288069007601c42098b310af6042446d408785ae099c27580e8810b203c13388d881030e6c1c2857880bb025411f839b070a1b7201ac6631a8900b663d801181de08240338011040a07340e48b1d010a032c648837f10a20174046802106220264016809105ee0bfc00c8955006a006c10981010192160c2cd85d708d60f84322809905be12cc07580e319da064c27c826506b100d60468021062201cc01a8086805b081412081c9039a01740338063011a0084188802d0136084c107807b01920c0400c86050b060402016c08d062200b404080f3051e156c18040cb90a228dc05085790a4233b2042c85100ce0212043c35d0e5900460778021013203b40658a37040a21440e6805b010e0044109807d06ca055403880c900ae12dc19e83d100da1a4429986bf093d0046043819d0412008407680cb040a0904033808d06220264039857f006a02040388851096604245988011051d021e02d80cf01d902060438080819f08240658205039207344288a3700ce018c0468311096633b41328521122215e405080cf005a0392067c8510ae6026403880f3019e0c0437285bb0ab60c8c580405b80b633d2065c021019633da079c02105960844064828e81e313dc4aa80c914f503b61048067001e15640e4808510a101c615c8b1704662d52012c071139e00944fd407184ca01c44e140eb93f2099451c40e7939e099c42740e3948209944ff40df90f2099c51f40dd81ba099451740dd81ba27e2038c0711295035e2ef85ed0a5102c60588474810b021413280d681b3141413180d78d1e2322066c11502320062017c82710be221c447802f108902c604282650162094406640cb83de032a066c2b112f9032e00788e301050306060825d04be218a05fc9f304c621ca05bc117023a0062058c99704a22872056c4e71592045c00c40a9909e21e4155886281331af40e8409782de05fc054408b913a3584274408780f6022a042c23d04f61962040c0bf0031001e003830080f305b46894045862203d40cd80450cc6047c032809880ef068c04680188093028404f80f319a60064043804900ee021403d8142802f0c2c00b803f006e02b2000c00101610046000801080ef000414d4059800214aa025c00100f1012600080f6808b000404b40418002012a01fc0010b0100de0008540806b00040a9403380020202016c001016d00ae00085ee803300040c1400d914a229c1f788a8800b0b2c13b8d92800300d4000845508b210240d740018092040c2b9803f005617742f4800d0b32046c0008005052e129c2558af6800b00fc54983bb0081000601580490bd2177400685990236165c081857308b611641a3803f064e05f422b800111c20e9c1d282a1015e) (ReplayFast.packedGroup 5 0x72c11f80cd00f6001a002c02d004a0fb4005801109c2003c26b8003099e026416f80790492337c0df81cb041601bc42880a904c602744fe89c313f21b242b285fd0d661abc33586d70cee15f42a4828f04e2001414c855713b900b6012800b002213840078411005a00c62b88d48805b0044270800300d10096008800b1662138442882030392007600180a9017e098c4fe83fb13f1002e00e8b1d0016000c04c89591592034200ec01d000602b200ec01d002213840128411163a0264065800f0006262c1858615005615c417a8c930405009600884e1001e2cc432f8003005a009420080b6804b000c012402d8006203c12788b2804b21d4127899c8017262c001c041011a0c440088045163a00b4001803d0042009412484c3197a002c0248088801700b4001804500220104046803d004a09242618cbd113a0c4458e800b013235942bf803f00b2183c0188b30808b01040ae803d000632ba016c03d000600b201ec041007a0e5c245403d8022010466784c319e602341888003013201140d18d09009e15bc0308077007a01ec10d4045802201041368cf3000635842b788bd008a002c6b2805d04362cc4640841080830044001808b127900c6474803104ba09841df403180be00c413283ac806322841fb894e805b13a4008402583de36ba00cc01109c62ce2001c0030352357c008889d001e009400884e300320262014c9b113720154481402582ba08042ac401985ea2ce2001c003003200c4685401b8986010200cc00300ce22f2003c0e1011d000e01480210022001c00d84df000608044a9808d0ab220d42f385db0106102c5f54003803600840088099019200640468a97163a009454c8002804b00a400380a7072a0374598401b800e00a4008800f09c600941008b1d0ab233ac41a802c803300a44a940078042004404c8007033a006c0288201010a02444f481270ae6137c2b4859100b6015c2558063062202342ac80830032178c29983e10a8e0a0c03883d10ded018e58e8099016a0d9417b8155042a085c0e0828e80a3001c014819d014600c604689528037001c6b98029004200440288201010a2b8426f856907c6254c2ac80830bb614fa003c0290042004404c809309b20254058820100c62c7401880a1013e0e34559801b0bda001c2798075041e145200dc5910b2615a40018249061a05ec18089e3042e0fac062801b075500c626f833f09b2025c1b1800300fa272c1ba803100e502c60498011012a00a40108099014e03241c68003163a0d3c1014095812615a400884d90052008404c80510402018c58e8095071a2acc0b489530ab2083c00340958022)) (q (ReplayFast.packedGroup 4 0x26400780050006001c35682f50102008c1aa400b8402002a007c005000631ea005c37b0101001e002800310d63214001800510d60c2c04c800b000e32342308611159205b458e8081019602d4086837d0e0a00aa003c01100160804001800510d60c2c04c800f163a214405a8007034a138c00c808119d60b341be86630b3d001e001806b10d6026405282b10136049c17d8087000d002e001800510d60c2c0088099001606941018b1d002a007408a804b00a60b3400d401d92921b0c00d4015834a0c2c6438ca10035002e001800510d60264052806f10a2042c17d8007800621ac04c82f505fa00e41198003016621ac04c82df05f60bd401c80c309f200bc12780290256240a002c00b000e002c008800504022bfc0b683730132090c270800f000600741f680150826102408d803102ae1124221803a803b0044002800b04020dec27084d706e6214457f804d1662007c00e40158016004400289e909c2135c26e820106e6016c1bd8aff0dea0084209810300ca046c0218071015e00544aa802506c90056108801500d9009604c83010b92015c1e880d2803f05e40b6820100ba0a7403281210176010a002c00b000a001e3098d10800b00144ac801109c2007a002c025001600b40038079008e0012003c00b0622008408c8b1d0406) (q (ReplayFast.packedGroup 3 0x26442881f9001e01c408288a2801f0bd41418c1b043615b426180128017000c0008007001201bc5988c8510a207e406340078002000c06040058002000c087400180060014005800108c231ea000c0110016137c26c800706220014001802101322c7400085910b16164c0078c8507d20204289805900660b3c2bf84f5015616e401b8027051d000658e80110016137c26c800706220014001800f190a3234308808102da144c1bd81cb000216642b38569139601fa005c00b190a003a005c007000a000c008800b001e00540d28b1d000e080c008800500060264271808105ea08fc1888955043631c403d8034802b) (ReplayFast.packedGroup 2 0x600440008005000e20b40f54007800a25640034005800200140018134800b001c0058611000a0c4400080030042004404c8c850a12136c26a8009163a01bc00b80130afe01640158b3110a215a408581f90019002e000801109d200140038c850022002c20880010ade000c004806f163a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18297 : (runProg 6 (evenMask 217) (s18297,get4 s18297 0) p18297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h70 h82 h88 h90 h92 h100 h102 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18297 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4728,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,(R Z5725 u106 106),Z1006,Z1006⟩,⟨Z2261,Z7622,Z2261,Z2261⟩,(R u63 Z3272 63)⟩,⟨⟨Z300,Z4890,Z300,Z300⟩,⟨Z1287,(R Z6100 u70 70),Z1287,Z1287⟩,(R u113 Z2528 113),Z3614⟩,⟨⟨Z562,Z5097,Z562,Z562⟩,⟨(R Z1550 u86 86),(R Z6731 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u63 Z2826 63),Z4000⟩,⟨⟨(R u79 Z755 79),Z5440,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2038,Z7159,Z2038,Z2038⟩,Z3095,Z4428⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u22 Z1078 22) 24),(R (R Z5765 u36 36) u100 100),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2344,(R (R Z7685 u92 92) u118 118),Z2344,Z2344⟩,Z3324⟩,⟨⟨Z397,Z4926,Z397,Z397⟩,⟨(R Z1390 u92 92),(R Z6220 u82 82),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u49 Z2544 49),Z3719⟩,⟨⟨(R Z614 u92 92),(R (R Z5153 u36 36) u100 100),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1656 u88 88),(R (R Z6906 u70 70) u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u24 Z2878 24),Z4076⟩,⟨⟨(R u79 Z788 79),(R (R Z5471 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2121,(R Z7243 u82 82),Z2121,Z2121⟩,(R u63 Z3127 63),Z4512⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4803 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R (R Z5787 u36 36) u100 100),Z1168,Z1168⟩,⟨(R u102 Z2382 102),(R Z7768 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3456⟩,⟨⟨(R u65 Z447 65),Z4989,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z6512,Z1447,Z1447⟩,(R u113 Z2623 113),Z3793⟩,⟨⟨(R u79 Z660 79),Z5218,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R (R Z6999 u70 70) u118 118),Z1765,Z1765⟩,(R u113 Z2953 113),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z938,Z5595,Z938,Z938⟩,⟨Z2147,(R Z7284 u82 82),Z2147,Z2147⟩,Z3200,(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨Z178,Z4847,Z178,Z178⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5870,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2476,Z7839,Z2476,Z2476⟩,Z3555⟩,⟨⟨(R u90 Z499 90),(R Z5037 u106 106),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u22 Z1502 22),Z6660,(R u22 Z1502 22),(R u22 Z1502 22)⟩,Z2691,Z3868⟩,⟨⟨(R u15 Z727 15),(R Z5285 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z7108 u92 92),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,Z3018,Z4248⟩,⟨⟨(R u24 Z975 24),Z5662,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2219,Z7448,Z2219,Z2219⟩,(R u127 Z3253 127),(R Z4664 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z5734 u106 106),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z7646 u92 92),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z328 79),Z4899,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1333 90),Z6132,(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u113 Z2532 113),Z3619⟩,⟨⟨Z581,Z5116,Z581,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6761 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2841 127),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u15 Z760 15),Z5452,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z2058 102),Z7171,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3100,Z4448⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4766,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u22 Z1087 22) 24),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2349,Z7722,Z2349,Z2349⟩,Z3352⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4933,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1400,(R Z6288 u118 118),Z1400,Z1400⟩,(R u49 Z2548 49),Z3739⟩,⟨⟨Z618,(R Z5174 u106 106),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6910 u70 70) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2907 u88 88) u118 118),(R Z4096 u106 106)⟩,⟨⟨(R u79 Z792 79),(R Z5490 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2133 u106 106),(R Z7254 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3152 127),(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4812,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1180 u88 88),(R Z5843 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2394 102),Z7790,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3467⟩,⟨⟨Z455,(R (R Z5002 u36 36) u100 100),Z455,Z455⟩,⟨Z1471,(R Z6564 u118 118),Z1471,Z1471⟩,(R u113 Z2634 113),Z3829⟩,⟨⟨Z689,Z5245,Z689,Z689⟩,⟨(R Z1814 u100 100),(R (R Z7029 u70 70) u118 118),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2965,Z4172⟩,⟨⟨Z948,Z5605,Z948,Z948⟩,⟨Z2152,(R Z7291 u82 82),Z2152,Z2152⟩,Z3222,(R (R Z4584 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4855,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 Z1199 24),Z6008,(R u24 Z1199 24),(R u24 Z1199 24)⟩,Z2491,Z3572⟩,⟨⟨(R u15 Z518 15),Z5045,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1509 22),(R Z6684 u118 118),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R Z2698 u100 100),Z3876⟩,⟨⟨(R u79 Z742 79),(R Z5294 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,Z7118,Z1977,Z1977⟩,(R u127 Z3050 127),Z4326⟩,⟨⟨Z979,(R (R Z5670 u36 36) u100 100),Z979,Z979⟩,⟨Z2240,Z7469,Z2240,Z2240⟩,(R u127 Z3258 127),Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1064,Z5740,Z1064,Z1064⟩,⟨(R Z2293 u100 100),(R Z7670 u92 92),(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z340 79),Z4903,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R Z6164 u118 118),Z1341,Z1341⟩,(R u113 Z2536 113),Z3637⟩,⟨⟨Z590,(R (R Z5138 u36 36) u100 100),Z590,Z590⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6777 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2850 127),Z4032⟩,⟨⟨(R u15 Z764 15),Z5459,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2066,(R (R Z7186 u82 82) u118 118),Z2066,Z2066⟩,Z3111,Z4470⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4774 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u22 Z1091 22) 24),(R (R Z5777 u36 36) u100 100),(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2355,Z7756,Z2355,Z2355⟩,Z3417⟩,⟨⟨(R u1 Z414 1),Z4955,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z6456 u92 92),Z1404,Z1404⟩,(R u113 Z2569 113),Z3759⟩,⟨⟨(R u79 Z645 79),Z5183,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6916 u70 70) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2911 u88 88) u118 118),Z4108⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5503,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2138,(R (R Z7263 u82 82) u118 118),Z2138,Z2138⟩,(R u127 Z3163 127),Z4538⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R Z5848 u106 106),(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7807,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3495⟩,⟨⟨(R Z482 u26 26),Z5010,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1490,Z6600,Z1490,Z1490⟩,Z2669,Z3848⟩,⟨⟨Z697,Z5264,Z697,Z697⟩,⟨(R u102 Z1899 102),(R Z7048 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2991 u26 26),Z4188⟩,⟨⟨Z966,(R (R Z5616 u36 36) u100 100),Z966,Z966⟩,⟨Z2156,Z7348,Z2156,Z2156⟩,(R u63 Z3233 63),Z4632⟩⟩,⟨⟨⟨(R Z193 u100 100),(R (R Z4860 u36 36) u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1235,(R (R Z6036 u70 70) u82 82),Z1235,Z1235⟩,Z2505,Z3582⟩,⟨⟨(R u79 Z543 79),Z5054,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1516,Z6697,Z1516,Z1516⟩,(R u113 Z2738 113),Z3881⟩,⟨⟨(R u79 Z746 79),Z5303,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2002,Z7131,Z2002,Z2002⟩,(R u127 Z3063 127),(R Z4344 u106 106)⟩,⟨⟨(R u24 Z983 24),(R (R Z5709 u36 36) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2245,(R Z7481 u118 118),Z2245,Z2245⟩,Z3264,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),Z5748,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2319,(R Z7677 u92 92),Z2319,Z2319⟩,Z3317⟩,⟨⟨(R u24 Z365 24),(R Z4914 u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1367,(R Z6196 u82 82),Z1367,Z1367⟩,(R u113 Z2540 113),Z3661⟩,⟨⟨Z604,Z5144,Z604,Z604⟩,⟨Z1629,(R (R Z6899 u70 70) u118 118),Z1629,Z1629⟩,Z2860,Z4048⟩,⟨⟨(R u15 Z768 15),Z5463,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2076,(R (R Z7200 u82 82) u118 118),Z2076,Z2076⟩,(R Z3120 u92 92),(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4783,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1095 22),(R (R Z5783 u36 36) u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2364,Z7762,Z2364,Z2364⟩,Z3434⟩,⟨⟨(R u65 Z437 65),Z4963,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,(R Z6476 u92 92),Z1414,Z1414⟩,(R u49 Z2597 49),Z3763⟩,⟨⟨(R u79 Z656 79),Z5189,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6944 u70 70) u118 118),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u49 Z2932 49),Z4130⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5507,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2143,(R (R Z7276 u82 82) u118 118),Z2143,Z2143⟩,Z3175,Z4550⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4837,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1191 24),Z5858,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7822,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3505⟩,⟨⟨Z486,(R (R Z5018 u36 36) u100 100),Z486,Z486⟩,⟨Z1496,Z6636,Z1496,Z1496⟩,Z2682,Z3861⟩,⟨⟨(R Z721 u70 70),(R (R Z5271 u36 36) u100 100),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u102 Z1952 102),Z7063,(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z3002,Z4224⟩,⟨⟨(R u24 Z971 24),Z5650,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2191,Z7391,Z2191,Z2191⟩,(R u127 Z3249 127),Z4648⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4866 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1264 90),(R Z6068 u70 70),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 Z2524 49),Z3591⟩,⟨⟨(R u79 Z551 79),Z5089,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1533 90),(R Z6713 u70 70),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u22 Z2768 22),Z3976⟩,⟨⟨(R u79 Z751 79),Z5311,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2025,Z7136,Z2025,Z2025⟩,Z3087,Z4360⟩,⟨⟨(R u24 Z987 24),(R (R Z5713 u36 36) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2252,Z7578,Z2252,Z2252⟩,(R u63 Z3268 63),Z4712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4732,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5731,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2275,Z7629,Z2275,Z2275⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z308 15),Z4892,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1320 90),Z6108,(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u113 Z2529 113),Z3615⟩,⟨⟨Z565,Z5099,Z565,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6748 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2834 127),Z4004⟩,⟨⟨(R u79 Z757 79),Z5442,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2039,Z7162,Z2039,Z2039⟩,Z3096,(R (R Z4432 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4758 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u22 Z1079 22) 24),(R (R Z5766 u36 36) u100 100),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2345,Z7688,Z2345,Z2345⟩,Z3325⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4927 u36 36) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1392 u92 92),(R Z6224 u82 82),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u49 Z2545 49),Z3722⟩,⟨⟨(R Z615 u92 92),(R (R Z5154 u36 36) u100 100),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R Z6907 u70 70) u82 82),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,Z2880,Z4080⟩,⟨⟨(R u79 Z789 79),(R (R Z5472 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2125,(R (R Z7246 u82 82) u118 118),Z2125,Z2125⟩,(R u63 Z3128 63),(R (R Z4516 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4809,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1176 u88 88),(R (R Z5788 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2383 102),Z7781,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3458⟩,⟨⟨(R u65 Z449 65),(R (R Z4992 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z6516,Z1452,Z1452⟩,(R u113 Z2624 113),Z3794⟩,⟨⟨Z669,Z5219,Z669,Z669⟩,⟨(R Z1789 u36 36),(R Z7004 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u113 Z2956 113),Z4160⟩,⟨⟨Z939,(R (R Z5598 u36 36) u100 100),Z939,Z939⟩,⟨Z2149,(R (R Z7285 u82 82) u118 118),Z2149,Z2149⟩,Z3201,(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨Z179,(R (R Z4849 u36 36) u100 100),Z179,Z179⟩,⟨(R u24 (R u22 Z1196 22) 24),Z5871,(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2477,Z7841,Z2477,Z2477⟩,Z3559⟩,⟨⟨(R u90 Z502 90),(R Z5038 u106 106),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1503,(R Z6668 u118 118),Z1503,Z1503⟩,(R Z2694 u100 100),Z3873⟩,⟨⟨(R u15 Z731 15),Z5289,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),(R Z7112 u92 92),(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,(R u63 Z3024 63),Z4320⟩,⟨⟨(R u24 Z976 24),(R (R Z5666 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2236,Z7456,Z2236,Z2236⟩,(R u127 Z3254 127),(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5735 u106 106),Z1023,Z1023⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z7647 u92 92),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z331 79),Z4900,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z6136,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,(R u113 Z2533 113),Z3620⟩,⟨⟨Z585,(R (R Z5117 u36 36) u100 100),Z585,Z585⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6762 u82 82) u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2846 127),Z4020⟩,⟨⟨(R u15 Z761 15),(R (R Z5454 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z2059 102),(R (R Z7176 u82 82) u92 92),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3105,Z4452⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4769,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u22 Z1088 22) 24),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2351,Z7736,Z2351,Z2351⟩,Z3355⟩,⟨⟨(R Z404 u88 88),Z4934,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1401,Z6292,Z1401,Z1401⟩,(R u49 Z2549 49),Z3741⟩,⟨⟨(R u15 Z621 15),(R Z5175 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6912 u70 70) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2908 u88 88) u118 118),Z4098⟩,⟨⟨(R u79 Z793 79),(R Z5491 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2134 u106 106),(R (R Z7255 u82 82) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3153 127),Z4532⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u22 Z1183 22) 24),(R Z5845 u106 106),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R Z2397 u106 106),Z7793,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3488⟩,⟨⟨Z459,Z5006,Z459,Z459⟩,⟨Z1478,Z6568,Z1478,Z1478⟩,(R u113 Z2635 113),Z3830⟩,⟨⟨Z694,Z5255,Z694,Z694⟩,⟨(R Z1815 u100 100),(R (R Z7034 u70 70) u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2976,Z4176⟩,⟨⟨Z949,Z5606,Z949,Z949⟩,⟨Z2153,(R (R Z7292 u82 82) u118 118),Z2153,Z2153⟩,(R Z3224 u118 118),(R (R Z4588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4856,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1200 24),Z6012,(R u24 Z1200 24),(R u24 Z1200 24)⟩,Z2497,Z3575⟩,⟨⟨(R u15 Z519 15),Z5046,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,Z6685,Z1510,Z1510⟩,(R Z2699 u100 100),Z3878⟩,⟨⟨(R u79 Z743 79),(R Z5295 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1978,Z7122,Z1978,Z1978⟩,(R u127 Z3051 127),Z4328⟩,⟨⟨Z980,Z5700,Z980,Z980⟩,⟨Z2241,(R Z7472 u118 118),Z2241,Z2241⟩,(R u127 Z3260 127),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4747,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1065,Z5743,Z1065,Z1065⟩,⟨(R (R Z2294 u100 100) u106 106),(R (R Z7671 u92 92) u118 118),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z343 79),Z4906,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,Z6168,Z1343,Z1343⟩,(R u113 Z2537 113),Z3639⟩,⟨⟨Z593,Z5140,Z593,Z593⟩,⟨Z1606,Z6783,Z1606,Z1606⟩,(R u127 Z2852 127),Z4034⟩,⟨⟨(R u15 Z765 15),Z5460,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z2070 102),(R (R Z7190 u82 82) u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3114,Z4472⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R u22 Z1092 22) 24),(R (R Z5778 u36 36) u100 100),(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2358,Z7758,Z2358,Z2358⟩,Z3418⟩,⟨⟨(R u1 Z415 1),(R (R Z4956 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1411,(R Z6460 u92 92),Z1411,Z1411⟩,(R u113 Z2570 113),Z3760⟩,⟨⟨(R u79 Z646 79),Z5186,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6930 u70 70) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2912,Z4112⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5504,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2139,(R Z7264 u82 82),Z2139,Z2139⟩,(R u127 Z3164 127),Z4540⟩⟩,⟨⟨⟨Z141,Z4834,Z141,Z141⟩,⟨(R u24 Z1187 24),(R Z5849 u106 106),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7811,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3496⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5014 u36 36) u100 100) u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1491,Z6612,Z1491,Z1491⟩,(R Z2671 u36 36),Z3849⟩,⟨⟨Z709,Z5265,Z709,Z709⟩,⟨(R u102 Z1901 102),(R Z7050 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2992,Z4196⟩,⟨⟨Z967,Z5629,Z967,Z967⟩,⟨Z2159,Z7357,Z2159,Z2159⟩,(R u63 Z3237 63),Z4636⟩⟩,⟨⟨⟨Z194,(R (R (R Z4861 u36 36) u100 100) u106 106),Z194,Z194⟩,⟨(R Z1259 u26 26),(R Z6040 u70 70),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2509 49),Z3585⟩,⟨⟨(R u79 Z544 79),Z5056,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1520 22),Z6700,(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u113 Z2739 113),Z3882⟩,⟨⟨(R u79 Z747 79),Z5307,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2009,Z7132,Z2009,Z2009⟩,Z3071,Z4348⟩,⟨⟨Z984,(R (R (R Z5710 u36 36) u100 100) u106 106),Z984,Z984⟩,⟨Z2246,Z7485,Z2246,Z2246⟩,(R u63 Z3265 63),Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4751,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),Z5749,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2328,(R (R Z7680 u92 92) u118 118),Z2328,Z2328⟩,Z3319⟩,⟨⟨(R u24 Z369 24),Z4917,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1381,(R Z6200 u82 82),Z1381,Z1381⟩,Z2541,Z3680⟩,⟨⟨Z606,Z5145,Z606,Z606⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z6901 u70 70) u82 82),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,(R u24 Z2866 24),Z4052⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5466 u36 36) u100 100) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2081 u100 100),(R (R Z7233 u82 82) u92 92),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z3121 u92 92),Z4492⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R (R Z5784 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2367,Z7765,Z2367,Z2367⟩,Z3437⟩,⟨⟨(R u65 Z440 65),Z4965,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1415 u26 26),(R (R Z6488 u92 92) u118 118),(R Z1415 u26 26),(R Z1415 u26 26)⟩,(R u49 Z2598 49),Z3764⟩,⟨⟨(R u79 Z657 79),Z5211,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1736 u36 36),(R (R Z6977 u70 70) u92 92),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2940 113),Z4132⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5508,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2144,(R Z7278 u82 82),Z2144,Z2144⟩,Z3177,Z4552⟩⟩,⟨⟨⟨Z172,Z4838,Z172,Z172⟩,⟨(R u24 Z1192 24),Z5860,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7829,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3506⟩,⟨⟨(R u90 Z488 90),(R (R Z5019 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1497,Z6649,Z1497,Z1497⟩,Z2684,Z3863⟩,⟨⟨(R Z722 u70 70),(R (R Z5273 u36 36) u100 100),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u102 Z1955 102),Z7081,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u90 Z3004 90),(R Z4228 u106 106)⟩,⟨⟨Z972,Z5651,Z972,Z972⟩,⟨Z2212,(R Z7423 u92 92),Z2212,Z2212⟩,(R u127 Z3250 127),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4879,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1265 90),(R Z6080 u70 70),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2525 113),Z3595⟩,⟨⟨(R u79 Z555 79),Z5091,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1538 90),(R (R Z6714 u70 70) u82 82),(R u90 Z1538 90),(R u90 Z1538 90)⟩,Z2806,Z3984⟩,⟨⟨(R u79 Z752 79),Z5431,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2027,Z7152,Z2027,Z2027⟩,Z3091,Z4364⟩,⟨⟨(R u24 Z988 24),(R (R Z5714 u36 36) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2254,Z7582,Z2254,Z2254⟩,(R u63 Z3269 63),Z4716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z5732 u106 106),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2278,(R Z7638 u92 92),Z2278,Z2278⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z309 15),Z4897,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1321 90),Z6120,(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2530 113),Z3616⟩,⟨⟨Z579,Z5100,Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6757 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2837 127),Z4006⟩,⟨⟨Z758,Z5443,Z758,Z758⟩,⟨Z2040,Z7167,Z2040,Z2040⟩,Z3097,Z4440⟩⟩,⟨⟨⟨Z35,Z4764,Z35,Z35⟩,⟨(R u24 (R u22 Z1080 22) 24),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2347,Z7691,Z2347,Z2347⟩,Z3328⟩,⟨⟨(R Z401 u70 70),(R Z4930 u106 106),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1393,(R (R Z6228 u82 82) u118 118),Z1393,Z1393⟩,(R u49 Z2546 49),Z3733⟩,⟨⟨(R Z616 u92 92),(R (R Z5155 u36 36) u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1659,(R (R Z6908 u70 70) u82 82),Z1659,Z1659⟩,Z2891,(R (R Z4084 u36 36) u100 100)⟩,⟨⟨(R u79 Z790 79),Z5486,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2130 u106 106),(R Z7249 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3140 63),Z4524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),Z5832,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u102 Z2388 102),Z7782,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3460⟩,⟨⟨(R u65 Z450 65),Z4996,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1468,Z6548,Z1468,Z1468⟩,(R u113 Z2632 113),Z3797⟩,⟨⟨Z671,Z5220,Z671,Z671⟩,⟨(R Z1812 u100 100),(R (R Z7007 u70 70) u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2958 113),(R Z4164 u106 106)⟩,⟨⟨Z940,(R Z5601 u106 106),Z940,Z940⟩,⟨Z2150,(R Z7286 u82 82),Z2150,Z2150⟩,Z3203,(R (R Z4576 u36 36) u100 100)⟩⟩,⟨⟨⟨Z181,(R Z4852 u106 106),Z181,Z181⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5956 u70 70),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2478,(R Z7848 u118 118),Z2478,Z2478⟩,Z3560⟩,⟨⟨(R Z507 u106 106),Z5043,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1504,Z6672,Z1504,Z1504⟩,(R Z2696 u100 100),Z3874⟩,⟨⟨(R u15 Z732 15),Z5290,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z7113 u92 92),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,(R u63 Z3025 63),Z4322⟩,⟨⟨(R u24 Z977 24),(R (R Z5668 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2237,(R Z7459 u118 118),Z2237,Z2237⟩,(R u127 Z3255 127),(R Z4672 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4740,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1025 22),(R Z5737 u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2291 u106 106),(R Z7651 u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z334 79),Z4901,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z6140,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,(R u113 Z2534 113),Z3632⟩,⟨⟨Z587,Z5124,Z587,Z587⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6763 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2847 127),(R Z4024 u106 106)⟩,⟨⟨(R u15 Z762 15),Z5456,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z2060 102),(R Z7183 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3108,Z4456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4772,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u22 Z1089 22) 24),(R (R Z5775 u36 36) u100 100),(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2352,Z7753,Z2352,Z2352⟩,Z3357⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4935,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1402,Z6448,Z1402,Z1402⟩,(R u49 Z2550 49),Z3756⟩,⟨⟨(R u15 Z622 15),(R Z5176 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6914 u70 70) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2909 u88 88) u118 118),Z4100⟩,⟨⟨(R u79 Z794 79),(R Z5493 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2135,(R Z7256 u82 82),Z2135,Z2135⟩,(R u127 Z3154 127),Z4534⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u22 Z1184 22) 24),(R Z5846 u106 106),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7796 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3489⟩,⟨⟨Z463,Z5008,Z463,Z463⟩,⟨Z1481,Z6576,Z1481,Z1481⟩,(R u113 Z2636 113),Z3842⟩,⟨⟨Z695,(R (R Z5258 u36 36) u100 100),Z695,Z695⟩,⟨Z1817,(R (R Z7036 u70 70) u118 118),Z1817,Z1817⟩,Z2977,Z4180⟩,⟨⟨Z950,Z5607,Z950,Z950⟩,⟨Z2154,Z7302,Z2154,Z2154⟩,(R Z3225 u118 118),(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4857,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 Z1201 24),Z6028,(R u24 Z1201 24),(R u24 Z1201 24)⟩,Z2503,Z3578⟩,⟨⟨(R u15 Z531 15),Z5051,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1514 22),Z6688,(R u22 Z1514 22),(R u22 Z1514 22)⟩,Z2700,Z3879⟩,⟨⟨(R u79 Z744 79),(R Z5297 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1980,Z7127,Z1980,Z1980⟩,(R u127 Z3056 127),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u24 Z981 24),Z5702,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2242,Z7474,Z2242,Z2242⟩,(R u127 Z3261 127),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4748,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),Z5746,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2295,(R Z7672 u92 92),Z2295,Z2295⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z346 79),Z4910,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,(R (R Z6188 u82 82) u92 92),Z1364,Z1364⟩,(R u113 Z2538 113),Z3641⟩,⟨⟨Z595,(R Z5141 u106 106),Z595,Z595⟩,⟨(R u24 Z1617 24),(R Z6791 u118 118),(R u24 Z1617 24),(R u24 Z1617 24)⟩,Z2855,Z4036⟩,⟨⟨(R u15 Z766 15),Z5461,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2071 102),(R Z7195 u82 82),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3118,(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4780,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1093 22),(R (R Z5779 u36 36) u100 100),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2360,Z7760,Z2360,Z2360⟩,Z3420⟩,⟨⟨(R u1 Z426 1),Z4958,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,(R Z6472 u92 92),Z1412,Z1412⟩,(R u113 Z2575 113),Z3761⟩,⟨⟨(R u79 Z647 79),Z5187,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,(R (R Z6934 u70 70) u92 92),Z1712,Z1712⟩,(R u49 Z2920 49),Z4116⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5505,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2140,(R Z7266 u82 82),Z2140,Z2140⟩,(R u127 Z3165 127),Z4544⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4835,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1188 24),(R Z5851 u106 106),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7814,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3498⟩,⟨⟨(R Z484 u26 26),(R (R Z5015 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1494,Z6628,Z1494,Z1494⟩,Z2678,Z3858⟩,⟨⟨Z716,Z5266,Z716,Z716⟩,⟨(R u102 Z1906 102),(R (R Z7051 u82 82) u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u90 Z2995 90),Z4204⟩,⟨⟨Z969,(R Z5632 u106 106),Z969,Z969⟩,⟨Z2162,Z7383,Z2162,Z2162⟩,(R u63 Z3247 63),Z4640⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4864 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1260 u26 26),(R (R Z6056 u70 70) u92 92),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2511 49),Z3586⟩,⟨⟨(R u79 Z545 79),Z5068,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1527 90),(R Z6704 u118 118),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u113 Z2744 113),Z3885⟩,⟨⟨(R u79 Z748 79),Z5308,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,Z7133,Z2015,Z2015⟩,Z3085,Z4352⟩,⟨⟨Z985,(R (R Z5711 u36 36) u100 100),Z985,Z985⟩,⟨Z2248,(R Z7488 u118 118),Z2248,Z2248⟩,(R u63 Z3266 63),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4753,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1075,Z5750,Z1075,Z1075⟩,⟨Z2342,(R Z7681 u92 92),Z2342,Z2342⟩,Z3320⟩,⟨⟨(R u24 Z372 24),Z4919,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1388 u92 92),(R Z6212 u82 82),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2542 49),Z3710⟩,⟨⟨Z609,(R (R Z5149 u36 36) u100 100),Z609,Z609⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z6902 u70 70) u82 82),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u24 Z2872 24),Z4064⟩,⟨⟨(R u79 Z786 79),(R (R Z5469 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,(R (R Z7235 u82 82) u92 92),Z2083,Z2083⟩,(R Z3122 u92 92),Z4500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4801,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,(R (R Z5785 u36 36) u100 100),Z1155,Z1155⟩,⟨(R u102 Z2376 102),(R Z7766 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3451⟩,⟨⟨(R u65 Z441 65),Z4980,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1416 u26 26),(R Z6492 u92 92),(R Z1416 u26 26),(R Z1416 u26 26)⟩,(R u49 Z2610 49),Z3765⟩,⟨⟨(R u79 Z658 79),(R (R Z5212 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z6980 u70 70) u92 92) u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u113 Z2943 113),Z4146⟩,⟨⟨(R Z888 u26 26),Z5587,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2145,(R Z7280 u82 82),Z2145,Z2145⟩,Z3198,(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨Z173,Z4845,Z173,Z173⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5865,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2454,(R Z7832 u118 118),Z2454,Z2454⟩,Z3536⟩,⟨⟨Z496,(R (R Z5020 u36 36) u100 100),Z496,Z496⟩,⟨Z1499,Z6652,Z1499,Z1499⟩,Z2686,Z3864⟩,⟨⟨(R Z723 u70 70),(R (R Z5274 u36 36) u100 100),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u102 Z1961 102),Z7097,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u90 Z3006 90),Z4240⟩,⟨⟨Z973,(R (R Z5653 u36 36) u100 100),Z973,Z973⟩,⟨Z2214,(R Z7429 u92 92),Z2214,Z2214⟩,(R u127 Z3251 127),(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4884 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1268 90),(R Z6084 u70 70),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2526 113),Z3596⟩,⟨⟨(R u79 Z556 79),(R (R Z5092 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1539 90),(R Z6726 u70 70),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u63 Z2814 63),Z3990⟩,⟨⟨(R u79 Z753 79),Z5432,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2029,Z7157,Z2029,Z2029⟩,Z3092,Z4368⟩,⟨⟨(R u24 Z989 24),(R (R Z5715 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2255,Z7591,Z2255,Z2255⟩,(R u63 Z3270 63),Z4720⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4736,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5733 u106 106),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2287,(R (R Z7641 u92 92) u118 118),Z2287,Z2287⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z320 15),Z4898,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1324 90),(R Z6124 u92 92),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2531 113),Z3618⟩,⟨⟨Z580,Z5101,Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6759 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2840 127),Z4008⟩,⟨⟨(R u15 Z759 15),Z5451,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2050,Z7169,Z2050,Z2050⟩,Z3099,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1082 22),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2348,Z7696,Z2348,Z2348⟩,Z3351⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4931,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1399,(R Z6232 u82 82),Z1399,Z1399⟩,(R u49 Z2547 49),Z3735⟩,⟨⟨(R Z617 u92 92),(R Z5173 u106 106),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6909 u70 70) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2902,Z4092⟩,⟨⟨(R u79 Z791 79),(R Z5489 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2131 u106 106),(R Z7252 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3151 127),(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4811,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1179 u88 88),(R Z5839 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2389 102),Z7786,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3465⟩,⟨⟨(R u65 Z452 65),Z5000,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,Z6552,Z1470,Z1470⟩,(R u113 Z2633 113),Z3823⟩,⟨⟨Z688,Z5236,Z688,Z688⟩,⟨(R Z1813 u100 100),(R (R Z7020 u70 70) u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2961,Z4168⟩,⟨⟨Z941,Z5604,Z941,Z941⟩,⟨Z2151,(R (R Z7290 u82 82) u118 118),Z2151,Z2151⟩,Z3213,(R (R Z4580 u36 36) u100 100)⟩⟩,⟨⟨⟨Z184,Z4854,Z184,Z184⟩,⟨(R u24 (R u22 Z1198 22) 24),(R Z5984 u92 92),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2479,(R Z7851 u118 118),Z2479,Z2479⟩,Z3561⟩,⟨⟨Z512,Z5044,Z512,Z512⟩,⟨(R u22 Z1508 22),Z6676,(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R Z2697 u100 100),Z3875⟩,⟨⟨(R u15 Z741 15),(R Z5293 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R Z7117 u92 92),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,(R u127 Z3045 127),Z4324⟩,⟨⟨Z978,(R (R Z5669 u36 36) u100 100),Z978,Z978⟩,⟨Z2238,Z7463,Z2238,Z2238⟩,(R u127 Z3257 127),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4741 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,Z5739,Z1063,Z1063⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z7668 u92 92),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z335 79),Z4902,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6148,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,(R u113 Z2535 113),Z3633⟩,⟨⟨Z588,Z5127,Z588,Z588⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6776,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2849 127),Z4028⟩,⟨⟨(R u15 Z763 15),(R Z5457 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2065,(R Z7185 u82 82),Z2065,Z2065⟩,Z3109,Z4464⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u22 Z1090 22) 24),(R (R Z5776 u36 36) u100 100),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2354,Z7754,Z2354,Z2354⟩,Z3359⟩,⟨⟨Z406,Z4954,Z406,Z406⟩,⟨Z1403,(R Z6452 u92 92),Z1403,Z1403⟩,(R u49 Z2551 49),Z3758⟩,⟨⟨(R u15 Z634 15),(R Z5177 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2910 u88 88),Z4104⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5502,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2137,(R Z7260 u82 82),Z2137,Z2137⟩,(R u127 Z3162 127),Z4536⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4828 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u22 Z1185 22) 24),(R Z5847 u106 106),(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7802,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3493⟩,⟨⟨Z472,Z5009,Z472,Z472⟩,⟨Z1482,(R Z6596 u118 118),Z1482,Z1482⟩,Z2647,Z3847⟩,⟨⟨Z696,Z5262,Z696,Z696⟩,⟨(R Z1892 u38 38),(R Z7045 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z2989 u26 26),Z4184⟩,⟨⟨Z951,(R (R Z5614 u36 36) u100 100),Z951,Z951⟩,⟨Z2155,(R Z7340 u92 92),Z2155,Z2155⟩,(R Z3227 u118 118),Z4628⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4858,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 Z1202 24),(R Z6032 u70 70),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2504,Z3581⟩,⟨⟨(R u79 Z539 79),Z5052,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1515 22),(R Z6696 u118 118),(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u49 Z2706 49),Z3880⟩,⟨⟨(R u79 Z745 79),Z5300,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1989,Z7130,Z1989,Z1989⟩,(R u127 Z3057 127),Z4340⟩,⟨⟨(R u24 Z982 24),Z5703,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2243,Z7480,Z2243,Z2243⟩,(R u127 Z3263 127),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4749,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),Z5747,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2318,(R Z7673 u92 92),Z2318,Z2318⟩,(R u127 Z3300 127)⟩,⟨⟨Z353,(R (R Z4911 u36 36) u100 100),Z353,Z353⟩,⟨Z1366,(R Z6192 u82 82),Z1366,Z1366⟩,(R u113 Z2539 113),Z3649⟩,⟨⟨Z600,Z5143,Z600,Z600⟩,⟨(R u24 Z1623 24),(R (R Z6884 u70 70) u82 82),(R u24 Z1623 24),(R u24 Z1623 24)⟩,Z2859,Z4040⟩,⟨⟨(R u15 Z767 15),Z5462,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z2072 102),(R Z7197 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R Z3119 u92 92),Z4484⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4781,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1094 22),(R (R Z5781 u36 36) u100 100),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2361,(R Z7761 u118 118),Z2361,Z2361⟩,Z3432⟩,⟨⟨(R u65 Z434 65),Z4962,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z6474 u92 92),Z1413,Z1413⟩,(R (R Z2593 u82 82) u118 118),Z3762⟩,⟨⟨(R u79 Z648 79),Z5188,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z6941 u70 70),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u49 Z2921 49),Z4120⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5506,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2141,(R Z7275 u82 82),Z2141,Z2141⟩,(R u127 Z3166 127),Z4548⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4836,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1190 24),Z5857,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7817 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3500⟩,⟨⟨(R Z485 u26 26),(R (R Z5017 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1495,Z6632,Z1495,Z1495⟩,Z2680,Z3860⟩,⟨⟨(R Z719 u70 70),(R (R Z5269 u36 36) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1923,(R Z7052 u82 82),Z1923,Z1923⟩,(R u90 Z2998 90),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨Z970,Z5647,Z970,Z970⟩,⟨Z2189,Z7389,Z2189,Z2189⟩,(R u127 Z3248 127),Z4644⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4865 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1262 90),(R Z6064 u70 70),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2515 49),Z3589⟩,⟨⟨(R u79 Z550 79),Z5070,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1532 90),(R Z6712 u118 118),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u113 Z2745 113),Z3886⟩,⟨⟨(R u79 Z750 79),Z5309,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2024,Z7134,Z2024,Z2024⟩,Z3086,Z4356⟩,⟨⟨Z986,(R (R Z5712 u36 36) u100 100),Z986,Z986⟩,⟨Z2249,(R Z7573 u92 92),Z2249,Z2249⟩,(R u63 Z3267 63),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4755,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u22 Z1077 22) 24),(R (R Z5764 u36 36) u100 100),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2343,(R Z7684 u92 92),Z2343,Z2343⟩,Z3323⟩,⟨⟨Z386,Z4924,Z386,Z386⟩,⟨(R Z1389 u92 92),(R Z6216 u82 82),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u49 Z2543 49),Z3718⟩,⟨⟨(R Z612 u92 92),(R (R Z5151 u36 36) u100 100),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1655 u92 92),(R (R (R Z6905 u70 70) u82 82) u92 92),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u24 Z2875 24),Z4072⟩,⟨⟨(R u79 Z787 79),(R (R Z5470 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2084,(R (R (R Z7236 u82 82) u92 92) u118 118),Z2084,Z2084⟩,(R Z3123 u92 92),Z4504⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4802,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R (R Z5786 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2378,Z7767,Z2378,Z2378⟩,Z3452⟩,⟨⟨(R u65 Z446 65),Z4988,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1418 u26 26),Z6496,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u113 Z2621 113),Z3774⟩,⟨⟨(R u79 Z659 79),(R Z5215 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z6990 u70 70) u118 118),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u113 Z2946 113),Z4148⟩,⟨⟨Z917,(R (R Z5588 u36 36) u100 100),Z917,Z917⟩,⟨Z2146,(R (R Z7281 u82 82) u118 118),Z2146,Z2146⟩,Z3199,(R (R (R Z4564 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨Z175,Z4846,Z175,Z175⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5869,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2475,Z7834,Z2475,Z2475⟩,Z3553⟩,⟨⟨(R u90 Z497 90),(R Z5036 u106 106),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1500,Z6656,Z1500,Z1500⟩,Z2688,Z3866⟩,⟨⟨(R u15 Z726 15),(R (R Z5275 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u102 Z1971 102) u118 118),Z7101,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,(R Z3012 u106 106),Z4244⟩,⟨⟨Z974,(R Z5656 u106 106),Z974,Z974⟩,⟨Z2217,(R (R Z7432 u92 92) u118 118),Z2217,Z2217⟩,(R u127 Z3252 127),(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z4888 u106 106),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1280,(R Z6092 u70 70),Z1280,Z1280⟩,(R u113 Z2527 113),Z3613⟩,⟨⟨(R u79 Z557 79),(R Z5095 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),(R (R Z6729 u70 70) u118 118),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u63 Z2815 63),Z3992⟩,⟨⟨(R u79 Z754 79),Z5439,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2030,Z7158,Z2030,Z2030⟩,Z3094,Z4424⟩,⟨⟨Z990,(R (R Z5716 u36 36) u100 100),Z990,Z990⟩,⟨Z2258,Z7596,Z2258,Z2258⟩,(R u63 Z3271 63),Z4724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18297 ok18297)
