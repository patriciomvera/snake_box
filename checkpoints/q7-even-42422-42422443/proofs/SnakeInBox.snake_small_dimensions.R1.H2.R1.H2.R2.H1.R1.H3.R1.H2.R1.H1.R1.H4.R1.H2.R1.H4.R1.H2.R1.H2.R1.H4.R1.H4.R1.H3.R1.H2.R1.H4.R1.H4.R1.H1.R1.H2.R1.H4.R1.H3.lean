import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s20325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860480) (lf 57349) (lf 57349)) (node (lf 1400973) (lf 119854821408858) (lf 1400973) (lf 1400973)) (node (lf 1126021967331868874) (lf 6936741458422261956616) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3285391)) (node (node (lf 5033271307) (lf 8053587984) (lf 5033271307) (lf 5033271307)) (node (lf 66524279136281) (lf 1004403881905946644) (lf 66524279136281) (lf 66524279136281)) (node (lf 7986815079) (lf 7305739396888977145876) (lf 7986815079) (lf 7986815079)) (lf 3178821)) (node (node (lf 1946329107) (lf 85766202310684) (lf 1946329107) (lf 1946329107)) (node (lf 1679557) (lf 1004417078058942514) (lf 1679557) (lf 1679557)) (node (lf 62129722695761) (lf 7674728338052042227762) (lf 62129722695761) (lf 62129722695761)) (lf 3260781)) (node (node (lf 270351) (lf 102262098100282) (lf 270351) (lf 270351)) (node (lf 1062963875027648652) (lf 108858027245638) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16846315707) (lf 119859854393368))) (node (node (node (lf 1204363) (lf 138551552344150) (lf 1204363) (lf 1204363)) (node (lf 32439284424723) (lf 1004393985495842824) (lf 32439284424723) (lf 32439284424723)) (node (lf 778331) (lf 7674728314962298044424) (lf 778331) (lf 778331)) (lf 3522833)) (node (node (lf 15944059559941) (lf 138546787385360) (lf 15944059559941) (lf 15944059559941)) (node (lf 9224227824150620029098) (lf 1062930883168428052) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1621357445551800420) (lf 8707745989688981749780) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293515)) (node (node (lf 12282159239) (lf 981896879422521372) (lf 12282159239) (lf 12282159239)) (node (lf 1630405) (lf 909832140437930040) (lf 1630405) (lf 1630405)) (node (lf 16577880275) (lf 8707709980683172020280) (lf 16577880275) (lf 16577880275)) (lf 3539321)) (node (node (lf 1826967) (lf 113257751363648) (lf 1826967) (lf 1826967)) (node (lf 8781650092566125297862) (lf 1044957722653294666) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139105067245805) (lf 107212853395484))) (node (node (node (lf 10000343173) (lf 13690404880) (lf 10000343173) (lf 10000343173)) (node (lf 499769) (lf 122604674056200) (lf 499769) (lf 499769)) (node (lf 942187) (lf 6936777489418304241676) (lf 942187) (lf 942187)) (lf 3178789)) (node (node (lf 5301723147) (lf 112162668757016) (lf 5301723147) (lf 5301723147)) (node (lf 12685107357) (lf 1062972118746890278) (lf 12685107357) (lf 12685107357)) (node (lf 16846250187) (lf 7231970444888118886438) (lf 16846250187) (lf 16846250187)) (lf 3359063)) (node (node (lf 6107389979) (lf 102258876825646) (lf 6107389979) (lf 6107389979)) (node (lf 15638077577) (lf 1044957721713770556) (lf 15638077577) (lf 15638077577)) (node (lf 8121147507) (lf 9003056044246666379320) (lf 8121147507) (lf 8121147507)) (lf 13691543619)) (node (node (lf 1400995) (lf 119860458373206) (lf 1400995) (lf 1400995)) (node (lf 63228026216531) (lf 122609640112210) (lf 63228026216531) (lf 63228026216531)) (lf 909407) (lf 10939727918))) (node (node (node (lf 11208351879) (lf 1134992876326060048) (lf 11208351879) (lf 11208351879)) (node (lf 93696104730989123407757334) (lf 891789698409218060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852597349) (lf 8707908114877520871436) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 3422724115) (lf 981897974504865816) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705568800) (lf 1044940128319766570) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16980484325) (lf 7674692304856976687146) (lf 16980484325) (lf 16980484325)) (lf 3514795)) (node (node (lf 51131384569877) (lf 119853210615854) (lf 51131384569877) (lf 51131384569877)) (node (lf 8634004080183119200394) (lf 107758515617860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13872528070710259417144) (lf 7674755369545411149892) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 119857706909712)) (node (node (lf 15637880999) (lf 1135020364117229646) (lf 15637880999) (lf 15637880999)) (node (lf 1613973) (lf 1099008059235991647) (lf 1613973) (lf 1613973)) (lf 8658067577) (lf 102265521111098)))) (node (node (node (node (lf 155655) (lf 13691543648) (lf 155655) (lf 155655)) (node (lf 15906201741) (lf 138546787516512) (lf 15906201741) (lf 15906201741)) (node (lf 9224371956382669815962) (lf 9002812823478508863496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3350935)) (node (node (lf 5033517067) (lf 119860458373136) (lf 5033517067) (lf 5033517067)) (node (lf 66524816023577) (lf 1004410478975811604) (lf 66524816023577) (lf 66524816023577)) (node (lf 7986798663) (lf 8707691946493453205524) (lf 7986798663) (lf 7986798663)) (lf 3293509)) (node (node (lf 10537312389) (lf 85769960407068) (lf 10537312389) (lf 10537312389)) (node (lf 56630687948871) (lf 1062954527366152242) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990771) (lf 9002893911361545863218) (lf 1990771) (lf 1990771)) (lf 3457393)) (node (node (lf 778267) (lf 112162669199418) (lf 778267) (lf 778267)) (node (lf 61028331806791) (lf 1044957722384859206) (lf 61028331806791) (lf 61028331806791)) (lf 68727732084829) (lf 13087146008))) (node (node (node (lf 7158066364012550996100) (lf 119859854639194) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837769598262853778) (lf 846751503112175624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827023) (lf 9003074032256896827400) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 1206980094170578948) (lf 112160655245336) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1548349) (lf 1004396186532397094) (lf 1548349) (lf 1548349)) (node (lf 1925227) (lf 8707800032884510294036) (lf 1925227) (lf 1925227)) (lf 3440975)) (node (node (lf 31337759285257) (lf 1135019266753396764) (lf 31337759285257) (lf 31337759285257)) (node (lf 15638077639) (lf 1044957721445335096) (lf 15638077639) (lf 15638077639)) (node (lf 16309182643) (lf 882806688208945208) (lf 16309182643) (lf 16309182643)) (lf 3416479)) (node (node (lf 2214830105) (lf 1135026961187029056) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 945870277333106768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139104664527037) (lf 89620667629596))) (node (node (node (lf 882786900221427845) (lf 6442647568) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 499733) (lf 1062924286098661384) (lf 499733) (lf 499733)) (node (lf 1990885) (lf 9002839847275296391180) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 13892706443) (lf 119852807749656) (lf 13892706443) (lf 13892706443)) (node (lf 138551150198940) (lf 860285396771553322) (lf 138551150198940) (lf 138551150198940)) (node (lf 68727060930667) (lf 7674728331454972461094) (lf 68727060930667) (lf 68727060930667)) (lf 3359067)) (node (node (lf 14698127515) (lf 6442975278) (lf 14698127515) (lf 14698127515)) (node (lf 58829979639883) (lf 891820484734795844) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896983) (lf 8560172059089269456956) (lf 7986896983) (lf 7986896983)) (lf 10938941456)) (node (node (lf 30239724199943) (lf 119860458422362) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470404365078690807826) (lf 1099000918718709842) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2105583) (lf 112162401181750))) (node (node (node (lf 13356032135) (lf 5771739152) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 76972190040076) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693637) (lf 7231871355800711905300) (lf 7315693637) (lf 7315693637)) (lf 3506487)) (node (node (lf 5570256915) (lf 1135020364117164056) (lf 5570256915) (lf 5570256915)) (node (lf 614467) (lf 1062972119015325738) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 6936804531906789441586) (lf 1957999) (lf 1957999)) (lf 3228003)) (node (node (lf 85837127663781805736280076) (lf 8053850158) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 130306155323595) (lf 1044957722250641476) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389615707) (lf 9002947964452679057476) (lf 8389615707) (lf 8389615707)) (lf 13087211536)) (node (node (lf 1908873) (lf 113257751511118) (lf 1908873) (lf 1908873)) (node (lf 65426781003847) (lf 7231754255613330292744) (lf 65426781003847) (lf 65426781003847)) (lf 8658034801) (lf 13691805760)))) (node (node (node (node (lf 1138821) (lf 113260637192270) (lf 1138821) (lf 1138821)) (node (lf 129754989936780) (lf 122608700391487) (lf 129754989936780) (lf 129754989936780)) (node (lf 68725987057693) (lf 7231970428395444469768) (lf 68725987057693) (lf 68725987057693)) (lf 3326217)) (node (node (lf 11476787339) (lf 138552156323856) (lf 11476787339) (lf 11476787339)) (node (lf 32439015923739) (lf 1004413777510744084) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911015) (lf 7453331363877431509012) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 1677910023) (lf 9297996768450533867548) (lf 1677910023) (lf 1677910023)) (node (lf 12027664488512300269574) (lf 1098976173398679602) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986896947) (lf 1044932977064902706) (lf 7986896947) (lf 7986896947)) (lf 3506547)) (node (node (lf 1319063) (lf 13690912832) (lf 1319063) (lf 1319063)) (node (lf 100949364644900102929432590) (lf 1098987168514957382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 68727329366109) (lf 138546787147800))) (node (node (node (lf 4630585349) (lf 138549404860512) (lf 4630585349) (lf 4630585349)) (node (lf 8929061901273685835922) (lf 891817738707189768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450695200) (lf 8707529812508821061644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391773)) (node (node (lf 13758472331) (lf 1134992876326060056) (lf 13758472331) (lf 13758472331)) (node (lf 4094124061) (lf 1004403883113906214) (lf 4094124061) (lf 4094124061)) (node (lf 7449960523) (lf 6936741474914936373286) (lf 7449960523) (lf 7449960523)) (lf 3178833)) (node (node (lf 10330428896601853558792) (lf 981870488190664732) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1712325) (lf 1099000916973879352) (lf 1712325) (lf 1712325)) (node (lf 8389599349) (lf 7674737348549831868472) (lf 8389599349) (lf 8389599349)) (lf 3408255)) (node (node (lf 2214797329) (lf 8053981248) (lf 2214797329) (lf 2214797329)) (node (lf 62127843434513) (lf 122609505894480) (lf 62127843434513) (lf 62127843434513)) (lf 1139548161054703804) (lf 13086752814))) (node (node (node (lf 2617368583) (lf 85764994203664) (lf 2617368583) (lf 2617368583)) (node (lf 11363716799950966112276) (lf 1004384090159480844) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1990887) (lf 7674728317161321299980) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 44531361898509) (lf 113263388508184) (lf 44531361898509) (lf 44531361898509)) (node (lf 516151) (lf 1004410480452206634) (lf 516151) (lf 516151)) (node (lf 1639371844329750628) (lf 9002947947960004640806) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244381)) (node (node (lf 14698111115) (lf 13690994734) (lf 14698111115) (lf 14698111115)) (node (lf 12175328513094792527882) (lf 1004413780731969604) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880247) (lf 936852082760745020) (lf 16577880247) (lf 16577880247)) (lf 100066497314832)) (node (node (lf 10847144912193109417990) (lf 13691125856) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1089990970752647314) (lf 129749620613212) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056415) (lf 102265520652346))) (node (node (node (lf 13745036271621) (lf 8053440528) (lf 13745036271621) (lf 13745036271621)) (node (lf 9076653869361651826838) (lf 1062926485121916940) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 827461) (lf 9002776801278559600660) (lf 827461) (lf 827461)) (lf 3350935)) (node (node (lf 12013707411) (lf 119853210615832) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 1004403883919212594) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 9002839868166017318962) (lf 7449731119) (lf 7449731119)) (lf 3211625)) (node (node (lf 103914654638229) (lf 138546787581998) (lf 103914654638229) (lf 103914654638229)) (node (lf 130305886871693) (lf 1098986074036666436) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255266907) (lf 9003074065242245660740) (lf 8255266907) (lf 8255266907)) (lf 13086605336)) (node (node (lf 32438747488267) (lf 119853210615894) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133398278219) (lf 6789068426640514777096) (lf 51133398278219) (lf 51133398278219)) (lf 8657969217) (lf 119857706909760)))) (node (node (node (node (lf 1138823) (lf 10939662422) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594819598) (lf 14966030399) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1567320846287716380) (lf 846751502910849032) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3326221)) (node (node (lf 13624500363) (lf 138546787303440) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 81370236551188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870068535266164902) (lf 8707709960891962720276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162443)) (node (node (lf 5838659603) (lf 85769423683612) (lf 5838659603) (lf 5838659603)) (node (lf 15503843527) (lf 882806688410271800) (lf 15503843527) (lf 15503843527)) (node (lf 111830139851395719213236274) (lf 7231970454783723536440) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3375481)) (node (node (lf 1269903) (lf 13691191360) (lf 1269903) (lf 1269903)) (node (lf 131405666967695) (lf 1004418179181199434) (lf 131405666967695) (lf 131405666967695)) (lf 114852675792889672658419804) (lf 89620667170844))) (node (node (node (lf 172037) (lf 138549404860536) (lf 172037) (lf 172037)) (node (lf 499763) (lf 936853734980976648) (lf 499763) (lf 499763)) (node (lf 876645) (lf 765688908641288204) (lf 876645) (lf 876645)) (lf 3440927)) (node (node (lf 918820095354028164) (lf 7516569624) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8389140541) (lf 1004417077253636134) (lf 8389140541) (lf 8389140541)) (node (lf 16040960235) (lf 9002812839971183280166) (lf 16040960235) (lf 16040960235)) (lf 3162451)) (node (node (lf 1946378259) (lf 1134992876326617116) (lf 1946378259) (lf 1946378259)) (node (lf 1613961) (lf 891816086688284732) (lf 1613961) (lf 1613961)) (node (lf 16980549875) (lf 9002947957855609290808) (lf 16980549875) (lf 16980549875)) (lf 3539327)) (node (node (lf 6509830161) (lf 113263388655694) (lf 6509830161) (lf 6509830161)) (node (lf 1513271053890756624) (lf 1062963868517261392) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 1007735) (lf 119857706909742))) (node (node (node (lf 9597689991) (lf 927827290380009488) (lf 9597689991) (lf 9597689991)) (node (lf 30239992635415) (lf 846753702135431180) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990851) (lf 9002902897670079692812) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 10035172900632860393480) (lf 13691125784) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11806208975238779568160) (lf 936842187357421610) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139104127639757) (lf 9002812842170206535722) (lf 139104127639757) (lf 139104127639757)) (lf 3408225)) (node (node (lf 51129505521685) (lf 113257214492718) (lf 51129505521685) (lf 51129505521685)) (node (lf 129206509478091) (lf 945863686705791044) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528306077753) (lf 1098981670956793916) (lf 66528306077753) (lf 66528306077753)) (lf 13691543568)) (node (node (lf 1515687) (lf 138552156323952) (lf 1515687) (lf 1515687)) (node (lf 16443400389) (lf 1062977062656868447) (lf 16443400389) (lf 16443400389)) (lf 1958111) (lf 102265520832570))) (node (node (node (lf 1122437) (lf 13690732560) (lf 1122437) (lf 1122437)) (node (lf 3825655833) (lf 1004396185324437524) (lf 3825655833) (lf 3825655833)) (node (lf 15906676933) (lf 8560090972305744085012) (lf 15906676933) (lf 15906676933)) (lf 3473729)) (node (node (lf 14161436819) (lf 8053850136) (lf 14161436819) (lf 14161436819)) (node (lf 178125514752004) (lf 1004411580500721714) (lf 178125514752004) (lf 178125514752004)) (node (lf 62129856946281) (lf 846774592655032370) (lf 62129856946281) (lf 62129856946281)) (lf 3506539)) (node (node (lf 846764701413228684) (lf 981896881167351862) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 130305886822541) (lf 945864786217418822) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980599019) (lf 1099005860212703324) (lf 16980599019) (lf 16980599019)) (lf 13691805720)) (node (node (lf 12550758539) (lf 138546787385430) (lf 12550758539) (lf 12550758539)) (node (lf 51133398212635) (lf 666607517815701512) (lf 51133398212635) (lf 51133398212635)) (lf 3187075) (lf 10939662400))))) (node (node (node (node (node (lf 90117) (lf 138551552344128) (lf 90117) (lf 90117)) (node (lf 1941675) (lf 1135026961187209306) (lf 1941675) (lf 1941675)) (node (lf 999919527894007962) (lf 7231889363602151653384) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293443)) (node (node (lf 2885804043) (lf 138546787123216) (lf 2885804043) (lf 2885804043)) (node (lf 4362543129) (lf 1004406080929234964) (lf 4362543129) (lf 4362543129)) (node (lf 7047274567) (lf 7674674278363839266836) (lf 7047274567) (lf 7047274567)) (lf 3195205)) (node (node (lf 1946361877) (lf 927827290380156956) (lf 1946361877) (lf 1946361877)) (node (lf 1876165) (lf 105015306584114) (lf 1876165) (lf 1876165)) (node (lf 70926084186193) (lf 882803389674061874) (lf 70926084186193) (lf 70926084186193)) (lf 3342701)) (node (node (lf 778273) (lf 1135009369000771642) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 122608834805830) (lf 1695823) (lf 1695823)) (lf 16846250171) (lf 10939531288))) (node (node (node (lf 1597579) (lf 119857706958938) (lf 1597579) (lf 1597579)) (node (lf 133603213631667) (lf 860280996443275272) (lf 133603213631667) (lf 133603213631667)) (node (lf 778327) (lf 8707745983091911983112) (lf 778327) (lf 778327)) (lf 3277077)) (node (node (lf 9887580933094851559428) (lf 8053981200) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9224227824150620029082) (lf 1062972117538930708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1621361843598311524) (lf 9002893894868871446548) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3342667)) (node (node (lf 13745439023113) (lf 112160655802396) (lf 13745439023113) (lf 13745439023113)) (node (lf 15637995717) (lf 936853738202202168) (lf 15637995717) (lf 15637995717)) (node (lf 16577880243) (lf 9002857885863061717048) (lf 16577880243) (lf 16577880243)) (lf 3187075)) (node (node (lf 1564815) (lf 119852807929920) (lf 1564815) (lf 1564815)) (node (lf 8191291231262545068174) (lf 1062960569982378058) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139105067245757) (lf 981874339434151964))) (node (node (node (lf 10000375941) (lf 113254932348944) (lf 10000375941) (lf 10000375941)) (node (lf 466965) (lf 1044940126038065160) (lf 466965) (lf 466965)) (node (lf 13060808272824844976194) (lf 7231925394598193938444) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3195173)) (node (node (lf 3154239495) (lf 13690732568) (lf 3154239495) (lf 3154239495)) (node (lf 16980091067) (lf 1098983323579875366) (lf 16980091067) (lf 16980091067)) (node (lf 15772246187) (lf 7674692302657953431590) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 10537361555) (lf 102261024309294) (lf 10537361555) (lf 10537361555)) (node (lf 1908873) (lf 1062952873400983612) (lf 1908873) (lf 1908873)) (node (lf 8121147495) (lf 9003074058645175894072) (lf 8121147495) (lf 8121147495)) (lf 113260637044803)) (node (node (lf 1466531) (lf 13690994774) (lf 1466531) (lf 1466531)) (node (lf 50033618214931) (lf 1044957723190165586) (lf 50033618214931) (lf 50033618214931)) (lf 115457138689183988937637950) (lf 13087211566))) (node (node (node (lf 13355835527) (lf 4295344144) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957927) (lf 1004411577950584844) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047258181) (lf 9003074034455920082956) (lf 7047258181) (lf 7047258181)) (lf 3424565)) (node (node (lf 5570207763) (lf 113256140750872) (lf 5570207763) (lf 5570207763)) (node (lf 1597507) (lf 1044957720505810986) (lf 1597507) (lf 1597507)) (node (lf 15906676941) (lf 8560136020396645777450) (lf 15906676941) (lf 15906676941)) (lf 3539297)) (node (node (lf 51131384569869) (lf 119854284357678) (lf 51131384569869) (lf 51131384569869)) (node (lf 8634058123378647646346) (lf 122608700588100) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13872528070710125199416) (lf 936856480807256132) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 10939531280)) (node (node (lf 15637733513) (lf 981897974907617358) (lf 15637733513) (lf 15637733513)) (node (lf 2007189) (lf 1099008066416705644) (lf 2007189) (lf 2007189)) (lf 8658067569) (lf 107214866939962)))) (node (node (node (node (lf 155659) (lf 13691543664) (lf 155659) (lf 155659)) (node (lf 1548429) (lf 138546787582048) (lf 1548429) (lf 1548429)) (node (lf 68725987057755) (lf 6936804508817045258248) (lf 68725987057755) (lf 68725987057755)) (lf 3211529)) (node (node (lf 9597722763) (lf 13690994704) (lf 9597722763) (lf 9597722763)) (node (lf 1515702) (lf 1004411578487455764) (lf 1515702) (lf 1515702)) (node (lf 7986798631) (lf 9002839851673342902292) (lf 7986798631) (lf 7986798631)) (lf 3342661)) (node (node (lf 85771907383428) (lf 837755296893321244) (lf 85771907383428) (lf 85771907383428)) (node (lf 47834057990151) (lf 1062972119552196658) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679251) (lf 9002902918560800620594) (lf 7852679251) (lf 7852679251)) (lf 3482023)) (node (node (lf 188431) (lf 1135019268766662714) (lf 188431) (lf 188431)) (node (lf 61028197556295) (lf 1062958376529264710) (lf 61028197556295) (lf 61028197556295)) (lf 68727732019293) (lf 10939727896))) (node (node (node (lf 872488965) (lf 10939662432) (lf 872488965) (lf 872488965)) (node (lf 1089973376620322978) (lf 882810539452432392) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 70925010313297) (lf 6789068428839538032652) (lf 70925010313297) (lf 70925010313297)) (lf 3473689)) (node (node (lf 1206980094371930116) (lf 927827290380009496) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4362575931) (lf 860285396503117862) (lf 4362575931) (lf 4362575931)) (node (lf 8255283307) (lf 9002947938064399990804) (lf 8255283307) (lf 8255283307)) (lf 3457359)) (node (node (lf 84626873552489231146975240) (lf 927827291588378652) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 14027382921) (lf 1062972119954849848) (lf 14027382921) (lf 14027382921)) (node (lf 9224480056519836713138) (lf 8560172056890246201400) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539325)) (node (node (lf 2214830097) (lf 7516979264) (lf 2214830097) (lf 2214830097)) (node (lf 1712209) (lf 1004418179583852624) (lf 1712209) (lf 1712209)) (lf 1153060609606975724) (lf 107212853674012))) (node (node (node (lf 1543577607) (lf 7516389392) (lf 1543577607) (lf 1543577607)) (node (lf 958525) (lf 1098953083654496264) (lf 958525) (lf 958525)) (node (lf 1876163) (lf 7231970430594467725324) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 13892706439) (lf 6442975256) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 1004403883382341674) (lf 1564735) (lf 1564735)) (node (lf 68727060930661) (lf 8707745999584586399782) (lf 68727060930661) (lf 68727060930661)) (lf 3391835)) (node (node (lf 12550627475) (lf 7516717102) (lf 12550627475) (lf 12550627475)) (node (lf 50033081278475) (lf 1004411581708681284) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896951) (lf 8707746011679214305340) (lf 7986896951) (lf 7986896951)) (lf 13086425104)) (node (node (lf 56628540203047) (lf 119860458553434) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512451469747699730) (lf 127556167467100) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2105567) (lf 100066497658934))) (node (node (node (lf 7305658333200028598407) (lf 119852807602192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968418983) (lf 122604942491660) (lf 135801968418983) (lf 135801968418983)) (node (lf 893029) (lf 9002758786880050085908) (lf 893029) (lf 893029)) (lf 3359035)) (node (node (lf 5570453523) (lf 6443155480) (lf 5570453523) (lf 5570453523)) (node (lf 680003) (lf 1098971775352168490) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 7231952437086679138354) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 86322065875085) (lf 138546787385390) (lf 86322065875085) (lf 86322065875085)) (node (lf 114912724082829) (lf 1062957277017636932) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389615675) (lf 1098986069003305028) (lf 8389615675) (lf 8389615675)) (lf 138549404860432)) (node (node (lf 15637880969) (lf 1135020364117311566) (lf 15637880969) (lf 15637880969)) (node (lf 47834326425623) (lf 630578720796672008) (lf 47834326425623) (lf 47834326425623)) (lf 8658034785) (lf 113260637044800)))) (node (node (node (node (lf 1204357) (lf 113260637323342) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 107764958093380) (lf 25841409253391) (lf 25841409253391)) (node (lf 1567320846489067610) (lf 7453331357280361742344) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3178765)) (node (node (lf 13624270987) (lf 981897974504865808) (lf 13624270987) (lf 13624270987)) (node (lf 67623924949035) (lf 1004417076045676564) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577781959) (lf 7674692292762348781588) (lf 16577781959) (lf 16577781959)) (lf 3260743)) (node (node (lf 3691192343) (lf 112160655540252) (lf 3691192343) (lf 3691192343)) (node (lf 12027736546106338197510) (lf 1099000916571226162) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255332435) (lf 1098976173398655026) (lf 8255332435) (lf 8255332435)) (lf 3195253)) (node (node (lf 1319055) (lf 119860458373184) (lf 1319055) (lf 1319055)) (node (lf 100949364644899552838074382) (lf 1099000917913403462) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727329366077) (lf 138551552344088))) (node (node (node (lf 1409392645) (lf 10939727984) (lf 1409392645) (lf 1409392645)) (node (lf 466995) (lf 1004411577682149384) (lf 466995) (lf 466995)) (node (lf 106390194929471084095471648) (lf 9002677717688710758412) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3490077)) (node (node (lf 10537246853) (lf 4295344152) (lf 10537246853) (lf 10537246853)) (node (lf 8389107771) (lf 1004410480183771174) (lf 8389107771) (lf 8389107771)) (node (lf 8255266891) (lf 7231889380094826070054) (lf 8255266891) (lf 8255266891)) (lf 3211601)) (node (node (lf 10330428900450345598984) (lf 981870488727535644) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15638077637) (lf 882810542942093372) (lf 15638077637) (lf 15638077637)) (node (lf 8121131109) (lf 9002902921859335503928) (lf 8121131109) (lf 8121131109)) (lf 3441023)) (node (node (lf 4362346521) (lf 138546787516480) (lf 4362346521) (lf 4362346521)) (node (lf 62128917192721) (lf 1044949475577888848) (lf 62128917192721) (lf 62128917192721)) (lf 1153060609204256956) (lf 13691543598))) (node (node (node (lf 4764852231) (lf 837755296490422288) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 1004393985764278284) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 8560172032700990390284) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 18143082815497) (lf 13690912792) (lf 18143082815497) (lf 18143082815497)) (node (lf 516143) (lf 891817740988891178) (lf 516143) (lf 516143)) (node (lf 1639378441600868458) (lf 6789203553321033809962) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3277149)) (node (node (lf 14698373275) (lf 13691125806) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519691862294538) (lf 936856487451033668) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781943) (lf 8560226102284798001212) (lf 16577781943) (lf 16577781943)) (lf 102265520603152)) (node (node (lf 12282290311) (lf 13691191392) (lf 12282290311) (lf 12282290311)) (node (lf 1728709) (lf 129757338239068) (lf 1728709) (lf 1728709)) (lf 2056383) (lf 107214866481210))) (node (node (node (lf 9739988966106397196292) (lf 138546786975760) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9076653868811560468630) (lf 1098955282677751820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906709733) (lf 6789203541226405904404) (lf 15906709733) (lf 15906709733)) (lf 3375425)) (node (node (lf 14161191059) (lf 119854821228568) (lf 14161191059) (lf 14161191059)) (node (lf 1728707) (lf 882810542271004722) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 7231970451485188653106) (lf 16040943823) (lf 16040943823)) (lf 3228009)) (node (node (lf 103914386137229) (lf 100063611715638) (lf 103914386137229) (lf 103914386137229)) (node (lf 130306155323589) (lf 1098986069003329604) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255266875) (lf 9002947965552190685254) (lf 8255266875) (lf 8255266875)) (lf 10939269144)) (node (node (lf 58827831894059) (lf 119854284357718) (lf 58827831894059) (lf 58827831894059)) (node (lf 67626206978131) (lf 6936642379230459625480) (lf 67626206978131) (lf 67626206978131)) (lf 8657838145) (lf 119859854393408)))) (node (node (node (node (lf 1204359) (lf 13087146070) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 127558314950719) (lf 1466419) (lf 1466419)) (node (lf 1567320846489067548) (lf 8560136001704948105224) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3375377)) (node (node (lf 7453250302387237781643) (lf 119853210615824) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916399648939) (lf 122605479362580) (lf 103916399648939) (lf 103916399648939)) (node (lf 1908841) (lf 9002857866071852417044) (lf 1908841) (lf 1908841)) (lf 3195211)) (node (node (lf 3691175943) (lf 1134992876326354972) (lf 3691175943) (lf 3691175943)) (node (lf 13893165191) (lf 1004410481391730744) (lf 13893165191) (lf 13893165191)) (node (lf 16577896691) (lf 7674692312553558081592) (lf 16577896691) (lf 16577896691)) (lf 3424633)) (node (node (lf 1564827) (lf 138552156323904) (lf 1564827) (lf 1564827)) (node (lf 131405532717255) (lf 111057050501194) (lf 131405532717255) (lf 131405532717255)) (lf 114852675792889672658419772) (lf 107212853215260))) (node (node (node (lf 4630683653) (lf 138551552344184) (lf 4630683653) (lf 4630683653)) (node (lf 417813) (lf 1004418174752014344) (lf 417813) (lf 417813)) (node (lf 942181) (lf 8560054939110678544396) (lf 942181) (lf 942181)) (lf 3473695)) (node (node (lf 3154255887) (lf 8053440536) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311901) (lf 1004418176765280294) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846266603) (lf 7231952430489609371686) (lf 16846266603) (lf 16846266603)) (lf 3195219)) (node (node (lf 3959660571) (lf 1134992876326748188) (lf 3959660571) (lf 3959660571)) (node (lf 15637979273) (lf 936853738470637628) (lf 15637979273) (lf 15637979273)) (node (lf 16980549861) (lf 9002956965054864048184) (lf 16980549861) (lf 16980549861)) (lf 10939293712)) (node (node (lf 6510092321) (lf 113263388786766) (lf 6510092321) (lf 6510092321)) (node (lf 14027448525) (lf 1098992666073096272) (lf 14027448525) (lf 14027448525)) (lf 1007727) (lf 10939531310))) (node (node (node (lf 10134560903) (lf 981870486713761808) (lf 10134560903) (lf 10134560903)) (node (lf 65424633258023) (lf 882810539720867852) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990819) (lf 936825694481678348) (lf 1990819) (lf 1990819)) (lf 3309867)) (node (node (lf 10035389081661512728588) (lf 13691191320) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11806492703664705601592) (lf 1004417077522071594) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980484331) (lf 6936804527508742930474) (lf 16980484331) (lf 16980484331)) (lf 3440993)) (node (node (lf 51129505521677) (lf 113257751363630) (lf 51129505521677) (lf 51129505521677)) (node (lf 113813212455051) (lf 945863680263340100) (lf 113813212455051) (lf 113813212455051)) (node (lf 13872528070710259515496) (lf 8707908141265799938108) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 113260637044752)) (node (node (lf 1368201) (lf 138552156323960) (lf 1368201) (lf 1368201)) (node (lf 14161584277) (lf 1062977070374420584) (lf 14161584277) (lf 14161584277)) (lf 1958079) (lf 981886984287633466))) (node (node (node (lf 1138699) (lf 113254932676624) (lf 1138699) (lf 1138699)) (node (lf 8120639543) (lf 860285395295158292) (lf 8120639543) (lf 8120639543)) (node (lf 1099008067021611204) (lf 9002812830075578630164) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3506497)) (node (node (lf 7748434236364146507923) (lf 138546787385368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1459221259480481796) (lf 909832140035276850) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129856946257) (lf 8560136024794692288562) (lf 62129856946257) (lf 62129856946257)) (lf 3178861)) (node (node (lf 846763051944411276) (lf 112162400632886) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1062963875027697860) (lf 945864779774967878) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980599003) (lf 9003074085033454960744) (lf 16980599003) (lf 16980599003)) (lf 113262784528408)) (node (node (lf 15772115115) (lf 138546787516502) (lf 15772115115) (lf 15772115115)) (node (lf 50033349713947) (lf 8559955857719852957704) (lf 50033349713947) (lf 50033349713947)) (lf 3195139) (lf 13087146048))))) (node (node (node (node (node (lf 548869) (lf 13691543638) (lf 548869) (lf 548869)) (node (lf 12684976269) (lf 1135026961187274842) (lf 12684976269) (lf 12684976269)) (node (lf 1126021967331868826) (lf 6936777487219280986120) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3318163)) (node (node (lf 2885902347) (lf 113263388508176) (lf 2885902347) (lf 2885902347)) (node (lf 8120705081) (lf 882810540257738772) (lf 8120705081) (lf 8120705081)) (node (lf 7047274535) (lf 828743701471100948) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 10182728842672787832836) (lf 85768349794332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1613957) (lf 122607492628530) (lf 1613957) (lf 1613957)) (node (lf 13577380161132323242064) (lf 8560172053591711318066) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3285391)) (node (node (lf 221207) (lf 112162668986426) (lf 221207) (lf 221207)) (node (lf 44535523139655) (lf 1044943978019749958) (lf 44535523139655) (lf 44535523139655)) (lf 16846119099) (lf 13087014936))) (node (node (node (lf 1335443) (lf 119853210615875) (lf 1335443) (lf 1335443)) (node (lf 133602945163411) (lf 860285394489851912) (lf 133602945163411) (lf 133602945163411)) (node (lf 778319) (lf 9002893888271801679880) (lf 778319) (lf 778319)) (lf 3326229)) (node (node (lf 1206973497100812292) (lf 138546787516432) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9224227824150619963546) (lf 1098959680724262932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908967) (lf 9002902902068126203924) (lf 1908967) (lf 1908967)) (lf 3359055)) (node (node (lf 31337759301641) (lf 112160655933468) (lf 31337759301641) (lf 31337759301641)) (node (lf 13356277897) (lf 945860937456959544) (lf 13356277897) (lf 13356277897)) (node (lf 16846315731) (lf 7305793459875714990136) (lf 16846315731) (lf 16846315731)) (lf 3219847)) (node (node (lf 8191210140627507527822) (lf 6443155520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092566125297806) (lf 1099000918181838922) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141304224719085) (lf 89620667432988))) (node (node (node (lf 13221601413) (lf 5771558928) (lf 13221601413) (lf 13221601413)) (node (lf 958521) (lf 1044957718224109576) (lf 958521) (lf 958521)) (node (lf 1892581) (lf 9002812825677532119052) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 5301723143) (lf 113254932676632) (lf 5301723143) (lf 5301723143)) (node (lf 139100906021021) (lf 1098969576328912934) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224444023324234301610) (lf 8707709970787567370278) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490135)) (node (node (lf 10537361547) (lf 13690732590) (lf 10537361547) (lf 10537361547)) (node (lf 1044949476048404616) (lf 1098981670956818492) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8121147479) (lf 7674728343549600366652) (lf 8121147479) (lf 8121147479)) (lf 10939531331)) (node (node (lf 19596607492) (lf 13691125846) (lf 19596607492) (lf 19596607492)) (node (lf 63227757748243) (lf 1062964968028889170) (lf 63227757748243) (lf 63227757748243)) (lf 2105595) (lf 138549404860462))) (node (node (node (lf 11208417415) (lf 13690585104) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957911) (lf 909804096918732812) (lf 101717107957911) (lf 101717107957911)) (node (lf 860261) (lf 6567788569145960087572) (lf 860261) (lf 860261)) (lf 3359031)) (node (node (lf 5570224147) (lf 113257214492696) (lf 5570224147) (lf 5570224147)) (node (lf 565315) (lf 1062954526829281322) (lf 565315) (lf 565315)) (node (lf 16980484301) (lf 7674728333653995716650) (lf 16980484301) (lf 16980484301)) (lf 3162467)) (node (node (lf 85835946946058649289785356) (lf 119854821228590) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8634058124478159274122) (lf 1044942878508122180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056315) (lf 8560226106682844512324) (lf 2056315) (lf 2056315)) (lf 10939662352)) (node (node (lf 1515657) (lf 981897975981359182) (lf 1515657) (lf 1515657)) (node (lf 16443285653) (lf 5460866824533992112136) (lf 16443285653) (lf 16443285653)) (lf 8658067553) (lf 13691543616)))) (node (node (node (node (lf 9518817189505810874372) (lf 13691543672) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1941693) (lf 122604673818632) (lf 1941693) (lf 1941693)) (node (lf 53332555816989) (lf 7231952413996934955016) (lf 53332555816989) (lf 53332555816989)) (lf 3227913)) (node (node (lf 11476770955) (lf 13691125776) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 909832138022010900) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 7231970434992514236436) (lf 6912794663) (lf 6912794663)) (lf 3162439)) (node (node (lf 1237015) (lf 837755299040804892) (lf 1237015) (lf 1237015)) (node (lf 56630687883271) (lf 1098976173398417458) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852679219) (lf 9002920932959310135346) (lf 7852679219) (lf 7852679219)) (lf 3506545)) (node (node (lf 86441664369572614215221262) (lf 102262098362426) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 43435743043599) (lf 1062958370959122502) (lf 43435743043599) (lf 43435743043599)) (lf 70926889558109) (lf 13087211544))) (node (node (node (lf 1409359877) (lf 10939727968) (lf 1409359877) (lf 1409359877)) (node (lf 1089971177395601554) (lf 882780300131205128) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555735073) (lf 6936642381429482881036) (lf 53332555735073) (lf 53332555735073)) (lf 3490073)) (node (node (lf 10537246859) (lf 981870486713761816) (lf 10537246859) (lf 10537246859)) (node (lf 35738222026781) (lf 1004400584578973734) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 9003056024455457079316) (lf 7315742795) (lf 7315742795)) (lf 3490127)) (node (node (lf 10330320810210796666888) (lf 927827292662120476) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1908935) (lf 1098983324787834936) (lf 1908935) (lf 1908935)) (node (lf 2007157) (lf 8707746009480191049784) (lf 2007157) (lf 2007157)) (lf 3359103)) (node (node (lf 4362346525) (lf 8053850176) (lf 4362346525) (lf 4362346525)) (node (lf 62128917192783) (lf 114362027835472) (lf 62128917192783) (lf 62128917192783)) (lf 1153060609606975676) (lf 102265520603182))) (node (node (node (lf 2617319431) (lf 8053260304) (lf 2617319431) (lf 2617319431)) (node (lf 7852236821) (lf 1099000913752653832) (lf 7852236821) (lf 7852236821)) (node (lf 1876131) (lf 7674692288364302270476) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 113259295359110) (lf 7516717080) (lf 113259295359110) (lf 113259295359110)) (node (lf 532543) (lf 882810541734133802) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 9002893904764476096550) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490139)) (node (node (lf 14698111123) (lf 8053588014) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063694914) (lf 909834889686761540) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986798679) (lf 9002893916859104002108) (lf 7986798679) (lf 7986798679)) (lf 89620666875920)) (node (node (lf 1324114368627269638) (lf 119860458618970) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12470512453668770955282) (lf 127550328922204) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2056439) (lf 100066497790006))) (node (node (node (lf 1122313) (lf 6442827792) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 1044940126306500620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564549) (lf 6789167512429386874900) (lf 7852564549) (lf 7852564549)) (lf 3506491)) (node (node (lf 10134659219) (lf 7516897304) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 1099000916034355242) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 8560118010396182773810) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 103914386186389) (lf 8053981230) (lf 103914386186389) (lf 103914386186389)) (node (lf 130305886871749) (lf 1062957271447494724) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255332443) (lf 8707908145663846449220) (lf 8255332443) (lf 8255332443)) (lf 107212852920344)) (node (node (lf 127555698213000) (lf 113257751642190) (lf 127555698213000) (lf 127555698213000)) (node (lf 12618104422856248672278) (lf 9002641686692668473352) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658034753) (lf 10939449408)))) (node (node (node (node (lf 1335429) (lf 10939531350) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 122609103093823) (lf 61026049810471) (lf 61026049810471)) (node (lf 1567305453124927516) (lf 7674692286165279014920) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3244301)) (node (node (lf 11476885643) (lf 113257751363600) (lf 11476885643) (lf 11476885643)) (node (lf 67623924883483) (lf 945837291984273428) (lf 67623924883483) (lf 67623924883483)) (node (lf 16577781927) (lf 846758099980615700) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 5838675991) (lf 981870486714056732) (lf 5838675991) (lf 5838675991)) (node (lf 12027736550504384708614) (lf 1004406083345154104) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255332403) (lf 9003056040948131495986) (lf 8255332403) (lf 8255332403)) (lf 3277173)) (node (node (lf 1826977) (lf 13690994752) (lf 1826977) (lf 1826977)) (node (lf 114912858300615) (lf 1004417079669555274) (lf 114912858300615) (lf 114912858300615)) (lf 68727329235005) (lf 89620667023388))) (node (node (node (lf 106501) (lf 13087211632) (lf 106501) (lf 106501)) (node (lf 3825623061) (lf 909832137216704520) (lf 3825623061) (lf 3825623061)) (node (lf 12987084341976450596896) (lf 7231871351402665394188) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3522845)) (node (node (lf 13758472325) (lf 5771739160) (lf 13758472325) (lf 13758472325)) (node (lf 68723570860061) (lf 1004411579695415334) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181262891) (lf 6936777503711955402790) (lf 7181262891) (lf 7181262891)) (lf 3244369)) (node (node (lf 10330428900450345582600) (lf 85769423945756) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 14027366537) (lf 882808887433527356) (lf 14027366537) (lf 14027366537)) (node (lf 8389566565) (lf 9002920936257845018680) (lf 8389566565) (lf 8389566565)) (lf 3473791)) (node (node (lf 6509830169) (lf 113263388573774) (lf 6509830169) (lf 6509830169)) (node (lf 1513271053890756686) (lf 1044957723055947856) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1056887) (lf 10939449390))) (node (node (node (lf 4764917767) (lf 85766202163216) (lf 4764917767) (lf 4764917767)) (node (lf 31339772796967) (lf 765688908842614796) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 9002893890470824935436) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 44531361882121) (lf 119860458373144) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564859) (lf 1004411579963850794) (lf 1564859) (lf 1564859)) (node (lf 1639378441399517284) (lf 6936777505910978658346) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3318163)) (node (node (lf 1286173) (lf 13691191342) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 936856481008582724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528440393833) (lf 9002947960054632546364) (lf 66528440393833) (lf 66528440393833)) (lf 10939269136)) (node (node (lf 15503646887) (lf 138552156323936) (lf 15503646887) (lf 15503646887)) (node (lf 2007251) (lf 134155384815708) (lf 2007251) (lf 2007251)) (lf 2023663) (lf 112162669617210))) (node (node (node (lf 1188959098322862084) (lf 112162668757008) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515577) (lf 860278798225293332) (lf 1515577) (lf 1515577)) (node (lf 16443580645) (lf 6936777493816350752788) (lf 16443580645) (lf 16443580645)) (lf 3408193)) (node (node (lf 12013723795) (lf 1135026961187029016) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 1004410480989077554) (lf 1613893) (lf 1613893)) (node (lf 16040911055) (lf 7453331380370105925682) (lf 16040911055) (lf 16040911055)) (lf 3342697)) (node (node (lf 720662262378037388) (lf 927853685638807606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114912724033677) (lf 1099000917779185732) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255135803) (lf 945864779573641286) (lf 8255135803) (lf 8255135803)) (lf 13086752792)) (node (node (lf 1342130966160039946) (lf 7516979286) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 51133398278171) (lf 7231790284410349322248) (lf 51133398278171) (lf 51133398278171)) (lf 2105596) (lf 10939531328)))) (node (node (node (node (lf 1335431) (lf 10939727958) (lf 1335431) (lf 1335431)) (node (lf 3959873587) (lf 860264503768612872) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 8707709954294892953608) (lf 1826911) (lf 1826911)) (lf 3457297)) (node (node (lf 1155085) (lf 1135026961187029008) (lf 1155085) (lf 1155085)) (node (lf 103916399648923) (lf 1044957719029415956) (lf 103916399648923) (lf 103916399648923)) (node (lf 66528037642343) (lf 7674728321559367811092) (lf 66528037642343) (lf 66528037642343)) (lf 3244363)) (node (node (lf 5838921751) (lf 927853683893977116) (lf 5838921751) (lf 5838921751)) (node (lf 1035941177349128326) (lf 891817741928415288) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846332147) (lf 846777891189915704) (lf 16846332147) (lf 16846332147)) (lf 3449251)) (node (node (lf 1826971) (lf 113256140750912) (lf 1826971) (lf 1826971)) (node (lf 113813078204559) (lf 122609103241290) (lf 113813078204559) (lf 113813078204559)) (lf 114852675792889672658288700) (lf 112161126055964))) (node (node (node (lf 565253) (lf 85763786211344) (lf 565253) (lf 565253)) (node (lf 958515) (lf 105012488011784) (lf 958515) (lf 958515)) (node (lf 876647) (lf 9002776796880513089548) (lf 876647) (lf 876647)) (lf 3490079)) (node (node (lf 5301739535) (lf 100059853537304) (lf 5301739535) (lf 5301739535)) (node (lf 8389107741) (lf 122606687322150) (lf 8389107741) (lf 8389107741)) (node (lf 15906726091) (lf 7674674288259443916838) (lf 15906726091) (lf 15906726091)) (lf 3227987)) (node (node (lf 6107144219) (lf 1134992876326813724) (lf 6107144219) (lf 6107144219)) (node (lf 1908945) (lf 936852082962071612) (lf 1908945) (lf 1908945)) (node (lf 138554908754148) (lf 1062950674377703480) (lf 138554908754148) (lf 138554908754148)) (lf 89620667195420)) (node (node (lf 1319068) (lf 113263388852302) (lf 1319068) (lf 1319068)) (node (lf 14027440332) (lf 1099000918584492112) (lf 14027440332) (lf 14027440332)) (lf 974959) (lf 6442999854))) (node (node (node (lf 11208302727) (lf 85768349646864) (lf 11208302727) (lf 11208302727)) (node (lf 65424633159703) (lf 882782499154460684) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929278100447367282850) (lf 1044912086343974924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326251)) (node (node (lf 10035389081661512728584) (lf 138552156323864) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 96718788228421268288241696) (lf 1004418177033715754) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726093) (lf 7231952432688632627242) (lf 15906726093) (lf 15906726093)) (lf 3473761)) (node (node (lf 33537050976269) (lf 6443155502) (lf 33537050976269) (lf 33537050976269)) (node (lf 8634058124478226456770) (lf 1004418178778546244) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13872528070710259515448) (lf 9003056046445689634876) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 10939449360)) (node (node (lf 1908903) (lf 981897974504931406) (lf 1908903) (lf 1908903)) (node (lf 16443400341) (lf 1099005860212703327) (lf 16443400341) (lf 16443400341)) (lf 9445859000902036996286) (lf 102265520914490))) (node (node (node (lf 1812045835) (lf 6442975248) (lf 1812045835) (lf 1812045835)) (node (lf 35737953558553) (lf 1004400583371014164) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892455) (lf 6936804515414115024916) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 1220629) (lf 8053981208) (lf 1220629) (lf 1220629)) (node (lf 1459221259480481796) (lf 936853737799548978) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 62129856913489) (lf 8707709977384637136946) (lf 62129856913489) (lf 62129856913489)) (lf 3195245)) (node (node (lf 846764701413179532) (lf 112162668806202) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 936861435992506508) (lf 1004418178912763974) (lf 936861435992506508) (lf 936861435992506508)) (lf 16980598971) (lf 10939449368)) (node (node (lf 1053944578863022218) (lf 119854284406874) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825608357357961242) (lf 8707529810309797806088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3219847) (lf 10939727936))))) (node (node (node (node (node (lf 90119) (lf 13691805782) (lf 90119) (lf 90119)) (node (lf 15906349227) (lf 8053981280) (lf 15906349227) (lf 15906349227)) (node (lf 1126021967331803290) (lf 7231925392399170682888) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326211)) (node (node (lf 5033385995) (lf 13690912784) (lf 5033385995) (lf 5033385995)) (node (lf 8120639513) (lf 882786897200971796) (lf 8120639513) (lf 8120639513)) (node (lf 7449927751) (lf 8560117993903508357140) (lf 7449927751) (lf 7449927751)) (lf 3260741)) (node (node (lf 10537312403) (lf 85769423536156) (lf 10537312403) (lf 10537312403)) (node (lf 1630279) (lf 1044957721042681906) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323209296) (lf 8707746006181656166450) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3375473)) (node (node (lf 221199) (lf 112162669068346) (lf 221199) (lf 221199)) (node (lf 61028331806795) (lf 1044943972181205062) (lf 61028331806795) (lf 61028331806795)) (lf 2072701) (lf 10939662360))) (node (node (node (lf 1597587) (lf 119857707155546) (lf 1597587) (lf 1597587)) (node (lf 133603213598867) (lf 860290892048072712) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827035) (lf 9003056017858387312648) (lf 1827035) (lf 1827035)) (lf 3375385)) (node (node (lf 1206980094371930122) (lf 85766202163224) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9224227823600260169882) (lf 1099000914557960212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908965) (lf 936830092528189460) (lf 1908965) (lf 1908965)) (lf 3408207)) (node (node (lf 18143619751945) (lf 112160655999004) (lf 18143619751945) (lf 18143619751945)) (node (lf 1712327) (lf 1044940129259290680) (lf 1712327) (lf 1712327)) (node (lf 16846315699) (lf 7674728341350577111096) (lf 16846315699) (lf 16846315699)) (lf 3391869)) (node (node (lf 1318945) (lf 119853210615872) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125265038) (lf 945870283775557712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141304224719037) (lf 89620667564060))) (node (node (node (lf 13221666949) (lf 119852807421968) (lf 13221666949) (lf 13221666949)) (node (lf 7852204053) (lf 1062954524547579912) (lf 7852204053) (lf 7852204053)) (node (lf 1925349) (lf 7231952416195958210572) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 5301985295) (lf 5771886616) (lf 5301985295) (lf 5301985295)) (node (lf 16980091037) (lf 1099000915765919782) (lf 16980091037) (lf 16980091037)) (node (lf 1941613) (lf 9002857875967457067046) (lf 1941613) (lf 1941613)) (lf 3539287)) (node (node (lf 12550643867) (lf 5771886638) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 891820491177246788) (lf 1663051) (lf 1663051)) (node (lf 8121147447) (lf 882808887232200764) (lf 8121147447) (lf 8121147447)) (lf 10939727939)) (node (node (lf 1368103) (lf 138552156323926) (lf 1368103) (lf 1368103)) (node (lf 12470512453668972421186) (lf 1062972121699680338) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2105591) (lf 100066497396790))) (node (node (node (lf 13355901063) (lf 113254932529168) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669491) (lf 945832893937762316) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 6789149498030877360148) (lf 7852630117) (lf 7852630117)) (lf 3424567)) (node (node (lf 3422773267) (lf 113257751363608) (lf 3422773267) (lf 3422773267)) (node (lf 581699) (lf 1062942977796333610) (lf 581699) (lf 581699)) (node (lf 1135037413930598604) (lf 8560172049193664806954) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195235)) (node (node (lf 85837127663781805736280084) (lf 7516979246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 114912724082885) (lf 1044942872669577284) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389615731) (lf 8707800059272789360708) (lf 8389615731) (lf 8389615731)) (lf 10939727888)) (node (node (lf 1908921) (lf 981897976518230094) (lf 1908921) (lf 1908921)) (node (lf 134154513055892) (lf 6936606350433440595976) (lf 134154513055892) (lf 134154513055892)) (lf 8658067521) (lf 13690757184)))) (node (node (node (node (lf 1106053) (lf 113262784593998) (lf 1106053) (lf 1106053)) (node (lf 1941645) (lf 122606687084582) (lf 1941645) (lf 1941645)) (node (lf 68725718605853) (lf 9002839845076273135624) (lf 68725718605853) (lf 68725718605853)) (lf 3293449)) (node (node (lf 13624254603) (lf 13691191312) (lf 13624254603) (lf 13624254603)) (node (lf 33539064487979) (lf 909808494965243924) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 7305757411287486660628) (lf 16040911047) (lf 16040911047)) (lf 3211591)) (node (node (lf 1677910035) (lf 837755300114546716) (lf 1677910035) (lf 1677910035)) (node (lf 12027736550504854511682) (lf 1098983324385181746) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986896979) (lf 9002947954557074407474) (lf 7986896979) (lf 7986896979)) (lf 3539313)) (node (node (lf 1319067) (lf 113263388508224) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929465358) (lf 1062972120894373958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 70926889492573) (lf 138549404860440))) (node (node (node (lf 73733) (lf 13087211616) (lf 73733) (lf 73733)) (node (lf 1089973376418857106) (lf 1004410478170505224) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12987084341976450695248) (lf 7674512144379207122956) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3522841)) (node (node (lf 112710479093899) (lf 85768349646872) (lf 112710479093899) (lf 112710479093899)) (node (lf 68723839311931) (lf 860288695038050342) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 9003074038853966594068) (lf 7315742763) (lf 7315742763)) (lf 3539279)) (node (node (lf 10330428900450345598996) (lf 85769960734748) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630345) (lf 1098979471933562936) (lf 1630345) (lf 1630345)) (node (lf 8121131123) (lf 9002893914660080746552) (lf 8121131123) (lf 8121131123)) (lf 3383707)) (node (node (lf 6509830173) (lf 138546787385408) (lf 6509830173) (lf 6509830173)) (node (lf 53331750412305) (lf 114355585384528) (lf 53331750412305) (lf 53331750412305)) (lf 1153060609606910140) (lf 10939269166))) (node (node (node (lf 4764803079) (lf 138546786795536) (lf 4764803079) (lf 4764803079)) (node (lf 958485) (lf 666609717040283660) (lf 958485) (lf 958485)) (node (lf 1925351) (lf 8560136003903971360780) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 9346855575561) (lf 8053587992) (lf 9346855575561) (lf 9346855575561)) (node (lf 516155) (lf 882798991828877354) (lf 516155) (lf 516155)) (node (lf 13429788193594314408036) (lf 891803991859052582) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178845)) (node (node (lf 12550627467) (lf 138546787123246) (lf 12550627467) (lf 12550627467)) (node (lf 12175256455500754599946) (lf 909834883244310596) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 8560199080687033729084) (lf 7986667575) (lf 7986667575)) (lf 10939121680)) (node (node (lf 1324114369164140550) (lf 1135026966556016730) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16309248211) (lf 127558314950748) (lf 16309248211) (lf 16309248211)) (lf 2056431) (lf 100066497855542))) (node (node (node (lf 13745036271623) (lf 7516569616) (lf 13745036271623) (lf 13745036271623)) (node (lf 9076653869361651925142) (lf 1044957718492545036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 958565) (lf 7231889370199221420052) (lf 958565) (lf 958565)) (lf 3277117)) (node (node (lf 10403094675) (lf 8053768216) (lf 10403094675) (lf 10403094675)) (node (lf 1630403) (lf 860288695843356722) (lf 1630403) (lf 1630403)) (node (lf 7449960527) (lf 8707691962986127622194) (lf 7449960527) (lf 7449960527)) (lf 3178857)) (node (node (lf 88521223348365) (lf 138546787516462) (lf 88521223348365) (lf 88521223348365)) (node (lf 112713566560397) (lf 1062972120760156228) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255332411) (lf 9003056050843736145988) (lf 8255332411) (lf 8255332411)) (lf 10939121688)) (node (node (lf 1400875) (lf 1135020364117442638) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 6567707497755597504520) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8657969249) (lf 13086933056)))) (node (node (node (node (lf 1597573) (lf 13087014998) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594852366) (lf 122609640030271) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12839492374438441861148) (lf 7748479262460251439112) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3293453)) (node (node (lf 13624369291) (lf 1135020364117164048) (lf 13624369291) (lf 13624369291)) (node (lf 94905178124558541550665754) (lf 1004418175557320724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15503777959) (lf 8560136008302017871892) (lf 15503777959) (lf 15503777959)) (lf 3342663)) (node (node (lf 3691175955) (lf 85768349941788) (lf 3691175955) (lf 3691175955)) (node (lf 98531217821735768159698950) (lf 882810542673657912) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7718199347) (lf 9003074055346641010738) (lf 7718199347) (lf 7718199347)) (lf 3252619)) (node (node (lf 1269911) (lf 13691125824) (lf 1269911) (lf 1269911)) (node (lf 114912858300559) (lf 945866978798223434) (lf 114912858300559) (lf 114912858300559)) (lf 68726792364093) (lf 837759151358033948))) (node (node (node (lf 4630618117) (lf 138549404860528) (lf 4630618117) (lf 4630618117)) (node (lf 7852204083) (lf 1004413776705437704) (lf 7852204083) (lf 7852204083)) (node (lf 843877) (lf 9002758782482003574796) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 13758603405) (lf 6442827800) (lf 13758603405) (lf 13758603405)) (node (lf 4362575901) (lf 1004413778718703654) (lf 4362575901) (lf 4362575901)) (node (lf 109412288176133265261412394) (lf 7231925408891845099558) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3260753)) (node (node (lf 1269787) (lf 85769960816668) (lf 1269787) (lf 1269787)) (node (lf 1908933) (lf 1004410481660166204) (lf 1908933) (lf 1908933)) (node (lf 13724936103172250681444) (lf 8707800052675719594040) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506559)) (node (node (lf 4362346513) (lf 981897982155374670) (lf 4362346513) (lf 4362346513)) (node (lf 1513262256791076880) (lf 1062963874087403600) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1056863) (lf 13086933038))) (node (node (node (lf 4765048839) (lf 112160655245328) (lf 4765048839) (lf 4765048839)) (node (lf 31339772698647) (lf 860285394758287372) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925315) (lf 891789698207891468) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 44532435656717) (lf 13690994712) (lf 44532435656717) (lf 44532435656717)) (node (lf 1564855) (lf 936853737262678058) (lf 1564855) (lf 1564855)) (node (lf 1639378441600868452) (lf 7231925411090868355114) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375457)) (node (node (lf 51129237069845) (lf 113256140750894) (lf 51129237069845) (lf 51129237069845)) (node (lf 120410416455883) (lf 1004417079266902084) (lf 120410416455883) (lf 120410416455883)) (node (lf 70926621122665) (lf 1044938474623041596) (lf 70926621122665) (lf 70926621122665)) (lf 13086752784)) (node (node (lf 1035927981061849222) (lf 13691191408) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728661) (lf 1062977068226936936) (lf 1728661) (lf 1728661)) (lf 2023647) (lf 927843788759089210))) (node (node (node (lf 1188963496369373188) (lf 102261024309264) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362543159) (lf 1004393986301149204) (lf 4362543159) (lf 4362543159)) (node (lf 16443613413) (lf 7231925398996240449556) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 12013756563) (lf 7516979224) (lf 12013756563) (lf 12013756563)) (node (lf 178127595151426) (lf 891817741525762098) (lf 178127595151426) (lf 178127595151426)) (node (lf 131407344877774) (lf 7674692309255023198258) (lf 131407344877774) (lf 131407344877774)) (lf 3391851)) (node (node (lf 846764701413228692) (lf 112162400550966) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 130306155323533) (lf 1004413780866187334) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980599027) (lf 1044950569250947154) (lf 16980599027) (lf 16980599027)) (lf 13691543576)) (node (node (lf 1342130966965346314) (lf 8053850198) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 67626206978123) (lf 7674512142180183867400) (lf 67626206978123) (lf 67626206978123)) (lf 3162371) (lf 13087014976)))) (node (node (node (node (lf 1597575) (lf 138549404860502) (lf 1597575) (lf 1597575)) (node (lf 7718002739) (lf 1004384089891045384) (lf 7718002739) (lf 7718002739)) (node (lf 794719) (lf 9002857859474782650376) (lf 794719) (lf 794719)) (lf 3490065)) (node (node (lf 15944059559947) (lf 8053850128) (lf 15944059559947) (lf 15944059559947)) (node (lf 7010609527555859234970) (lf 1062954525352886292) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66528037642341) (lf 8560172037099036901396) (lf 66528037642341) (lf 66528037642341)) (lf 3260747)) (node (node (lf 12282159251) (lf 112160655720476) (lf 12282159251) (lf 12282159251)) (node (lf 14027382981) (lf 1004411580903374904) (lf 14027382981) (lf 14027382981)) (node (lf 16443662515) (lf 8560136028093227171896) (lf 16443662515) (lf 16443662515)) (lf 3506553)) (node (node (lf 1237135) (lf 113257214492736) (lf 1237135) (lf 1237135)) (node (lf 131405532684431) (lf 1044946177043005514) (lf 131405532684431) (lf 131405532684431)) (lf 114852675792889672121417788) (lf 927831143905607708))) (node (node (node (lf 9463472261) (lf 4295163920) (lf 9463472261) (lf 9463472261)) (node (lf 7852154901) (lf 74773166784520) (lf 7852154901) (lf 7852154901)) (node (lf 942183) (lf 6789203536828359393292) (lf 942183) (lf 942183)) (lf 3522847)) (node (node (lf 3154239499) (lf 100063611633688) (lf 3154239499) (lf 3154239499)) (node (lf 11658900736126696767516) (lf 1044957720237375526) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16040943787) (lf 9002839861568947552294) (lf 16040943787) (lf 16040943787)) (lf 3277139)) (node (node (lf 3959644179) (lf 100059853537326) (lf 3959644179) (lf 3959644179)) (node (lf 1712265) (lf 103360469106748) (lf 1712265) (lf 1712265)) (node (lf 2023543) (lf 1098979471933538360) (lf 2023543) (lf 2023543)) (lf 10939293760)) (node (node (lf 1368227) (lf 1135020369486250062) (lf 1368227) (lf 1368227)) (node (lf 1728595) (lf 115455097012306) (lf 1728595) (lf 1728595)) (lf 974943) (lf 10939662382))) (node (node (node (lf 13355786375) (lf 85769423388688) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 1004410478438940684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315726437) (lf 1098955282677727244) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 1204243) (lf 113255469662232) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705601568) (lf 122606955757610) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104127590605) (lf 9002839863767970807850) (lf 139104127590605) (lf 139104127590605)) (lf 3490145)) (node (node (lf 51129237020685) (lf 7516897326) (lf 51129237020685) (lf 51129237020685)) (node (lf 8043708269824413548682) (lf 107764958068804) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13872496543863466164280) (lf 9002902928456405270596) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 13086933008)) (node (node (lf 12416508041) (lf 113256140816462) (lf 12416508041) (lf 12416508041)) (node (lf 2007237) (lf 1099005867393450088) (lf 2007237) (lf 2007237)) (lf 2105473) (lf 102265521045562))) (node (node (node (lf 2885787659) (lf 7516717072) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023607) (lf 860288693830090772) (lf 66524816023607) (lf 66524816023607)) (node (lf 7449944167) (lf 7231952420594004721684) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 1677893651) (lf 138546787516440) (lf 1677893651) (lf 1677893651)) (node (lf 1459221259480481796) (lf 936846585403932722) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 70926084186217) (lf 9002857882564526833714) (lf 70926084186217) (lf 70926084186217)) (lf 3244397)) (node (node (lf 270359) (lf 102261024358458) (lf 270359) (lf 270359)) (node (lf 1062962225558880396) (lf 108864469696582) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16846315739) (lf 13086933016)) (node (node (lf 1548459) (lf 119854821277786) (lf 1548459) (lf 1548459)) (node (lf 104576584825608357357895706) (lf 9002677715489687502856) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227907) (lf 13087211584))))))
set_option maxRecDepth 524288 in
private def p20325 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10941c746398cfe18e233ec67f0cf918be33f862e8c4319fc310418d8dc20632319c6e10c651ab637086ac8ce31b84366461f8dc2187a316c6e10c590036338800c8c9719c432546198ce21862308c6710c21180e36a86028c2f1b5430b47098e161c22355c70b0d55198e38e86628d871c7436146e98e521ba238ac7290e4d1b2e39486ca8dd71cbc37546078e5e181a364c72f0d911b0639786c08d4b1cbc352466b8e5e19aa332c72f0cc91c1638287148da71c14369466f8e0a19ba368c7170da11ad638b86b48d3b1c5c34e46158e2e1852359c7250d651b9639186e48bef1c8c2fb46b98e461ae22e1c7350b851c4639c85c28df31cc42e146f78e6e170a376c7330b851bae39685c28a331c4428c44b78df212da374c6f7096d110e37484428dcf1b9c22146e58dca110a31fc6ed088518f63758442831b18f40c6463b8c76063231cc63f031918de31c818c8c0f18dc0c6400d8c0e0032301c603001917fe2ff800c8bf717ec00645f78bee003214bc2cf052d0a66167829887fb10841fe43ed88460fb21f7c42307dd0e4e2128392872310941c8434f85d20d3a1a9c2e906a50d36174834c879b0bac1e64431883e10c2217c41f085d38262138e089c0b06ec702457d85aa15f226bc42709ad37be0dc8dee9c2b17cc6e54659896a19626ecc2f11bb1376e1788dda9bc714a46f14dd385e2374a6d2c1c31b4937261678dc89b8f0b9c6e34dd1884e37426c8c2d51b210ea621483a88803109c200436585e20d921afc2f106bd0d76178835c84f3070c13c43a388520e8a1d0c42907410e9e21483a684db0b5c136427185ae09c2139c2d704e50a9e16a82a685430b54150429f85aa0a7a0ebc1bf03ad08a60e18228845b070c11643d185e60f42137c2d704dd08c60e182308457070c115422f838608ba0fec1c103f90c76177831c86c30bc41b0436385e20d8a204c4270811101621384048807109c2014407884e101a6c5c2f11b15381e1778e0682fb070c0be4e1388ea14f2708c12f1c1f1b6c314c71d0c513836228853c9c1719a4362c6e10d89199e38e86669c13054426b4e0780d2125c18e4e05883e17cc2184e038276059a5fcc1af0dc6059c31ac67f0c6915f62be82a0886b107c21a4beb8db61c6e38e871a8cbb19745f5816102c62f925f5cbf902ba2faa32ecbf317ce057c60c42a385aa0a8a24ac6710cb9124624a84910bb9183e36a860e9b37141c32fcd9b0cbd380605d82188c13122c288825b0886073c30486ec854b0b541524dff85aa15f41524dfd828e05e26fdc5e10a6216726fcc463094537de03f81f685fb118c17e4df59396276420589d092e70ba425a89730cb10bee01b82fa8d130b5428e851f0541196604481f68ca31b5434446258ce2189230ec3b3037217bc20f84ed05a602ec14686d70dba1cbc38586370cbe1cb430e87091be6086406d80dd0a0a141c0f78485009a01fc01584af08be07dc32d86590daa1c5c30186e90ca2003422181cf022e152c0c685c3026e15941524df389da0b4c05d82169be3179c16e4def883e17bc1d9843280cb02dc056806500c200a26f6c2e505f711a417d4deb81aa222a6f4c07f1b71379e32b86409bcb0bbc214831c9ae311bc2358d709bc703e41e8425f85a2097a6f0c60b0d05372e1668dca9bbf00c417d4ddd8052047c112826e9bb7023c1af4dd9829205141af488587660eb44424dd78ce618c6397865e8af31b6439486308aef15e42bb845c9bab04f41ff4dd3811e0d8a6e8c57f079e10126e7c2c70b61373633d86df8dc21b7a6e5c1bb05c137262ba8141052d05f629480f9045905ee0bd818f02f936ce2218db309a9371e2468057062937160e28dc380ea190c305c7250c15370634082fc9b7f07142698dbd8dfe19126ddc12f0d821cbc3134db9805603540524db78bf21a0217bc2e505ed36d62218db38df61c8c37242ff85ca0bfa6d8c4af09a136be17d8dad89aa1a1437fc7170dfd181634486051b5719240e246998d321c8c3404da982be02a26d3c6990e4619026d2c5270b0a08ba311c7050c45368e05486990e46184a6d0c1150a8a04cc2b08d9f8c5a1b8438f44d78af61012269c4d70872134a6cec0ed0215365625684d49b23160c15045b388ba13dc28e85dc81df10f425040ed81de03b40d2406582d605bc05681a501da01922d8c5b10b8a16ca032c1bf017200a40b5816f00c919560e18d90800b00140018d94874b10a41d246098c12195234ac6d50d29366e39787068d1b1c8c34c45f98bf21a326c9c68d0e461bba32bc7230cad1a6e2c884d48d1f1a3c34d46bf895e364a300c6010d7d366600280011b2f120c18946f1894617f62fe86f08d1f17f43474d95895a0d426c9c6fb09a925ce1a886a10cb5193e392864e8d431814350464d8e461932467c6dd117f1c2c30e411f8242047c01448bd8af6052420242df8176037213dc2cd05bd09e6078822c84ef09dc13c828704f622f213cc27712e609e44674277850a09dc14188be9b2303c428f822c9b1f06440cb81789b1b051c111829e9b1705140a483629b13064c0cc81789b0f092c69f4d85837e114411181d69b0736146c18245046633fa6c2c2411b09360e6c18d85849608e46784d8399d208f46914d8185060a143c6406580ca069217cc2e505f135fe0178039006a2f926bec1bb05b9) (ReplayFast.packedGroup 6 0x291a288c4970a223a945a349918c92194438545118906013c17384970bb6068c165802f1322284c5b581c50a2219043248643159a17e430785fd12ea1b5403a84a107520ec41de8b52932300bc4bcc2e70c0a0bf24bbc64b038925d616a8515898602640fe45118906013c25781c50c82192432185f90dca183c2fe86d5062a145c28a851100ee128425184eb1d2217a4469c6c50ded19a672984a084fb12bc372426183ba29d20cdc26114ea125c19c8a310662068c2ed83a707a6066c76386691469098653a84970bb6068c19883a704c2066c763426184fa0cc453a849705ae0f4c1f0819b12ee19a45bf8b7907e223544e68979022a09842a28e0a8cd329d424b81a30bb60e9c16b88d3132623544e489cd136e25e42f681b304c20e14722866891a729d424b81a30bb60e9c469897492ef2c8454648d3870a234a4bac2d7131e26e44ba89bd11a206d42f5827f04c2199471648d3975a0fc45d3427d94ea125c16b83d307c20f7c4c8897711a609f40ee81d9164e2c9453f8b1d165a120c071804f0a163b32767c1d708a208c2766c31507961a4e30086929d9701dc764c60b0c8607122e9c07f01d6071430186488337174c0cd83d308092c860ec82431641125e16b8069892e01a40eb4ec785ae0d741af844f0032075a6e9c4bd1ba53b1604086491d87185c0544ec189060c3a75fc089096a0d4a75ec08101513aee25e84e6899f1bfc2674eb98a3e08aa75bc07f01512abe2578df6955718543224a7594ea2aac1198aaf1d6b0b5c1454eb38906013c18a4eb18c92194417f4ac3807a0be253ac2d505ae08ac4b9851f14ea093c5614eaf8152161c0aa82c89c17382c1f74ead89da1412755c2b90e2d3aa6167856b0dd53a9e2f88e31836e38c2752c03d1d47181417b4e578a4e395a750cc83049e34e272cc0c71cb1167620585690bca06bc72682bd0b3939ce0dc80bd1ce610d274fc04d006201dc6f082f89d3b151408a85eb036a04bc31386290c5a1b0436d871f07de10d42b083070756126c1a24e9b82a616142024e199c320b8274cc13b0ad60a5a74bc2c31bfd3a562f2840b08650ffe0dc83af07fd3a4e18083e69d2304542a283ec8c7f192c31f4e8f88162732746c5911aad098614081130a8e0982745cd57189e057c64b48b1881622c2099c1b502653a262a2855c9c1f17ac4f6c1b51c1d27a60d982b90bce0a0c16e48a3828e0a9244ac895140e228c1d789ec912b22541d983b113d1225644f83ad112902be057835b06f939a64b98d829cc739a417f4e17858a398a4ebc1bb1c2d1b2e44780b70d95223e4eb888e8d973a2436589d793a60ecc4eb46cb87561b2a744c3ab111e1b2e16386ca9d0f06dc6f985f10c6238b633982e089bf0c042bd83570e46137c200837b03320f3c26c8e2d07453a1646780da9d0704742a7818d0cd2097a31dc63b01b53a060dc8e4301b939de73b814d045139fe23b853c9cfb01340e74e7782fa39dc1154e7b809a1cca73cc1030352059a73bc527080939d62e68da504dd39ce1c786ab8d561b724b9c0f1045116764b9859c9ce30bcc17884028e57006c085440786ae101a354c1150e561aa2737c6390d5d101e2e285c9080e39b60cc83a48c6f18a431b4e6b87220e3c2418e5106a538e60fb804d0c06196a080c1011c7139a625185fd0d0538fe71f82e09ccf010402d80289ccb18a4713c67705c11c8e2bd8e268d9713940bd85b107ca0e020b4c1690c6619ea1ffc0bd01b5051639183fe8287050c0a280288c7722fc31d46a78d961a9a731c1471bfd39860a1810702ed397e0f782109cbb171c2e685ae9cb718643814e5989e20e3a72bc5230bb9395627882169ca717f43214e518d4218f2727c0bb01b5393620885e50865167e13d859f0e2a19d2725c6ed0d860fba700c1bb1c0137166e285049c93131c1bf4e0f886a383c09946fd8bfa1bf2723c67b1c8b1b7c21a4e43919e10d2720c6310c3538fe6e081329c7b047c1384e3b818e0e42204c585081138e609c81669c6f0ecc7004ddf89d6377a71ac0bb1c6138ce02180b89c6309ec70c80da9c5f13b470f870f0a091cae314812e8c6b18d43954e2d86321172715c4eb071d38a61808ddc9c4f0d5c2034e259b7a13522bcc1af0af1388e38685069c43054c2c284069c3f06b470ec5f104f5386e18083809c33187c33d4e178be609ea26fc4df0a7616aa2bccdef0af205a2700c5f304f637c66e684329bbf02f41c74ddd841a082c1c04dd58e12141a387c67d0e1d37166cb84349b8318b433d4daf8866365e36f870c8d4b1a9430d4d8d8c021a1a6bec56907f925ce38a86d88e7337bc39bc8cf01b91cd624a863e80b7016402d81a48e67180c31e4731831a1bda397c0bd01b914a6384850481f303e4294822e8c3b0b5430e406580860192396c46d1b811ca616b8ddc8e4f0b946d74725805e371234dc4670d350bf601882fc8e4702244b9471d85a6380238bc2cd1be11c2e1728dde8dc310846ea46d585ce365a170c2cd05c1085e169821686ab0ba41aa42df836e0b7a219c41f08651b3616b8d8c861f0b9c187431585ce0c52130c2d104c10866169821886a30ba41a8467f859a35f216ec2cd05b90b6e16682da85b30b3416c43cb85d60f2a188c2e706210c4e1738312862f0b9c18b43c785d60f1a1e4c2eb07910ffe21083fe871f)) (q (ReplayFast.packedGroup 6 0x36b417d4b53818e39525a6c4271382102c4e34b478c2a183259dc3af08692cb62f884eb036e0ec459282e0964f17bc1d98def13e7365c28349dd8c2a17fa476c427085227c44f983ad13b9237e2f882da916b23ac21488df04ea231c45a884511da17cc6e584f107622c966ea867896432c245374b1785e6378a584c03d08c63a8a531ca631c0e294a581c427085222c625e835c915f16140a982a48b3f179c2b4859e915b22b445888ae95fb08f41278bee95f719040e24af788820f32577c46b03892b9630b8daa95c30f2c004831495af36d4546457b8af61002569c46503890d8625e83609593130c1b14a9f88be10e472981c480fb0bac074807d0bed2a3628084d0950b16442094a75810229d253dc483009e0c4a53ac4ad06a11a4e1e686930da929b62428e7c94af120c2514a47895e07146f38df69487025c04c82a4947b00d40178be8947307e40a7829e946311c47524a2b9b1a0bfa513c471007a0712512c64f0c85288e50e855c81d703ac28b83cc943b19f439049798e0a1c0224bc5ed0aba07d6390867d05c1066e2f682e080a3020c028800c81cf086c073847108de2c92009c013004202e2073cea504360b5416b8973164a093c542405d86e2374a002c05d01ce00bc00281f508ca29d424b8a1d15ee25e4579405d81ce00bc02e800503ea11940cd837306ea0d9c50e8b0914ae2bec58184ad0102071432086490c8a1a3430b82618dfe098250ecb2714e926f6257869a81cf29d459380e692eb02041f883528463057c75b40e7800a2cb453a405d800a29d451381f508ca288c02e802f038a190432486430bf2183c2fe8a2480bb25d400281f508ca066c53a80e7007200d402e85d3164e0de452b405d800a29d416b8b09148e2a7c02e8b7f08a2075a073c1f512ea08c42328a75038a192430b865105fe2a344de819b14ea0de40ed8a1d041a039a511c00514ea125c51c423192ea07d42328a75092e08c401781c50c82192432185f90c1e17f45118a251716080c5694a258906013c250807507620c4a511c975176e080c56b42319446001453a82d505ae113c22a81d7003601741188a24944725d45158a7503b6080c5114a2b800a29d416a82d716122b9452381fd00ba00847674975800a29d45188975145628f42578b27159128f60fa800514ea125c37e8a389463001453a8497146228e65938af6946b36f42684a31800a07d453a8a2b0dfa12b45938afa945729d40028a27964e2bf2509c4d10d1f25dc381443989060b2e28084a084c30d4c054840f1b29001653a81d914ea00141f08a7a81cf2c7475b80e701aa28f40b18a2681cf2eb40b18b3a800b098400281f508ca29d424b82cb087201b40e286410c92190c2fc860f0ca217f43858a13168e296c71682e709062c5c6cf831500ea128c0d881150bee033c07380eb0c721b1c7484439800a07d423281c5000a07d423286490ca20bfc5468a7484c3001453a8261151a07d453a8497168e120c509809d08ca066c165804f038a190432486430bf21a3430785fd062a0c4c58b807509420ec40d88115017a2d4c1bb836b16d62d345af863b095a0fe4043835284c300140fa8465038a07d42328eb0800b29d401e8035005e09840028a8c84c329d40ed8a1c800b066c53a837903b600bc01a803d03ea066c53a8497145628745188a4706ea0dbc51c8005146907d653a81db04c229d40cd81f508721a3c5eb83790ba51a3e1308a4303ea10e43478b2116c91a3e130868f03ea10e453a8497170a290c017819b06ea0dbc5d98b9f070a2bbc570808914da0d42577c20103e929b64bb86a2887309840cd8ba708d60de45eb41f584c2290c53681f517ae2f2c21c8aee979709840fa8bd7033629d45e5820315c212d45cf836d0ba52bbe1308a75092e2e14027819b086e2e9c1b9836d17662e7c1c2808115de0c4a5e5c26103ea2f5c5368a43005e07141308a75092e2e140cd86410c921a34328870b16ca0dcc1b68bb3173e0e14040835083eb09845368a43005e11ac34781f5173e02046cc86410c92191434686170dfe0d4c05484d5081e2f2a6ccc46b005e07120fac2610d1e29b42358a43005e25d457081c500fe190432486450cae185c37f81f5014a36e426884d509da178c6cd871c8d1f12bc2568ae112ea2e7a002c385000a1a3c6cc4ec789061282722c0a91cb6365237ec45f0906140425086fd09a138b6515804f168d2bbe347835094ff196c30b8eb694f72c9c53d8a7f04762bba53dc24314f5382e2c887269bc30a3c566419b94ea07740cd4a7b84662c9c53d4d9f80fe0204566897516991cd601882ff1bc201d232cc4b50e6a1962288c0310d161a0c30885fd00ee0a046fc419b833614445d3c46508e22d92288c19b14ea174c2884b7f85aa0b5c078823096e304547448b599b3e04ba32fcead0cbe1c7258bc04f00ed264622a853c8ba7125c16a8b271d4a2d1c579899105ce08e411d823316e22ccc5428b170b52077c1648a2b07ba05cc103802f009e2d6452d85d3159914462888b27047a09140ec8aee932308f457945118a2226425bcc04f025201da4c8cb25164e00f40e28991165b076c5124b2785aa0b5c115822908a2006c0eb4b2585aa0b5c5b88eb915e514462888b6503b6290c590c03d1322071258ec07f014914462888ea5151b076c51549bd83b6) (q (ReplayFast.packedGroup 6 0x12bc06883d5178601541f18a9d00762f3c17c805107d21a0c35986870da61a0435c80e305ca286c20e84290246017c3728513024e10ac20c8711070f13ec4f24127883a109c20989fd0b1e13ec388412387d210fc2438309079a0fcc388842b0a060ed2028c68b0d020b1402a811501a22f3c1ea8bc31712048c1f8805f1742153402886c707dd048e5c486870da61a0435c868d0d160b1402a81150b562da406883e3153a00ec5e783d51786038c1728a1b083a0f3422085130a1e0fbc36386c500a22e841a68353018a0e1c04386f70c7210ac0d4841480a310a47038abf058a015408a85ab16d203441f18a9d00760f545e180e305ca286c20e88ab15c60cbc0288a45024e013431c80850019017e02a80d1179e0f545e185ab16d20b9421383f107822e84455805d15c62f6c25784690dc901562d58b6901a20f8c54e803b179e0f545e180e305ca14b41628a1b083a109c214862d174222ac02e808f1bb60dac5718bdb06ca2ed46f6844f088e115447686810d160fd41f985f90d720f2c21f850f0a2e2c1c02a8b891c0e379455f801b00be01445228129024e048c31c87210a7a08bc2af8e17020624ba02ac41d062a0c3c02a8053071223d44fb89f50a06156c38d86ec91eb06d431c84188c5b16ac5b480d107c62a7401d8bcf07aa2f0c07183f10792180434382f88b570f7c06844d9968e01d220dc8ab174110661c4842b0e210bd62f785e50999074602b848d062503460688b6905ea2f3c1e98bc306020cc45da84270852376c5d083f1084e10a40e889b685eb03445b4833901a22da45228bcf14de06540ce83e1153a05d40af8331176a0354180885683a30e141908b8881a300f420c80d101fa0efc17a83e681a3277454e8bdf0832142c068846d05fe1a1c36986810d7219342fc82f505ca0b1450d85d10b9610742138429050e14c45e783f107ea2e844558b5f15c6074420d8155035218b41e589f901be16ac26c8b29021518b608a8545078604bc31386c10c0e0fbc04180530bed074616281b50bd6074447a8da083a30b142f581b51436107421483cb0012039409786270c5a181c38f85610a86151c18a8b891c0e2afc10981d093bb2f7c20c850b01a211b417f86870e0a1a2c30c8537179e109c21483f1081e16445d08bdb16060dc425e836514de01ec054441997be109c20c40d197be109c068841997860bcc6f18b0707ae08fc54e40d1979e0b145ef846d05fe1a1c28586810d720f1c1e680e3153a03a406f800b022a1b4c3458619143610744ee806d00820914085813102aa189c20c84150b1a16540da89ed1682181c0b98a6f01a2028a4eec46d05fe1a0435c850b079a038c54e80e900160b141e381150d0e1a2c30c8a1b083a109c214824513ba16542988b4113fe279c0da8411025e24cc31381730c0e29bc05e80a293bb1b4c382846d05ea104c74e853691eb01b474e48f38d3237b2478c4ad0d7a180434e868706a6000c6f648ef80be3792470cda306a5224e06a838511250f46213842906be0d74010845507a122d62c3853c9157109c21484c38132130c1b247918a3e08ba311c15f179d0e361f583e9071a0e2c39840c5818203142fb42c5858a0f8c31142c5858a1e445e7842711ba22b40ca819d016e05d23c8cbcf084e0b144568195033a1e44455820b02e922ae4558bcf084e0b144568791116a179c4778623055214b413a80fd02e629bc470840b0cfe19dc1ee83e50cc62f0c5b4825101d611a401b8a2a91c32f3c3c88427058a22b40b98a6f115622d4311815511de09d421488e307ca2da4234803705fe1a2c30c80ab165a23da455c8ab0f2122d621388cb081623223c8cbcf084e0b144568195033a2d040bc8597041e2f6a311cbcf17be188c3c88591115708345ed479191c22a745e78427058a22b4311817314de2f7c0aa88b5085223d43c888e9020e08f401a8b0717662f0c1e183f1174222ac117845108aa0d9403d8019013237945718b891d6e0c2c4ee48ab979e0b1421388ad0582188e5e782c517be109c4568195033a2d040bc8595016e2372162cb85153a2dfc01c88ab02aa0b1447885a917b608ec2358b070a3e08bc06f81050c461a1c1ef82ff16d123c65c288e1153922ae5c28a9d115623861278bde91572e1454e803916fe23bc13a8bcf116a286c20e8427085214b42d48bdb047611ac5838bb317860bac0718bb717120fac1ef8b6905fe1a043458625020a05640ab88ab11e22384479830b0bd6158c2fb871f01820632455cb85153a08ec5838bb317862f3c4558b9e9767109c58b48ab979e22ac5c28a9d04762c1c5bf85a917b611ac01c88b5084e0bc46f18bc301c60f045d98b89176f0f7c2148e07157e2da41978e9f14892ece175842708520c2c18483df16d20bfc34086e50bee12a403d8364915710a4455840d11c52e7e1f88ba0970b2dfc5c28bcf0ba2172c2138b9f0b56139445488d7175b103446a4b9f8b520f945ed8b69171711ac7524b85858e2dfe5bf85d10b960f8c2d64b7f8ba2172c2d78b41179e06540ce8a9d02ee058427288a8965300441b248ef91de2f7c1228b28915b22b45bf88f1082223d25bfc40d081e23ea477cb290486231e1f18a9c916b22d459488ef050a231a5b2c42907792d7e21384291bb60d741af8b0314de12a4227801917b637945c482e708d2) (ReplayFast.packedGroup 6 0x13453681cd1d3e128c39a84a10a8e13b40898557019e034c398400d87ea15c450a803708c60bfc34186b30d021ae42fc868b05ca027420e80c10096049c1e1800d018a01fc06b41278616270c06fcb77064e0df2006c42907860c240068b77009a381c55b40d789de285404e841d024e274c2aa85570dee1be4356818d0dd20e3c06b85010771012e35c8441013a062c02580e50bee0f2c03f8115024e235a060c4ef07ea15c401b846305fe1a1c382868b0c321a0435c85f90882102c29b85550aae1bac37b86d70d5a03041c980df07d60c2a060c181018204b421a40df8d5a0634216838e80a7048c08c8ba5142a08c417a80370076118c17f86870e0a1a0435c85f9088210f4172809d083a01b406f857107ea0cbc5bb805309de0c2c1e183e907d60c24062807f024e0c3420585370aae1bdc19f818d085a2e52093c4ef06fe0df426383ab024d0c3620e88d713a615642ab81310c5e1c42185c441087a2b82184c3c3061617da096c037081a0c22029c32f16ee01b450a841d08520c3c18983eb00a60cfc1be8b951372234421686370259037e01b846305fe1a2c30c86810d7202742138429079a002c06f830d136e0cfc1be430d80820274213833f06fa2e5408589c902aa0c261d780a2823308c409182f5006e00ec23182ff0d021ae43468441087a02041f8834f078e0f34004811906122934197833f17260e145de43098d0617f43458611006e118c6fc84a105f201dc2f4828716e10466220812304620bd401b803b08c60bfc34086b907e20f3407483c70232037c004868d01020d3c34185fd0d0e1b4c382868b0c3210f404e83091bf2118c17f86870da61a2c30885570ab20c341be83ab078214c420943c1883a109c74e8847017a06e421a80770dae2834303430d884e272474e88d48613020404e842700da010418485550ab20cfc1be89c911aa383c09883850c4e1b041f743098a6e16340858155014610541d780bd1d010bd61eb809d00762d445ba8b5d08c2142c1f882f5061a0e2418482e91ca225d21c4c429090a120c1c3cab31c0e2d2a186cb51084e10a4197833f16960df45ab8385136d0c2620e8a11096200ec2aa85570966170c38484ad087a00d41f8850b08c2020451783090d761af42fe869d0da212841a7853108260eb428243098962107425986f70d8a1b7c1f88081084e10a41e383cd0012046407483ef060e0d141d582f9086a0e344f142f982b6034c26c80a285eb2dd41eb8b5d0a1600ec2308a11083a0bd421e84ad096a2dbc56882f90de21c4a17cc5370b2a081c59b42f587e2142c23082e912ea1a7c35087050c0218f429b83c7079a11fc24084830b12163408c8e4a858b0fe41fb873084c310a45638e07172508c611883d7178108c60918b9d00762f5413083e116c6118417f86830bfa1a042fc82311432027420e842708520b142ac82f5067e0cbc1be8bb117060e1446889b5136e26e41898115036a04bc1fd80530c6d0bd6091803b17aa09841f0809d16c6118417f86830bfa0b142ac8557046210a452084a105ea0c9c1be8bb1110a37aa17ac03b02462f542308231173a2d8c17f86830bfa1284520868b0c221a042fc809d17060d140278a7b07560c541c583eb0e6a01dc5b280d3025e0dfc31584c70a510b1601d823108c2128a130c03707c22d8a118c429090a120c0abcabd1c0e2e0a093c38f0d5a12da091c09d007606540ce83e315362a440ba808102462a8c09383d91512118c01b82ff0d1618640548163041a2a0a093ca9b013a06540ce817508ee109c54b83f1024e29f428f820d1506058c49084e50a79049e09386bd0d3a25d425a8a790472081c541412787e203aa091c0810076117c2568123152e0f64544803705fe1a0434586850d1a18641304123895a00ec4ba86a30d1a125437d812314f2117c6ca859703fe2a0a091c03b08be2abc6ca828d0b0e165c1648a8281a3147c02fc0f1045d0146232860480770344463805f0b562da4238803b14de00dc17f803b02462f3c54e85ab16d229bc01b868b0c3201440548ae30102106a091c3e301a1017e01d862314dd014601d8a6f0b562da401b8230807703445e783d5178601445da805517420fc40288bb500aa2e8401d832717110156213842906d6376a01dc0d107aa2f0c2d58b6907c62a7401d8bcf05f21a0435c80e3079a0b94345805500be0c2c0068513087611041628a1b083a02240438ae3010608245ed40838d0a1bfc34386d30106105420981a90b1e0e32041c1b505ea0e3202fc0d107aa2f0c2d58b6907c62a7401d82f90d021ae407183cd088201445da868d084e10a44db834d06d62e82028c5ab16d203441f18a9d00762f3c17c86810d721a341ea8bc301c6014402f8ba107e20e141e684410699017e2d58b6901a20f8c54e803b179e0be402886830d661a0435c868b058a015408a83d51786038c1728a1b083a22ac571812300be10fc1868309079a00341fa80830c7206d40d883b680bf048c2d58b69084e01745ed846911562b8c25780d107aa2f0c02a83e3153a00ec5e782f900a20fa434386d30d020b1408a80e305ca14b450d841d0852017c3728513024e0e1c20a89e30352055c0628638870f1074213842908561bac38c855b14020eb44f34127884e10a41c48386824716ac5b4842700ba2f6c23488ab15c6)))) (q (q (ReplayFast.packedGroup 6 0xfc41e483cd0882144c1a9834d010e0e1455c83771582020c0828159071a13fc2c784cc80ab0c2455d830b156600f423182ff0d021a3435c868b0c320c3434286ff00aa0dc417c8ab9158212a422384550a0222d4266430d84c2294c0af8315061a2ada18ac3f115ee25d2186c8ab1d6e2aa2185c33106122aec1ef8ac70a16118455e80fd00a20b9c0ef842708522ae41858ab706020d7458184a915ae2b02185c42708520e141f88e93136d0c2621382f31bc62ab41ea823f158d098621380e301c22aec58b8aac84131a543244123805a2de2028c49b0616012c02883d70715014624d830b00120c241868315005e11940ef82eb00a209842858387024612a417c820916ed0e1e185849b00120c242148e07041e0144130850b05d6126c185800906120c3418a802f08ca077c560812305fb12a425682f9156d0146175830b0936012c02883e5070d01461868315005e014417e438788520e1a185c30d062a093c121823b04c20c2c1c78bb307160bac0ec83890c92194417e83df15650e26186831506a300bc56940eb805e03ac37a430d865e0d42104c4b5095a2b541048b8e83bf126c23e848509060c3418a88ef03be012c1c4830b048a0f8c130438991de0e4a0efc48509060c3418a8ab50486077c185430d886e0ee41c480310c0a0c321c7c429071d0ee624d83b90906121412783df04c10ee61f0804a8727077c55a438f95f2381c556438b88522aec7038b7c86a3076c55a4315885228cc7038a20861b10dc17f430b88522c7c7038ab0861310a453142f5805e013476542c5841e012c0048b2107c2297a131c3e3009508c6131822a80970024528804b041e2a8a025c03b08ca002452882f5058a2a9c0258a9104fa2a2454d803d1c15012e17a82c5154e08c401d804b08ca0ba431e865106122a4c19882f715110c2617a804b154e08c417484430dfe1404266859115350be62138429011e0d9217ac4ad095e2a444558a78858b00ec58483df151109f6213842906de376a118c4270a16143454b8b1714f9087e22f827c83170a0c096c12f024f370416e4119824e24ea074c85d10b20eb442f40c18b2214da051c4af0df9002600482f10076109c074811901462a8c060812d178e378c58583dd047a2f8a060c429090a120c060412d884e10a4232818b025a12a41ae8035038a192432882ff06022dba0adc021021504b617586570dca37dc28b850b051a2c2c0688be281470464004803b0146056c09641cd809a1c92096ca9705d6012c257846503161b94096851714f9062e01a846515f504b60968a9305d6012c2578465084e10a432b86e5155e1424146822f00420d7c1b38ea5151104b6257803508ca04b20adc0a3023212bc00480350076119417884271bc60f4453e815b15120d9c0968a9282b7012c01a846505ca0bfc25786810cae1b9410f8aae814704640ad8b650145048e31f8ad2814700ec257803508ca028c32486450ca21bfc17f8a8d02462d5a0adc119006a00ec232815b15ca3ada0adc00901d20464257803500761194213815b06ce062c26a80a30c82192432b8651155e0a3417f8b63071226f4207841116ea209406886e5043e2bd20c5c03508ca1a3a0adc4af006a00ec232809d0702048c096c68f1519049e501840d1411048e01a846517621a3c4de83e51779046600488ab01d229e4455803b006a1194213842902320f441af835d15ba0064254844f05d6379456a84830146190432486e50ca2142c17f8aed07ca2b4208cc8ab006a2ba401d8adf02321194091836715b614046df8427081e10444fe4123806a11945688eb10145046601a8465084e10a405186490c8a185c32886ff015201ec1af8365095222ac5468adb06ce0bfc56840e9806a00ec23281190d160bfc0744119806a00ec075c46512ed03a62138009085212f41b2807b16060db401a803b08ca2d8c57280350152058c1068b3681cb19a40e240df81e2042a06bc38503a10316242804d039903065c78e071581028e01a8ad2801706ec2f982e11b9a3812004c12300122a6c548800b154e028c1df83e68147109c54b82f31bc6014e11e8a7c809710a4242848314ee381c545400d924e10344e9400b87a62a5c1f883311526109c214832106722a2c4498a1e80130f84118812300760f5c17a82e508c600dc004800b17322e9428582ff0d021b94214848509062adc7038b76801700dc01d846305ca0f5c20e84290102014c50b8bc900960bf400586810d161a0c2fc864d0d1a184430c85fd06a60d4405183f7001a2df47038abb090a013453681cd1d3e128c250854709da044c2ab82c4801b120c027838b001a0c52029c03712ea1a6417f404b8076118c1eb8a3b065e0bfc5be86810d1a0d441c2833f175500261eb8009173212b425a8bc704062b72006c4a300ee15542ab88d31d21002e01b846305fe1a2c30c80de8013110421e823102460bd401b803b08c6027420e842905fe1a0434585f90d72186408c8a15174a014c51b800d01d60f1c1e6800b00120394074804b09de030455b8e07018a028c06b80df819e029206bce6f071d028e01b815b01a6028a062c3ab06890306340864d006e29b40e682f90a22031c741404b884e10a44db8a7b01bd003650a803708c60bfc34185fd0d0219342fc843d083a10a42b883f5001a29ec5bb8e07156e) (ReplayFast.packedGroup 6 0x19dc33986290d861bac1c485c31d22144c1f980e3009e1a4a50bc289142d287633b867b0d861b7c2e186351d8e364c36a4a1b9cca04ba396c4db0e59141627583b10a0928662a28560942f04cc6e08e148b8704542e14a158bde28420fac5eb050a07d41314a1183720ecc21a4a0f85123852093c283024d124e24985dc941b06dc4c04a03836e09ea500caab1d6d27962788e5913ca08624fece1901b527d61d88ea68a2f145c17049ed858e13942d849e783b209ca476c1bb11d9279635686608107020c01d49e38bde17944d949dd922e26bc20789a68e0b27f4504840f12691ba62f58704878317a4374428185020f024dac4f11c75158e2bf856289bf0eec26f49ab801a27324d4c6d10d09267e2f78daf0a091c3e38788f493033874387c70f11dd0d86704836092fb11946bd497788ca11ac2388d6c927700e45fa46a386e21a8a497c28911ad246e2f88b251c3d245619e81ec8c4b0a0431246a38c5a1a8a45ac5ed116a0b82488c1bb03661e0a487c13d081a0b1247ac5f105c123be2f8850491db391c70a48d38bde3712468c1bb0be610d46e689d6919b0d5c1d1472188ee021a2ecca230c7d12fe390867d0c7d12562f5849504c502462ed85d9097e07f400e80910349231e159897c917b14c44f488b5943a157a453ca1d09f5220e15e88829127015c0e7488185620acc48d4853856e0aac42947058bda1c120b3c2bd02cd216629885e1036e0a147558825943a3a223bfc24919551df625c84e68eeb102c48a4735837610d2396c4e108b9166638a85988e531ca44408287107d1ca6141828510991c9e1d989968e270ae415b8860896306a408184b08e230c6c03547058bc226ba2c6c03515dd14462ed85d90baa09cc0d285110bb6176407a858c812b07e404d401d812a007237ec21d12f51be620689928de3193453646ed8a3e08b233fc67f13020ac448c46e98bd617b44d5462d837606bc0da88a683a7108c316401d897e07f200cc01d0032003c0e9811f00d51b1e48d840d1351110e09084428d8336043ff82870ee91aee15582b705722442351c8cb0352245a096c11502591a8608583e68d17265c4ca83ad131d121e15c848682d306b415b81690c7d19fe15b82ab121d19962ed85cf0bb217243324669801e004406646658922075a32fc1c103861fc429b87d082cf15a4207813d02cd1966356867a8c7f06b415b82dc8c6b06e459d4571850a15c227bc45108aa13da0b3c1670c6a37ea312c1130a8e189231bc53d1b0518be14489e90a62288a2dcc5e10b7118b62a28ea88b7306bc2dc43cf879e0d5c200462b8086042a313c1bf038609b22dcc2bd082214c42dc843089eb00bc6e18350861713d418545b5850604b22b1c3cf077d04b60d98103056e04b22afc5630b6a157a2dcc6db0db21c6c38a855d0b7237ea308c71b0e2a1842053c289014d184629886108c4b2d642ae462397f210ca308c59b0b721572305c411057602aa302c19704e50f0608983c08bf7182c2fd45d38be637c41e645c38a8a0fba2d5c5ef0869164e70383448b1f18dc09741278366040c15b81270261163607b81a48b13165c2c98d3e8ae30adc055455b805e0d440278dc28ab303dc2884555806a2b9458e4003806a2b94001435395fa2ffc11d8c0882ff369c1a9413580720712098c13502fe04c22a6c8cd050e26c229bc153054d14a64cf83af1355145e50e85608a230a741174503836a151c08985eb086a1b6c31486670e360f04097823f0ab913ee2f085310ab913be2f581b5086913662b486ea896f194c34a8dc6814f06cc05344b39c2210d2258c12f030a0592251c1bb014d02ae7028dcd0799029e2f98e470799000e0558003014d12565f58434890f14c41428d228903199438c855c80cb06fc03242e585ca1cb2039c02f00e511fe174865888fb108c741444388b21ca2220c4690e4d0e3e0db838e887f00d454f40c188ce0302165c45f059510ee22f8a8c88732e9c2e94437875e39ca216c4ed0cbd10ae2f88e2e883706dc71a4387835e0e1a184c1b90611106601a81c4880b00dc17f43fb88be10e21fac1b71c9d0e4e0dc8e36824304841c943eb807a28f21f4c2b51d310f760d78e4c85f70b9417d43cd8be619fa1e5c427117901460288abe8787118c385435b86b603241d143c18a8e097a1c8c4330d560e421dfc14908090ee603181a48727074c138438f85b2375c38e438d871a34541278c78871b08f411d8cac80e73b24039438b9cae08ba1c4c1b3025d0e1e206843086ef1df43bf845c86e306b40db81b310790c3636886bc861713cc22e430981760ecc7428dee85fb02f41d884eb07210be62758b26858b06bc0b342638bd63a22130c38513750566213840d1381041620588dc810f147c29e40838936098c58483df00a2090c0ec8b1a80ab3a24360871880a3126c02a804b0012294c1eb8abb08ca014417381df01062b1c28583e1156600f417f86810dca0bf41628ac08107126c1318055957a01441858ab3007a118c17f868b0c321a0435c868d06122aec13080fd141e109c21483e700aa020c55b835f1bb601ec6d48a5281071074213842907e20f244e483cd136e1104289835311aa273404381b50bd60e3202ac05106162acc01e846305fe1a1437f868b0c32189434086b90d1a0c2455d8261141e10741868055156e)) (q (ReplayFast.packedGroup 6 0x81e10387028d071aec440890a88e711cc2734639950a0712224c44909cd1846238840481e70104079460185a2044c31c45bf817a27d22dbc3270751147610781788a2f13b42f78a15076627ca286c7e90fca00a2230c7790eee00a21e8c2850506236a1c2c1b31cc90c8e25e836284fb0704108426188e2119469540e781ce098411c8b3284c309840ff820b041a2b3452d8b6b155e195c320858c84c3039c16a826114b608e459981ff041a2b345b5846b0b1a192432286170dfe09f41648587014909f60ff8acd006a055475b42618402082c13040e781ce2bca130cde11665078e2358a350b19077e24284a082af06cc0db8848826719dc38d86c30c520a240dd81510bd6170c08a8a1904c604cc230804f1439029625784d48107055c01d8465010602940ef8bb10a02083c5e941df94620cc45b1415794622d8c1918b83010628c45b1827d173a0ccc5d8842902ae0c04130415794622d8c1808a3116c6020c1998bb104fa2e741c28429110a26e2052c08314622d8c13e8b9d03be128437786f50bf2192c0e28351000229041928b830daa0e141988bb0810702945208a6b02ae2d8c1928b8301062e740f18bd30b1a190c2fe833b00760fec19a8bb083c7109c21485be8107055c5b1808308de0f7c5ea408394d602040528a4102ae2d8c01a81c503c6020c1278bd483c70f8454d40838c920c945c182e70a3a145c301805703c6020a0abca6b006a11c475140a594d600d42db8bd508de14340528b9d038a1924328815705fe2d8a0abc035038a192430b864111562b7c213842902ae0d741e884a9178237a41758bb10dca0ccc0ef803a82af22ac56f83670aaa03545d840a58b6e2f542378a6b01020ba40ab8035038a28c4320864916c617dc30b85170012029406a8333176116de0ab85b68b7f0db445841578852013402781568b6f29ac2df8b9d11562b7c03f8a3116c60f645e082eb0b6d16fe53582e9010228c45b185b78b6e145c28e45b7806a180c2ff86490c2a0d4405280d517620ccc01d41e383c62af228ec3e51535145e07180e10a2d1436286850b0a2f2c145d98bc0896b179c14287170cee184433a441586de2a4a1dac46506a2394c52b4151942a373447a414d82a205320c1c423083e10940c189de869f11dc27341838842107c21189f1076a108420f842313e2060c1d583d5069d10261ab837a876f054c2c282a2829b053401443b586ae270a1a7c4010806173c73641eb82a610220c1c423083e07ac47589f70846107c4d285bf030616dc1448516840f192c2c641eb83d60c841da41eb83d6081c1a78a76876b07ac103834f0a02109420f83b7169228cc25a83b4876f081c28081eb084a107c1e9869115190d3e230851c840f081c537820f03d61184210841f069e0bdc34086870bf21b4c51983b71702298420a816314c50ede0f5846105ee1a0c3598601065e0eda300c41f03d6118417b86870da6108420985950c02083452c460188c2287c06a832f041a28a21a7c1eb040e108420f8a5d16c22a5c516834f0d621adc35c86d3078e10545438b5a840f2944300837906da081a1dbca69069e28fa103c20703d50d3e212841f076d081e210841f07c20f4c10386bd078e299c5df8b97152a0d3c0af869f0da61052103c421083e1a7436886b514d22994527841506aa058452a820714b11ad6368869d0842107c1a78b9b147a2a3a300c1eb0842107c3008a7117a20f841e98aa1178a057c52283c68c0307ac35a869f0c022a4235aca5106de2e8c1aa8a4c8d2317e435c8a33078e2dea25ac6b50d210ede06a83b686ab10942108089096a0d5254bc24503ca2c6251dc34d147628da549c04501712a461e383d317892a3635883b49517092c59a4a85895e389253bc1eb16c229dc5428b6c950f057c1eb8a86950b092c1068b3494ef109420f8501076a1adc3698a368a3b147453b4a6f875629bc528837b06ae294a53bc425083e14041da42e5946617e41724a6f8842108c20f89f094c7083459c4a53884a108c20f89de94a3108c20f89c2869f1094210834e949b08045734a1f884a107c1db851d8a3a0bda01fc03f143d0f1e285842108460f1a186c4210846142c51b830d078d28de210841f1509288e1278a86942f035448741eb83d62cbc50b8243154907ae51181ea869b109421084ad069907ae0f38bdd03d6292c212841f076a0edc2808a369447079c5ee86b10bf228cc5c88a2306422dca519c42508463b020f5ca3303d62f72519c42514462dcc50b8aa508460c945c88483061e1a5c32584650269288e56184250846107c34086830bf21acc1db8a3317ba0cb41a18a22946710942118a4d14960cbc5194a4d942e2a9406a824914e6082c5a2434f81020d3a522c30d082928f60af841494771a343674a3797c203541078a7294673b045c840f381e600a2515c5f91d65288e5258b911443013c1884a179462285a50fc08f0171285e1f08b7293cb195c04281f7027e17da487c02b00e9209634b864b06a11a4e06389e48ba706ec2e9457f8a2a0e922b0c0991591149672b822a8a43149429085dc835306a40d588408a3b1ad434245138a3a146c2ee44fd836e17b441282e0879f15fc1e743f38576243a005c5f303760b8433b871b0a8a158433d86df086a045450b82890a8a17cc0dd841f059a0eb427e800b05c2) (q (ReplayFast.packedGroup 6 0xa9c16985350bc2060c31286ea8a6b0a9c05d82e10cf60b4c3c38113031a107c41542af854e0b4c2e084ed0eca1e1c05d81130319062625982a7031213b43b2829f9032216441941898386070409b829f0312061c33a87150ce618c425985e70c12079c0f282a705a6086410b86eb09160abc2a7854505721f841488c051cfa28942f3802f038a0ae423585350b350abe3398631030e0a9c10b81c3038204dc14f875d0fb220642f082af0522301467d80d50a0231041078cfc8bc319e4384867b0c3e0a9c0e088ef0af60fd2259c2a7038607043aa87f909da178c2f08637026e0a7c3e8813b0f3212cc10884c70fea0ecc6e246378bc21fe42f182a709da1d5405d863505a61fb43fe87730846151408a87308c6b15942b4856b0cbd189633986310cf60b4c05d81b70e3a09740c644b3816e1f9214bc29709660a6230ec2a7038606fc0e0821d19aa32d467d8297180a07cc0e48351005e2794320460988b6070c22686368c0b060c59e45fb922217863fa81b50ee517660e181bf03820a8414f85cd0c0916e626382108af7131c04e8210896707cc304429386020dfa12dc2d1038606fc0e08cf719c2330c14882598526096412d873087e70fcc3b1446187660ec44084393872638041f9c3ad0eb50fa62088e00858b06dc47a42b59ab208f467c42a7858a0a9c15a879513da1eca15ac46105690b760e181c1058615f215ac7b50f5e0adc0d687bf0be215ec16e86770c521f4c3b742a7858a1ebc3e284b30f2a0fcc33d86730c6619ac2dc87b902a61eb416483e9054e0ad43dd42a781fa08fc15345b98f5e0fcc33a87150576103c2b48dfb0f8112ce259857b8f5e0a0c3b744b3896619ec36f87af0f7e17c43a78a110f7512ce3e287af079a1eb415788df0f7d0b16162845b089a14f21f9c7af13d21dba1e6c1c303820b042bd42c5879a0fcc3ca87bb058a1dba230c1030edd116623580a487e70b1c3d9827d89ca02dc13e43cd8f5e070c0e082a90afa0aac3d642c58f5e0a0c08183cd0cee18a43e987b4854f070c34f415382a60a9a15ac2bb082206bc15a83f3058a1eb43dc8137054d115e0478e3288a70ae4494444b989a35440af8c92886306bc0d681ab10f90a9e0e181c10b0a0a9a1c3c1ad03561d5216cc37105b10dde2f988ec85db13b417642f1817a0ebc39b863485df173c2d642ed838e0862171c5e50861093610088a283d717342d6414983621892055c5fb00ed009e0d988f4802f07ac00b882f0ed21f0c0138a151069009e00b8769105e02ac01382a905c6187441a40ab802e20bc00b876901560ecc41a40ab8d82128a013c01705561f8a011c1b50965005e011801708b2112c22b82ed08a60bbc1bb881b004e02ac1a2849b0f6e145c3af40ab903606d42f583ab09de1b7445f8709100e0eac17682f107761d7c40780bd01b6141404e8e48804f0cfc00b80ab100e0bb417884e506f5008e00b8816803f17ac1c340178156052412687850d82005c011801f03d5008e3c483b30e95007e0dd84950a5a27b200bc149004e007c011801708c1157610784f187c605ea217c2c705e7083c0bd424d8292009c176801705e6042c3b683e70a5a151436081eb0bda17620a4c115050e15140f585ed0366052471382870c521c6c097824d0ab905260d985ed050e0bb417982dd031619dc07e871b0ef61572055c0ab10761e4c143875708b2112c29e82ed05e607ac2f681b311ca0f9a055c7710d8202ac3c687850f6213ec38f86df0e32178416982ef05e2107c2dc876d02921e042b4840b0dd610bc27484f107561c2a055c1eb0d421b0422c844b0a7a0ae436c80ab0f551b664f486770e36179c2988e890db11a8622c844b0a7a1a823b8c7710f8502ae0a48829105e102c05547718ee207aa36cc2b90bc20bb4178862f0d4206cc36c84b5098e236c40347718bc21dc431785450f6d1a8601382ed002e0bcc0aa86a08fa704541c447b188b2112c22b84530a8a0dda3d0c5d507511e6e0dc87368ef714b41f342b5856a380a3abc11510411b662a287a08b33166436c470b87421dea370c5f10a0d1a6634c8a748af7051c14f450d805e11ac509446988d21c2a246c48d112507ae3fb81eb100615ec3f986e1013a1fec3d88757004e007c01180170612103428680b70f351b8637081eb100613943f444338372036a0f5c7ff08661fdc0f5879b08161f4a3ffc7f70eae0ecc3fd47ef813a036a219c7ef098e1fdc2f287b10dc2027421987568fdf1fbc3fd4433817606e474284328fdf1fdc0f5879b02921fcc20587b109da1d5c0dc83b3133d07ae3fb890b0ffe17843f787b105a60bc4179841f035e104421886d70dbe1bdc75481ea92171ec427687fa8dc30bb4178837f0fd11ac6358869e8af70bc4179857a8d4f38ac35386e08fdf15143f747d382921fca0f5c7d30ad207ac3f948eb832e06440bb48e581fa286a46dc0b706fd05260a48e708f230ffc7208b528ef31e4407c80f709ad1dde69c82411aa91c5e6978243194502560a780948c4706bc2068622897312e425d85dc8deb138c26e845c888f111c4c846d5857a260a361c3af11c91aae3558a148d6f06bc20684328d6b29fc55743c5809e0bac2fc85f7078a3aca359c093072e0d7a358c23d0496093c63a469f8d3e08ec1248cfe8d3f326c11c8c7a8d3b0ab470f469189aa) (ReplayFast.packedGroup 6 0x106a04fc09f05ba20c204fc3f30bc6054c14682a709da01cc15482d3070e027c3ad87610eaa1094063813d0ad2103c2cf827b0d4e132c33d86730ce21ab431886eb1afa26d45a984890141027e0a9815503a60a3404f87f48143143c23f409f854e02ec2f184ed00e60aa45068ea71406132404f80a10cf619cc319861f0d5a18c408082df1be608640268df70cb6180c17382fd0e8511f603982a90fa2054c16e87f1100204f42f2859d049e188a230c0730552234222ec2c700e50fce4158073055223443fc43b988c20fca033c0670771017602e8363098216ba221c6e30cfa283a203c0cb00510ab620382ac88630ecc0dc873880ef037406d804f0056020403b8b47015110ae163817a883712dc2464415891e124a1e4c285114e3aaa00bc0170de90c2e00b872c81e7005c079414d802e05320a1c01702850b4600b8e3c8033005c00c42af802e0c2a156c01709bd09f600b8e6680cb005c032425d802e15da12dc0170b65047e00b811e8053005c0144259802e117212bc59109a503064de89790181095616387a48443135c1644215836e0b82109c4ed0dc105460dd8150822f17b408b410d88b604320d7c5f30e69055e0dd8156835b023c20a41898be6278a0c1c18316a9061e0c18bae8303060c57f416583062b62096c183177104760c18ba88237060c5dd4117851204b2086c551088503862f3862e81b30b4423e40c38556220205fc0cb0e2102ae143850280e701cc3ac80730156202c0db8073017e0a9c2768e1d0bc20ecc404407380e609f40c440bf81560aac05581c3038206242be82a70ea61f7c3ee81b709da0ecc2f088f5050a1f82055c7f90eaa1fd40dc82a709da02ec0e083b3142a234c36e84c7117e1fbc1084073815601cc15b8073038607040c4857d05561e5a055c79900e6070c0e081890afa0ac43e84073821a02ac03987c70be6062415381c10f9a1f242728211013a1d441d9841a80e702ac08d8221038607040c4857d00e61e5c08b87d1038607040c4857d054e02fc10987df0be6070c0e081890afa1f542728211013a05943a940bf838607040c4857d054e275c06c867b0faa061c05d80c3017e18cc0704117838607040c4857d054e13b43ef4073838606fc039821d196903664eb8dd7043101ce11082a703e207cc055811b083e06242c382d30386085410981cb01b204742f989d70ce601cc156813b052a139439e86eb19fa152c2358db280e7275c33d81c3054e072408d841f03120b4c0c68113022e095c674807309ca083c62081e703ca00d467d8c0506a219043a085f680e7070c67e846b0382084404e85f303ca3014039850d02cb0ecc718411d83860a9c0e5811b083e07040c4857d0b0e0b4c39f879905321d543fc85ef0766096c3f284e5042233f404e836b06ea11ac2bc863b01b633d467985b11b66103408e811704ba187c478852d0ade0f2428c40d9854e084c10a841f05a60a4406c8258823706ec0d7879881b317cc2f787f8815704343e58221054e070c0e081890afa1f740f887a5030204ec3a282a705a61fd43b1843110561a7405d8ea70cf6060c319861f031a059406c81130236045c01680aa830306240e0809d04221394404410d83021fd43d288090386205421181ad038206242be87dd02760a9c27287630176043433d8a030bda20b2086c189054e0b4c0e181bf031a043412a4181838607040c4857d030204dc14c82ad09ca084404e89d70cf6187c15787970e9a05041ff87a30e461e7a157c137038607040c4857d027604f43a987db07fe1c8c3eb42ad838607040c4857d0faa04ec3ce42998fa204ec3cc4181854e0a6405d8755054e0a6405d874d054e088414c89d70cf618cc10980bf018602ec0c080e1054e02ec3ac40e1837e070c65a81890b0e07042728211198a0274257846b02ca1cec26a80e100721bfc2ff429983120a6427284c70fca1e74153880b08560ecc3ac4299883e070c0df8189054e0b4c72e85b104e609b4296810d04ea17ec30386730e32275c3f682630ff9095672e827284430abc11087f50f4a0a9c3b1882b1be6375c34e4221855e0a9c0e082210eaa1e643fc80bb035617bc6f983b30cc218c430f870701b615ec7564221854e07040dd82210e9a1e9c05d84ed1be60ecc33086310c3e1c1c06d857b11dd08860c482a7038606fc0e082ad027632c466a89d70ce618c433582990b7615cc2b782170176030c05f873b0442336c3ac825509ca1d4472e826c855f070c0e081890afa0a9c3cb87dd0fa206bc3a980bb0fbe13b46f983b30cc2178436f861f13ae37bc0b180da844307040e18cd5037e32c40f381e519c630042428465005e18f437386030c9e088473e429f860210220e9c29f0822074a14fc7a308161e920e9c40f10450626153860904ea062440088370ed613b42f881b705c217841d98830831312cc48884b30bce182413a81c303820b840c485650b7615ac15087df0ea617841d987dc831312cc2f3860904ea0b8433982a703120abc0e9829f09da09d417082a7017619cc33d82d3038606fc2f0818307661bac0c6853f021a09cc3e541d3854e1d943a884ed0bb21d743a981d30ecd0abe25985e70c1209d417081890cf60abc29a87490e7619cc335867b0c6612cc30481e703ca0ae430e875302a60f343b0874d081e39e229ac2e10ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x6841f1817701b2027c080813f001906862138429138226dc4e583ad035504160a98137032a0674213842902162d340bb80fd020a06d408a81a1025e18a436d8df5110a16aa0d0c427026e0414141814482a70aa409b842702a606444d5813701b2109c14281010945054e1548137084e10a41638145169a054c0dd8545050a0f2425189bf075a37d209bc5d1032a06740d08987037e04dc160824d02f106fe2e885cb033a0b0c74b82030b5d06864a8888b051a070421389c9085226e40d085d713a20ef41d88bab07e22e54349835d06be071c22a8021045e06fc58041c1932a2ecc0e4898713860b340e082ab13a615142f681cb0ce60b6a0e5c427139215d421489b9083a1bac27589d0839317440ce82a305860b0409b41c193a606842eb827504fe09bc4bd41bf84e61bf20d5c52d027e27320c8c6f91225062e5d688a8830b0f444cc828711850566448840b1111054e74789da828b264c205899a804704540114105820a235209fc1b5050e125209bc4270257042c4ea89c9081e248a085c10b1252102c490410b881a10444e740538216014c553410b849e08ec5894101875a249420689ca81b3109c21489b71372103448e409f82b2247a044c0b702f5021614388bc80ef0ecc4684025849e31ca00ac077004a005404f807305520a9c16988330f9e13b404280890fc2054c41384210ffa0b742f888df107219cc31284d88113021403b80150f9e009404f821d054e02ec3fe81b701b22072042c015106601dc012809f0112021207fc6131d6d021615384ed0f9e1d1c03982a904161ff414588df1d0e0e3c33b81cb0392199c04287e102a60f34413813d0f5102160428185054e070c10e813f03e6097c6788c3f0a9611bc01a873280ef009400a82a7013e02ec03b838300e60aa416981c3037e082c07f88330e8e20743fe84ed084606dc2f888df1d0e0e3c33b867b0ce607c40f986290cc604040c68137052204ec09f82950f521bac29f848b0a9209cc3c5819102ea03f4128812b08de00bc73d4101903a04543c540ff80e60aa415387e110661ff40a983cd05ba237c74388270f5220e433d840f027a15a43388144804b00543c582830ff9005600a8285050e1dca00ac09f002a0092054c3510c82193453682530515009601287f909fa2062012c02509fa0402012c7f50bf604041d98494802b01cc054820b03ce079404f8089038614c400a8353071a35fc2ab85330a5e01cc01282c3058e03fc3fc87871032045c3d340ff893a040407f877302a21e0a07fc06f01fd04063f68151102903fe0d882a701760b4c211811501fe0a643cc81030b1d03fe0d8807305520a9c2da8e8703161cf43cb81f103e603fc39940258a62200440f88370f1e002c418401580e60aa4012801501fa042c1638801103e20dc3c781b70be2038608a818a815303842998531011202a403981c3041a082c11e8cef020230fa070c0890152027c03b838300e6070c0df8cf1197e08341058d43189212bc2c686410c8a195c326868d0dfe2abc53a821d1a6a123469983951a72035421d8c0f03d23502054c1c30382334c11e8cde813f1d9c3aa80730e921d742a2811701c2074c3a6408980e6116c226853d058e14b40448759101a027c40487e503ea2012050c3bb053d027e0dc81ab0f49022603b83bb1c5201ca03bc09f011201dc40983af1055027e3b28089877201de03982a907e601dc05486ab11a20fcc04480a90fd601dc0dc82a709da377c17e809f11a60a9c050834906960ba405d82071bde10c418482f90dae00ac027845f09061b2426a8db30df615b44f283c507f9081e15380a1037210341fb83f9040e0ffc45f86dd0b55081e17481b9054e02ec2f7841f09da01cc15482d30a2e16ac178845f0dae00ac02786310cd61bac35a8297043102861a581b9017617bc2768df30f22198431886df0c3e1c1c35b80dd1d5a141c015845f1c89027e05483f301121fac6ef8077054e17bc27680a10cc21c346f98ead0a0e117c04f40a98eaa02243b5875b00ee0a9c1f984ed00e60aa41c989d70376260433d86730cf21ab431887091cb22d4c109845f08ba1d34206809f9d7e1a3435f408980ee01cc154808911a21d52044c3f300ee0a9c27681b9013e234c3f582a701760224208843109da0f7436b86310432013433581b90bde1b7c265841f00e60aa4169839105ce18d437b847d02760a5a044c2a709da02ec2f787eb0152388c15380bb09da06e40548661043237cc26484cb0bde107c04486af0c42037406d804d0e7e081a044c2a7017613b40548661043237cc26484cb0bde107c1698ddf05fa0ba4044805704aa081c1ff83090c36102c2c586eb1cd6152c2a4841a84ab06e42f782f0840f19b403982a9054e0b4c01586b51d6e15ac30986f713ca0a5a054c4c903721b7c30f86ad1d2a037406d802b1bbe020447040a18dbe285204fc46100ef0a9c1f984ed00e60aa4169809f0ec602ec10388110e8a1fd441884250be2283475381b71406132433d86730c3e1ab431882df1bbe0bf46f9821900ee00ac0268081014202a40c689e50c25081e04f825500e5074e163876a813f027c3b141138a8a0a1c27d409f854e02ec1f984ed00e60aa404f85870fea246c2f88a0d1d4e280c22f86730c6237cc080c2070149027e04f8155059201ca050c113022a) (ReplayFast.packedGroup 6 0x91c1f380f90d61091e10681eb03ce0eac27281e500e6083c263827501fa0f5c14582d703b20ef419382470bbe17142e48499061614ac13280bf0a7a36240848067034e152c1bb88d71386142c070454b932e251423e89948a93268c01188c88a170aac1bb850a813f21f44a489a512fe232c4d382d30176045404f450b9286142c4c6453d84ea1a8c1588537946214ba29ac6f10d0114be6608d4901523042293ca3118950ac633f82df06ee234c2768941056224020f5c5c703d51496155898686e30dc4387436186c222c209fc13f06151486679823d1a99147629388a2848f01cc27082468a0728c46a48503189514665188d44823f047c13942478b5a173c123415d82ba3172289c47108de11946b745078a0e26bc46989b28a0f0ddc283450f94623532286ca311a8d0efe6d283be8a1713b438745078e1e2822224c17b1bfa017a15ac4490569140e518838f182203546a244fd8472092c27dca311a11109e157842689ef14e42d081c1061512f60be86b08893092c11c8d12879b0e2c42e83b11255025e25e8096829b12f41cb814c8427112410942bd87f20f3415e838a89e7253414388b28537363c0bc8d890535137e00d80cd05d1115e1b5845689b3266c1bb89d489af16246a185951a790b8e2f2859905c5133e389888310a9026e0cf809a8973133c25c88ca899f0a1c14189ac899726544e989d502ae0f22260c995125e274a25cc28511f10026083816b001200a225bc0b71c3512d620789fe8027004c31542d1816602b416844b3981e093c5f8449d99d608f4697449583f6096210ec46b043a0712249c2e9045912465188d18891f0944138448b84a209b2244c24b1a3511fe207889a88fb13b4469446185d208ba22ec2af0741116e47a82e10782281a229c8c713350ede15582b913150a4614881ff076d113645783228893092c3bf441b8836232a1fcc3f9089222841d889ea88930eb41d98896888b08f46834095812a00a2221cd6b047a340a0e8c5f903a110ee27684eb120510c612582391a1110a6214899b057a244a214c2b708a5109e2d285a104bd107618c835904b1106e41f83af118910560e483b30d850ffe2228e0c87fb08bc27b81a087f3229450483af13dd0ba607a82e887ef321c11d8cec85471bb428f80f701ea0a8c115439187222b0a1eec4f703290e561ee839487e712346b943f1946233221eec885111a0ebc4dd41c990960724421409187460e840c9819f01210f3617883b3075a1c4c43d43c5908223641d988d684bf0b5c12f43b99aa2316c0ae8ca6872b222c4dc83b113a10e4e2ea85cf0a560aba1c8cdb703a10e3e2328002871724b442f83af12690e1e15783a686bf24944cb89d10c1627621aec25105a10d2e22a844886930ec46ef4315802a00a209fc1c7027d0c26124824b19150bde634823b196d0a6614c8ea085e30bc415c82f685f328c469342f7857a245a178c939056e26ba13ec27d135d0b4631382d0829b053404142e981ee020a16fc2df056e0ac44bf42df922e0aac48640c381861b520dac1b511850b760d982db857212d2166c5cf0b5d0a9e08a8e3e854b0044191413f800a04fa04dc1970136047a0a5c2a50296081c150414d829a025a151c2d501050a7e1ef8344853701ac0a1429984860914655429784a209ca0cec1950339046608c8411081624c214ac4110ee90a462c2853684ff065473f427d8a6226b213dc0210199097e128810484bb03b40a9425b8976160412c4255836a20fa0cec19d07cd09462a9855104b106460c88994849b133c379424789320972094cc6f025233720bbc199032605da11fcd23049e31f2109c2131aa908de232846b18c1087e04d8028843b36f412b42199d3614520bfc4ad02fd084e1278c92840f062c11641f581f2388458b4097812e0d8a0f9c44309dd07c614d80f883a70e5470341cb833237646c584f3074d07261d6884880cf020c0a181aa8013002403341c1801210520dfc0090a4906ae0048d9c834b002425c41a180120e2a0cec0090a41065600485128317002472b4153801209f202dc00900b504fe004849080cb002403241378012096a076c00901d9041600485dc81070694004c0090105002e144800a810f190c2fe8ec6809704f431140418a16087a01dc00f0e55003602080de801300ec1f1800d001100ee01d800d009500ee01d810514622c6a025c2430095014e0e381ec801b041400640518d1a1ae418a400d946200341f18b750076091458d400d807600341f38bb300a22a04553823714f901465d9803b00a22cc411f8af080a32ecc1238235162500360068a890076090c58d400d80a211d401d800d08e20bdc34286ff026e090c11d8af1010e161c2d48b2b014a014c565413788ea00ec0068a81046629f404385870b522a8c0528a7900a722ac19e837a80a300ec0288a8104822a0a028c24304922c5201dc1d903ce014401d800d0602079451880a9145d002600480fd020a0f9c5d98052801300ec2328009026e012c1058ea507c22cda09bc04b07c2092c7528b7480130024082c301001900260828b7514be093c0044105961200ea080c86110b6102c42e40e18366038206cc1bb0a8a0f2204fc1410b1d00360068427026e062c08285d102a6172c2d78195033a1472006c13702a604142e885cb0b5a14b42138195033a)) (q (ReplayFast.packedGroup 6 0x841ad83fd04d903de116822b01ee37fa029c06d00a5019e0ed81dd0b25011e0a5804680cb071c0028064808f019c1a5814f1b06017c02382031146051c2e688af041e09e40c284c7028905e65188d2e828b05e444780611bea091c1d9814511220364443424793aa121c4ca417981fa363c030817904e2069c0e382470dd209a422684870a6226945b888ca84d30ddc0a2424792aa091c134847d113d09a612384ed085a178c2834247940e0ddc4d8423f848a35620a7c2f3008d027e1238309047d019e0a5826907c2011c0a78185111e138426d80150406083c70b8e6904a2048473482d71b0603e41e580fd002a04246c48d8f013e069c033409f813e12420a7c14f008e09f610783e1085509a62178046829f02fc6c180470406385c217805f0a4639a4090833f067a07b4134814e817f02fc1228776829f080c70b8e6905ae083c26380150212362403381a7030a152c2858490817f12243bb4047829602fc0238185085208fa023c14b017e0a946c18015008e131c26d84e10216088c0c2814f047d042e1288259055e12940ea8319093102fe0a58d8307c202fc1a5805f040622bc214850d021612e424840bf808e052c6c1800d03d60f8400a84c70616088c0c28097829e1242030cd871a39011e0a5820304ee011c11f82a505360eac29588af017e11e419b832104fa37fc04b833900c207b214dc14b0406011c14c8331017d011e6c18277007639a406f829b04f200344578d850022011c0cc832303da0ac41d58395065a0e8a158c33d05f10a961de839505310a6e13c89731bfe0d2a123c2430482091464d41eb894a07540f64069868a01a40f641a593ce0a2a0a5c02b060207ac2fa8203041a00ac23c877d09ce0d2c123814b0d620694115424787c200aa0a5c4bb05aa36440a581a585ae099c0d241eb841a091c0f581e703b2136c2728015005611e419883210932096414d8395074e0e840cc80c91ba20d8a14dc20d00560f841988212813f0a6c292809e85370a6c14ec72710f10a6e1558e15130a23040998874813f027c21089a684ff2f941278bec817305dc05c406187420e8c030866480ab151408a805507dd06ae0d5844a84fb00541a58ebb08ba0e5212fc29d0591096e16a8228826f04dc43f421f993e08ec68241f581aa15520e4cc25047a301a004c16f001107066c48d8f00d5062e111818a812314540484137826e21f2031c063019906ae0b08163185d067625a8a0a831f02b40598028831728e408f41678b6e0ef20a7c52b056105363448e7e81871a0c35d80c2826f0eb41d9887a815f02bc01440bf897a0f9a04ac3b1133902260e488e3076223da03dc3b3023100ae106807303ca0254145802b09c6137412881e7068a053c2fa82d7041e0df403d83ff04fe0e6c09b407b841e00ac04a837d041a01cc0f2828b09c6137412881e7068a07640a785f505ae080c263827500f602fc0448d8f020e03f41eb8273077e053400b841d089207040d38565112a0f041fc82db0a62132c20d8b7105c6102c4d1414d85ae1b340c5839b07f902fe1be83450bea0b5c0398127083a0e6c05f819c824f0fe444a82bd0a62143a05fc03b05ae114418e839b03160bba03dc3f1146235940548c20805702540f281e703b2053c1458253040608341078275069639fc1a28073098e00ac0aa817b0212041c213888f0a2601ec014831b07f21a2c0ab82da80570d2c73f84c706be223c29988af078210a428685270a1e13f428188ad021609f40158126812b02541dd814f0bea0a2c16b80bf07ba39fa05fc20f0406083403981e503b202541b4828b09ba138c128814d064e0eec0f383ab1d2602fc6c78d8905360424083806b031e087a05fc0fd029e131c13a86a3035613a42e78507080202fc265837105b6281a05fc18906ee02fc469854902ce26c20d5c20d00e609440a785f503ca131c12f849904b614f20a6c3d703ea012404d8272817f0ddc48c843b11a50256107820d03ca053c1de834b03b201cc73f828b05ae0254024817b07ce06f4358826503ea02fc0a64095841e083410181e5029e079c1de828b05ae0d2c0ec83ab00e6131c13a81ab04ca017c07880bf115e025415281a7080d132e465827d135a26941e08b70889b141c4b584ed1411101e26c854b06ee0b6c4e9409580e60d7c6c4810901290d7e351835f0a9611342de837083570ef414582d7064e0eac03984c704ea101c1cb81ab1b1e0a6c13981a70a7e11362a58377099506ae26381bd03560044226853c880f14dc2148d8f1b121e8413943a98192101a14dc29b021205ea0a7c3a90b4a053c0f2820d00e60a2c16b81e709ee0d121d4c1e703b2053c27281e504060834107827505160ea41ca84278a3228c41258d6887530b5c1298345048e139403984c706320c6c18583a9084e223c29981551b12158c1d2832300f6144e28183eb0a260714518824b0c923b0c62a45338a560fac27e452b85be19fc1d9885310f113f62878533038a28c43208d4919821bc4608442780e614641588d8f1b1210ac0848067034e142c2a542b18d460ac21d4c2230af9053e26d84e509c20834039814f0a720ef4213828a85df13f429542478b920bba0a7c4e509c2080c1068247115e15f474b8199029e0c8c03983bd064e0a2c1d48223055d0a96152814c8a5728c42904247841a) (q (ReplayFast.packedGroup 6 0x6aa03ac149195e03bc0278ca500ea080c6384075995a0d44324861700ea30cc18f8de9195503be6568075186613d406a80ee829332b403a8c3306a2190c2fe80eb01df0cc46554075995a01d4105809e80eb076403a4087809e00bc11f81c50e4a0ed404381b10c8217a45b88a2a81d7119428080ef03c5034e5188ca280eb31ac06980750662328a03ac485009a00bc56986410c9a073c32185fd0c92183c2328df900ea077c17a85e90291034e6558c6b009a03ac0698c3281d732ac6358485041e32bc07582ca824b08cc00041238332064c0ba411982321c12090c41108fd039626b8d231a3a164469040d78796269a067c035163902f609089dc812f171c133809680fb054442b4059813a397a000c07d197202f468780cf1a2a0004604804d00b23114069c0d509e9016605e8d0f019e345403e8cb9090a0004604820f06a2345c32185fd059500060698035188a00041078d168003034c01a8c45007231ec01e8d090002005403e8cb9019e34542428465017a343c587850109421bbc2fc83251a16035c1898d0d0706023c1b781ad00b2072c0b7825c81a7033c68a807d1972121423280e5017a343c0678d150a02345c0f2820d1b05033e27d83e118f6079c1218cf0817b02f43248651019e2b0c68440cf819e0c7c68540cf819e0f8463d40cf80fa32e405e86410c9a12341998d150c92183c19a8c09076a0aac04381230bd2151c2408280817b02f468a8333144e342205eca2706a2342419a8c0880fb01f40ed8c0880fb0b8c0ee8d1516222c3405e807d1a1601a40e98d1680fb0d4432085f9005e11941738483009e156c1da82ab14f63acc06980cf0bd213ac2a2811500fa1c3437b850509561b942b381aa80fb1b140c6807d07d902f60ec82e303ba3454622820f1a2e1404687820119b212bc1a886410bf200bc5888b0d19e20c9c68582e7009e156c1558a7b13ca06c405e81250c750b8e0ee8d1503b2076c60483510c92190c32885fd05c631141058d82810f1194043835085571194027823e83a7381c1c182ab01aa074c68742ab83ba34541a886490ca2156c1558d0a85c7077468a846505563b1c68542ab83ba3454232832105550b8630b8db883a7074c18f8d0d1a121a6423442ab880a342213dc82514f5003616a806904fa00345188d2c801b0b8413d800d05aa09f45188d2b058e34642c380b705c6265c155829b13110b8e22f85011a4e080419f8cdd181a02946de835085c301a46e742d5857a02dc0c242cd89e60a1414188ba857b0b1c034827b0b610ac61688d8f04e109f613e83df1b9d0abe1558dc88537080470b400d858e00342d8829b04f50a9674389508537079c14d40db81b610cc09b429b858e003472e81dd05a202dc296827709360cdc19e82f90d9606d60da88b5052b0a744ca415782ae0b8213dc3e3085509be13b8b22801b0b1c006401980320a2a136c9a905fd09a601a8ec50831096e75b8e5b01490956663823d196904a60948c0282fb05f474d8e7680830bac02041338266283a0fbc4af03ed06d60da89950366235a0dac1bb0369039e51880e684a328c4694424d8b920b32123c347069106fe0828267037d08fe0178eca80b30164066414583320512110c3e106fd081e1f0834483d70ddc29241c99462072200ec199003a15fa0d5c46b0d2106a622f8501049a0fea0cec4711ae1056e2808d4a82b33a6c110414d9af208f4688414b984e093c5fd409b82ae026a09bc157026e06c443e4145833e03ec1d4413f876e114a09bc1570136232a090c2950d8d03de0d4862d124502be2188520812b04dc29483b30129026e0dc8254812f096c1034079845e09ec2884069841a0032033c33106420e8a030c159111501260308241047d0036006802b80560f7c0a5400d801a0f7c024833f00f20cbc0ed819d001a11dc1078203098e00541ea80670a72139426d806901ee0484085836080d300542be848b04ee025a033c4770406111c73f814d0bea01a41a74049802a0034057819d041e0f8c024806703da0cb4252809b0a720c2a04dc4770406111c73f85f5029a11cc034c14504ee1242033c477041e080c0e381dd027e019c002834500d21c842238e7f0bea0654128826f0736026a057c00d015e071c0028015027e111c73f85f502b60d3a09fc5390b42169409f414d829a030a0cec55d0019056e1dd83dc829f39a404f405d811e01720a3c4a504b1011e0238937127a102c4994127813e037c6c141218136123a074c62d086902fe1c583cd076603a2057c33f122901ee008815a805304240838028808f0674208840d1409005e0d583b8801b011c180804709ca17d4107814f005600546c180f1024202bc006803b037a037c0308017017e0df4093835709220bc403d84ce802f00ac00a83bb067a19a40f6843907fa361400b81eb092502be0788203015e09e428e82288243053c0158d8301e2011c27285f5002a12e413b872905ae02bc00681eb002e088c06183fd047e0eec1e7807b017d02be26e84e304a200ac09080f109ca17d41078203048e02bc00b84a503d6075403c832f028d02be16b80f104460ff408480ae848f0b5c10183bb067e0ff40f586cd002d062e05a8048829f00ac04f414789c6137416b835d04a20514138826d00420d6c00b809b07fa12642e78a42828b0b5c1ae82510316) (ReplayFast.packedGroup 6 0x12ca003c0d508d610643928649000e0b82063c287134101f60348e5c80f301e4489892300fa249203cc913050a249a028c02f1275013e02886131d7900860108100806f30c41278c628043048444e840d1141006e12180e6800b16a401081e703ca169c16185a3000a147c1188037045e03d400d805501ae0a7c0de82cb073e01e2010c5a90a3e0b0c1178055004206f41654021806e147c161822f01ea006c01083df01ae013c2ea8271019a07740ed839f0689013e2d480550d460f7c16180c70ef214b402781850a7e09444d58497032100de0ff85a90a3e0b0c11780c70ef2015406b85a70b46070c0de82cb0d660cfc06d804f000a13141358553006e07b206dc39904b9035e1618eb8818f0f7c10581610b4e015416181bd04b9023644a828501290156163805480bb34dc1218ca880ab14ec27880b700a9016e4678a1480ab0a6c0688177013a093428f821b038614b407c82d70ef2069c13e82d5011a376c02e85df00b60eac4478387060e031c14e89a500aa232a063c88f092e1514047c9c3110e0ecc4e2405b80b60ddc0c9867b0ce6187c335808f07ea21dc157889a811f2584157894280b7023c06b887d12fe2524465814101760b3c02d81151349023e4a288790176036a046c167074a0e5428c81eb13320f044c78879128a265406380da806300c4300405b806218ea02bc0310c0d013e2d385a3020900fe65082431a5900de23a819504b100c6518803114a60eec528403180620f7c0c14031806e00c401f804f149d00c601883d3007e01a402b8421083e013c5508a9515320f1c2c88a3b0d7a2a3c36881ad02aa105a01fc3e1006300fc02b805b0062059404680f3025a023c08d806900ae115c0b9824b168503ce02d803f00620594046811b00d2015c5e8811d1736115c0b981f6811f015c23682ff0d0e1b4c340868d00d2108420f812d08262e8c2ca835516860814573408d80b600fc0188057049e01a402b8a99025a2a8202dc05700d22db45b08a3b169e00dc52e811b00b6115c0b98a8a80b7288c02b403f802a046c01b806900ae023c52e8b6d16c228b42c88a3b169e0dac01f8a230842107c0aa816b02de105c02d86cf0d1a1ae404683c701e62d6a047c181002a046c034818717a228fc0278a99007a04745cd808f08ae05ac0b7810702a5061e08d806900ae00f4096833f1491060601e8164825b11b4096416580ae11b401b806914e229a4096c26d146d0236047808d04110476479834c806f00dc08dc05700d204b40c3811b023a28dc3698701049626f411e860502ca07c40c0411b861a061a027c24f00ad00de034803706622db419e82e517b100de198805708ce109421182e706820ca401b8a2d1692013c18886970c96106201bc2e70652015c01b8ded0d0e1b4c15980371bda1a1437f86810bf2015c1738341084a108c187811b087a1a6c51f42e780ae109421182e716ce00dc1938ded170e1a0434285f90dfe0c3c21e869b17990b9e17282e7067e28b2173c3510c8217e4519832716910b961938057006e01a417382e517190b9e01b8ded0d021a1c2fc86d314660ace51b8b8084132b3c1aa8b4e83ef092c59f405780ae01a45f0405780ae2e2c5b9411b884a108c51040578236015c1998bdc80af015c08d842506a219042fc8a7b063e2e4202bca4b03ee29cc02b81cf16e5015e0fb8a73006a11ac08d833b17ba0c7c5c8805703b62b1202bc483084a108c02b81c504120c5a0fbc1f716e60cd408d41f782360cac5c8820b04022d1457584af007a11ac212842305fe110434082b30cae17e40fb800706210b16162865905f906de0db89fc85c711ac71281c4804b009403a81bf84760002012c23d0049001600281be8013001400442d7800a1182165c00505d10aae00283fc834300140d04195800a06520a9c00502a5016e002805a81db00140764105800a0412041c00501050a06034821084df28c463f42698466090c63c42678486327a12ec00507fa008426f41e388d618e2064c0c9005106a65188d4a82c30eec1c0413782c204dc64b416182c206a4649416182c22fcc1a8806919323254280846b1462323432286430dfe17f4165843d099a16440f1423f81d6394c2c641a994620cc4646416182c201a464c8a31191a325412e8c2d06de3244256823f1926099c03a859103520c94647426794620f7c646425d80d2326411f8c930a0211ac5188c8d006a071432286ff04ae078a11fc161146232340348c9906ea0d9c6168c91010232520b0ca31191a0cd45188c8d00d23264649850107be01d464a85b102c1078e1ef8074826f04dc5188c8c83a707ec0fc835c83470e141c440e7848a01d2002c0e7066e074c07385db03460b5c0028325074e07940f1826e800b00140e38eb503d9078e0e580e683a70cc407341d188c6398a0e7c471007a0714324865105f5073605b838083970c041ca41ab87520e8a0b0c59113b105760ae816102be313a0aec15d1aad06661c0837f0776130a09bc3df03ce027a040c46b0101025e2ea80968137026c09b41939c2a116a004c0430011051e2538146831b047c145417f805e00e45fb40db8372390c06d4149829217c42f389d88293265c2f1899a81a7093c6b7407581a60cdc03a40ef805e07140e686410762074203ac07506722ffa040c0810b1a05fc2568269081e)))) (q (q (ReplayFast.packedGroup 6 0x3460e78d4880a7035c0298692819b11440ea8278802f0dcc00b402588de0092027c3df009d032e08781110c0503165188038817f020c005825f04e502d64598103120102c613282a2814b27441bb899680b304b424a822e807300e4672820118a207fc6a280b11aca0164052838e80b300e4672820103fe03346b08515051a032c0588d65016a359c628858d0c8a1bfc26984ff09f201640528d4480b302d46b3803919ca0804628858d0c8e19bc320864d03fe351405882bf0482349c02c80bf03b20312065c03919ca07fc05a80cb1acd033605a8d67007233941008c510102358a05fc24103ca349a058c0191ad2079c05840b58072080c67240398072359c05a820d1a8902d601c8d6700560342052c1631ac500e601c8d4501a202d40524039807211ac1058c5101d6291a05ac0cd18a202fc05a80d18482349a05ac0b5019a31441058d4501a235a400c8d6506a2190432681d9199229b4129865504723402068c0cd18a2082c1258d44819b00bc01c846b148d032e0668d44816b02d46108c9d0072032c6b283510c82195c5578c51017e32740658d65016a30841a886450dfe1164066c5971ac5032e00c80cc816b079464e82431a4d00e601c8d690162032c05a8c5101a203c402e40d1993a00e4066c24f1ad100e6065828d08d60064068851f1aca327401c80cd1a4e08c41158cc904a60714320864d14da0292066c0cb051a03441218c9c819702d46288d01051e02fe1058d44816b0a342c686490c8a185c37f80b500fe00d47578458816b027407c40b1848a349a052c1e51841025614288e6809f00ac1f080a5049e0f8400b809501620f8403a83d30056013c1218d3a809f0f8403a802b009e090c69f404f87c2013c03a40b186f200ac058801b189102c6015824f014b006c026409587c2005c1b6802b012a093c122804c812b006c69a408d87c2033202ec0090c55016605d8215036e0164339401987c6032c19e83df00d207340f3847501960054196833d0032017428f835b06860f541ef80690316051408688cd04ee038c29c82510702377401081190402124434483b305bd0176052814680330d0c19e8069002a032c296849b012a02dc1f18019028e384c2548587011a05fc0f382e300b900660658095016e02d4058833d07be005428f851b0032043413b83e302460be204ac33d07be01a41c080ca811b023444a8095017e157c1e084be8247225405f801d02060a1c026410597ea08ec60340cb819614b424d8105036a223a082c1050195038e1c181e703ba048c51880e28247349c69883911979032e51880cb067a0cdc12183e31939038e1198d0081970cf419b81e705f1013e071804e8193032c0648122800f0c0400340c59aca33240628c2082970ec439741438bda0a140b440598c62016410b414189d617bc21b412d88aa088c0fe412586ea0112012c46b12f9000601282450001048638e8e39042d01ce10c8560803307840c6400982de05cc730807302d602b40a98009031e02dc0908019077904860b781731cc201cc0b580ad02a600240f382068033032c00c411d8906121466740ef88d636c202ac58301dd01460348054807b00f4028403380661272000c075000208d401240e99082230c46b88d900ee03a446e82b9118503a608e800d00f2236446185f1056e387c33d86df11ae0f14074411d878a230c13a837711ad046e03485b0820b0f144478289053a130200bc331008a0f84106817b00f2001c00b41018176145c50a849b0dae18c417681ec81f71534141828511f903e60f785b881eb100c20081971ce903be0fd82a081d700f401a8c5081bb28c461140db87be0f840f2809e814b0d6422e40919d1a3572045c3e1026d022629a83c280d70f9409b404182f6197403c40378b8e17342ea88a30341007620a8088801705b40b88082800f0f4c1ef8321002a0e541828303000e024400e8561074206ac22e82270725001e1908069008a0f7c1e983e106720cdc4478185000e0764035803701aa222c420888d10f2002c443403780d635fc11b8037038a190432286ff0116317c07a8c5718ba010461c408b811630f461b8c5901de36c2045c59104ae02942808c3a80d7036c13f858d0c8617f4075814a800f0134079806b000e0332035c24f1891019e2c889c6808b019c06e820b03ca01141f088ea808b03740ec8331041601cc033804507be0c841e983e10606022c035814301f203ec1458073044a0e1c0e5821281f3082c0338073031d037610580dc817308a428e822c80cf0f8410583df008a022c1988213035a019c0e5408b811602e207acd75153e35da020c483008103ce644824f1a85039e124824b00e903761ef83e1013d007674d8515003a100a06dcbfd049e30a2019c245024900b6019802d17cd035e05d80dd0d4a3962067c2bb07d1028e127804c809f00cc0af804e809b09bc0268331190501365188c7f066e0134615820f190e28c40518c7e809b01a4644804d047e321a026c04d03d22fc2026c04d000e3222026c0db190e03540ee8c67009a243c306861501aa033c06b40db88ca08fc64481f501ad028e6448c8501462fc411f8c2b0402082c6368c7d005e12bc2cb82e281470eac24d80a281af080c63640a3864a32246418c81014630ac6408c83087e321a051cc870402028c63640cd8036) (ReplayFast.packedGroup 6 0x55c0d1867b022a1b7c4e1808f035d002600783e107c600cc00480030552002c0f3827501fa081c1d5803a801703f4004820d0006002c1f183e1001e09d40f381d9002a082c1f581ff1bba08841d5834702c201b4010858703c628c42224021859202441488531008e110c0a6811d03a1005601281c8801f03c407e8009041607fc106800300160f8c1f08029002a025c0ec8021001e06f41d580df05520a2c1328037007700c407480a511a217c407089c2806f0fac0b0806d0cd202fc2c381e301ba28c466580a91ad900a6004820d00160f84010800f07561a8c1058275030a08841a38729059a014c0b0803480430cf4007401587d606740bc802114621a3c12889bd1a59003e00580090006082c1f083eb041a0f8c0ce86a3055203f46ee8185006203a403c82d90cee19ec3148633026204bc2588111038a28c432480390c1e285a005c009000608340ff820b01fa055416382c1001e079c1f183e1020e00a44b98265001600542fa82aa80530fac0e48275004a28c4008823d19ae28046214025833a28c40438d6e801f0f8c1f0800e802300940e2400f80120b040aa8003041a07fc105819d07d6003c0bc803300be14241288021146200446968c470a62096a010ca3119b9004651880c11a59003e0018729059a03ec08084b88013000c00483e31b0603c408d8069001e07740088021040200ec01b814f03f200a201bc0f100d2077401082b10bea1754253810901160682010c211017200dc168401180120f8c08d80691b0603c431583d7009208440f780111d3605f428a80f4802322b405e802102320a0c743815101ca25aa007c00907c6360c0f680cd07c203c4034847b0022049c315800f0421004600483e31b060f8403481ed01e2019410881ef07ae01241df8207012a0eac030803107a237d41bb82a4801f003c008805903ad00261f1811b07c207940158041001208440ec80fd020e042401d831503f20264110813f029200c4074850f0a1a06a40708066808300ac1f185b107c2079c23d83d700f607640f2828b040e01cc0448e9b008201540354041805603c4050822300ba113c108819900820ef2044c25300f6030c00b802f0112017c22880a0811302bc044825480e706f4145802b07c616c41eb83e1032e067c132802d056a084404a8073080604aa050c0f100b201741404095852608640cc4087810e28c46af403b838200ea019ca310065024604886e90312282a048c0950122028445089f911f606c435483488143050400e80231131025647f8a09004627ea048c8e913d6008c4f0407f8776035a038c01b01e5018e1ce8062803b03a441f807f00e220f400e8847027a213439482b70286027403488490ba60eac048838080ff00744238071107a1034424401d812a01a403f801c812b212404a884f00e220f4067883e812b03a4424883f012a1ca41bb4095818e007203fc0a101d101c64268071109e212441f80d9108901c603880e880fb0a140a84071858e02dc4f6807d1b1e0144038406d80da28c4601406d9462339c0548cb280b7067c0584003946201a419c834300fe079419f806d00b6025410582410072056c001409583ca0cfc1a1806d01f6016a03fc33f067201a41c0807e811b034c64f407f86720cfc062888f00da03a4018809b07820a24153808e80e306940064035806a0254462406f946234aa031c09300c5016e02d805703b600e469580691a5a14041308cbb03be08fc3798c470dfe08040778cdc80b70ce402bc05714620f7c6064057946202346064031928a0a544cb8879132a1f9c07484ed01760b4c0dc85ab01a211f428b805b0dae1b8c03780710c6237cc38e84af00fe00c44f280db01fd00c6018805714da032c32940db817604ec09c812081af01a425b40078756001a063c3bb018d016e1d9805b0865020e0de808281a30ecc3cd8a14819300640f64015802a032202cc01500b1031e00a82ac811700540e9406b802a0a5a027c015023d00a600a80288083005408540358506031a016c0ed00b9005e01a808b182200b400b8c1c805b022c608806b17ce013c017803508be30640208367182612b401680d1183e164426a86fb07b61a344ba8c1681a3022c60883e5005b01ac09b802d0cba00d40458c1100820d9c60984ad17ce306475e86130c321a3438189750d36305c1ec8c1e808301ac0458c1107c20102045c06b009e00bc06b86490ca218445f3406b806a0494608820f17163072027c019183e09140274035806a013c01a824501a1013e0f38c0a806b013c100802f182a013c0358203183a14045f3803518320f7c10e8c1e809f013c035ca311821013e035804f183901ae6008c15095e022c01784650a021344381864b026a01aa045cc1f049e022a06bc46506a210645f340d18032307a040c06904fa0732022c301008900be0178d1f0056356c06b808101a1035e6278a311a920494001402f805e035612181368103000c04080171ab5020600181251aae000c0178137189e05740bd807906ce02046a74091860203a2017c091005e035a048c20f1ab62e2c1f08d488007000c06d80e28007000c6ad802f809e038a001cc1b1aa6131c235800301c603ac2358c1b005e071432286ff01c6353c6ca83df0121000e62780d701aa3a2c00140eb86de0112071ca311a91035e6278d5b07c2)) (q (ReplayFast.packedGroup 5 0x834004833700e2006c198804d0532093c624823f1a81001600580050012079c0ec8003146200341248c69193e02a45fa400d800614ba005c009000a004c0268249092100160048021000a0034106801912ee000c01e81d90416071451886490c2e008c0ff801f000603a4036800b02063ada00fc021001a07fc00c81d9041628c40118003007a08344bb81c50c92185c1c0837f00da007c75b81550379008e0018c5317d202a461a401f800a0f54223851f0ab2016c0ba808302b20e5c0498364801b28c4105800d0042083400c8005000600f44bb81c50c92185c0ff80e9030a04a462382511d6e057c005400d8042083400c801f00720eec19380030192071c011800d06fe0d1c349803500ae09ec692401f8032000c01e8977038a190c2fe86450dfe008c00f84a1087a03ec2688d2c8047099c03740219462008401181e7011a02a40ec8ccd049e31a2011c00317ea093c61240219462006c0518716803f140401f401d849e06fa009c24101a9003e13483f6801b00344a48021003a0a0c00980270cf6187c00681b3120a008c00f800f0ced007e436814b0049003e05b800f003a0034009801f10da1ef438d82830366044c1e4808505b615042a1849f099218f434a8eb3058a009603f8956804700344a8400f857a003a010c01d001a007c08b895c803f00344b4400f801e25aa00ec8b7001b00340074013802625bc0068966802700744b3400f804200744b8400d859a003c009801f0bd622cc055893f001a02d40118946801b01a4163800d03b2046c15e8e5d00a202b4059804e803f2534007c0250052242445d896d0be6004c00f806902060adc4aa804b001e2594063895a8053004c16a8376804b007c00981f300fa22e2009c01f07560ecc009896d12a6031c4a589630102241c20685708043007c00e894f00fa25ba00fc87110de17a44318285004a214415b863f0cf6219436f886f060201a4251801f07560084204886a804b21c4431828503760074439819b058e19dc08d871b0a5a098c434401d804a21c44378863003a0ae416e80850a02029a012c02512da253415c8076804b009445c894b0266257a012c3b3004a22cc27786db0e36044c4a34025859a0542009c3b3002500861d683b310cd0056004809e80270ebc4ac400f93ae16fc33d809d0d5a091c149400980120c9c1f080131bba003c004830701fa03a407b80c5011e223c08a85c3050e36ea009c00f00d20f8400480fd07c60054021801306f6049c0de80630059005603485b10702002a007c3e100d2073407e80e9013600c40c281930cee18a409781151386221c0a889c4801703a401881490506) (q (ReplayFast.packedGroup 3 0x2400280010032003a001c009000e0034001800b007a2b4c32486510021003600680050006015c1218bee80230034001803d08ca00140088243078631da008c2ff19d5002e004800a801b08cc11d804c8017001400383df0001001e0f3800703b200240058a31000a000c082400b800a28c410f80a905ed001e1ef81e703b20024002801d00060d4c1c68075047a02a46324005800a011400383df0009001e003800b03b2001419b800307c2039c09b8017005e093c0548cc6800f002c0158005066e000c1f08d7f0022190432681d9055209d4145832104a6001c1808331001a093c01d400d87e63342005c015000a) (ReplayFast.packedGroup 0 0x70006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20325 : (runProg 6 (evenMask 217) (s20325,get4 s20325 0) p20325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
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
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h82 h84 h86 h88 h100 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s20325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4550 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5866 u120 120) u124 124),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2342 u110 110),Z6782,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3324⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4857 u72 72) u96 96) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1404,Z6124,Z1404,Z1404⟩,⟨(R u49 Z2596 49),Z7109,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3632⟩,⟨⟨(R u26 Z465 26),(R (R Z5091 u87 87) u96 96),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z6424,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2871,Z7590,Z2871,Z2871⟩,Z3814⟩,⟨⟨(R u15 Z728 15),(R (R Z5660 u96 96) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1976 u110 110),(R Z6587 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u127 Z3163 127),(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4692 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1247,Z5968,Z1247,Z1247⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6841,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3399⟩,⟨⟨Z258,(R (R Z4900 u72 72) u112 112),Z258,Z258⟩,⟨Z1495,Z6163,Z1495,Z1495⟩,⟨(R (R Z2670 u20 20) u36 36),Z7135,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3668⟩,⟨⟨(R u79 Z555 79),(R Z5160 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6462,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2952 113),Z7641,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3864⟩,⟨⟨(R u79 Z753 79),(R (R Z5730 u96 96) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2024,Z6620,Z2024,Z2024⟩,Z3208,(R Z4168 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4742 u38 38) u72 72) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R Z6016 u110 110),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨(R u49 Z2518 49),Z6960,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3488⟩,⟨⟨(R u15 Z315 15),(R (R Z4993 u38 38) u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u86 Z1534 86),Z6288,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2743 113),Z7343,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩,⟨⟨(R u15 Z634 15),(R (R Z5443 u87 87) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1863 100),Z6524,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u63 Z3019 63),Z7686,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3939 u38 38)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5802 u38 38) u107 107),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2095,(R Z6660 u110 110),Z2095,Z2095⟩,(R u63 Z3244 63),(R (R Z4362 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4767 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1366,Z6067,Z1366,Z1366⟩,⟨(R u49 Z2543 49),Z7034,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3542⟩,⟨⟨(R u1 Z414 1),(R Z5031 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1631 u24 24),Z6338,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u86 Z2797 86),Z7437,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3763⟩,⟨⟨Z690,(R (R Z5499 u87 87) u112 112),Z690,Z690⟩,⟨Z1920,(R Z6555 u110 110),Z1920,Z1920⟩,⟨(R Z3096 u44 44),Z7741,(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u84 Z1005 84),(R Z5827 u107 107),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6711,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u63 Z3265 63),(R Z4506 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4606 u38 38) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1112 86),(R (R Z5870 u112 112) u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2347,Z6817,Z2347,Z2347⟩,Z3328⟩,⟨⟨(R u1 Z213 1),(R (R Z4871 u38 38) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1413,Z6132,Z1413,Z1413⟩,⟨(R u49 Z2608 49),Z7116,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3639⟩,⟨⟨(R u106 Z503 106),(R (R Z5100 u87 87) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1782,Z6442,Z1782,Z1782⟩,⟨Z2912,Z7596,Z2912,Z2912⟩,Z3829⟩,⟨⟨(R u15 Z734 15),(R (R Z5677 u38 38) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1983,Z6592,Z1983,Z1983⟩,Z3183,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4704 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1282 u90 90),Z5987,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6883,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4912 u38 38) u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1500,Z6236,Z1500,Z1500⟩,⟨Z2700,Z7156,Z2700,Z2700⟩,Z3683⟩,⟨⟨Z579,(R Z5164 u38 38),Z579,Z579⟩,⟨(R u100 Z1850 100),Z6484,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2958 113),(R Z7648 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3875⟩,⟨⟨(R u15 Z759 15),(R Z5746 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,Z6631,Z2029,Z2029⟩,Z3221,(R Z4182 u124 124)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4747 u72 72) u76 76) u112 112),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z6023,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R u113 Z2527 113),Z6981,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨(R u79 Z341 79),(R (R Z5007 u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6298,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2755,Z7355,Z2755,Z2755⟩,Z3733⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5460 u87 87) u96 96) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1885,Z6535,Z1885,Z1885⟩,⟨(R u63 Z3030 63),Z7694,(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨Z934,(R (R Z5807 u38 38) u112 112),Z934,Z934⟩,⟨(R Z2105 u42 42),Z6672,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3250 127),(R Z4434 u38 38)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4807 u72 72) u87 87) u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1381,(R Z6087 u110 110),Z1381,Z1381⟩,⟨(R u49 Z2547 49),Z7058,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3578⟩,⟨⟨(R u1 Z424 1),(R Z5035 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6344,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z7567,Z2806,Z2806⟩,Z3769⟩,⟨⟨Z695,(R (R (R Z5504 u87 87) u112 112) u124 124),Z695,Z695⟩,⟨Z1953,Z6560,Z1953,Z1953⟩,⟨(R u63 Z3127 63),Z7753,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4044 u72 72) u124 124)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5833 u112 112) u124 124),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2203,Z6721,Z2203,Z2203⟩,(R u63 Z3269 63),(R (R Z4520 u38 38) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4634 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5914,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2364,Z6829,Z2364,Z2364⟩,Z3359⟩,⟨⟨(R u65 Z232 65),(R (R Z4875 u38 38) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1464,Z6140,Z1464,Z1464⟩,⟨(R u113 Z2633 113),Z7120,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3645⟩,⟨⟨(R u15 Z517 15),Z5137,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1787 u36 36),Z6447,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2927 49),(R Z7627 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3840⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5719 u38 38) u96 96) u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2002,Z6599,Z2002,Z2002⟩,Z3194,(R Z4119 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4718 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1287,Z5994,Z1287,Z1287⟩,⟨(R Z2477 u44 44),Z6899,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3452⟩,⟨⟨(R u86 Z283 86),(R Z4920 u76 76),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u26 Z1506 26),Z6248,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2712 49),Z7296,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3689⟩,⟨⟨(R Z589 u44 44),(R Z5184 u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6492,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u26 Z2978 26),Z7653,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3882⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5750 u96 96) u120 120) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2040,(R Z6640 u110 110),Z2040,Z2040⟩,(R Z3228 u110 110),(R (R Z4328 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4753 u72 72) u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1311 26),Z6032,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u113 Z2531 113),Z6994,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3501⟩,⟨⟨Z357,(R (R Z5021 u38 38) u76 76),Z357,Z357⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6312,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7382,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3745⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5477 u38 38) u87 87) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1894 u38 38),Z6540,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3057 127),(R Z7714 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z943 u17 17),(R (R (R Z5811 u38 38) u112 112) u120 120),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R Z2135 u107 107),(R Z6695 u110 110),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u127 Z3255 127),(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z152,(R (R (R Z4811 u72 72) u87 87) u124 124),Z152,Z152⟩,⟨Z1392,Z6095,Z1392,Z1392⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7081,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3613⟩,⟨⟨(R u65 Z440 65),(R (R Z5047 u76 76) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6404,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),Z7577,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩,⟨⟨Z709,(R (R Z5508 u87 87) u124 124),Z709,Z709⟩,⟨Z1960,Z6566,Z1960,Z1960⟩,⟨(R u63 Z3138 63),Z7768,(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z4064 u76 76) u87 87)⟩,⟨⟨Z1037,(R (R Z5853 u107 107) u112 112),Z1037,Z1037⟩,⟨Z2300,Z6736,Z2300,Z2300⟩,(R u63 Z3273 63),(R Z4534 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4682 u107 107) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1154 u24 24),(R Z5938 u110 110),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6835 u110 110),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3380⟩,⟨⟨(R u65 Z239 65),(R (R Z4893 u72 72) u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,(R Z6155 u110 110),Z1471,Z1471⟩,⟨Z2645,Z7126,Z2645,Z2645⟩,Z3661⟩,⟨⟨(R u15 Z525 15),(R (R Z5145 u96 96) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u100 Z1797 100),Z6455,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2935,Z7633,Z2935,Z2935⟩,Z3858⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5723 u38 38) u96 96) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2013,Z6608,Z2013,Z2013⟩,Z3198,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4730 u124 124),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6002,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨(R u49 Z2510 49),(R Z6942 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3463⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4963 u76 76) u87 87) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u26 Z1513 26),Z6268,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2727 113),Z7331,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3697⟩,⟨⟨(R u15 Z619 15),(R Z5189 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6499,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u106 Z2997 106),Z7672,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3886⟩,⟨⟨(R u15 Z767 15),(R (R Z5792 u38 38) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6647,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u63 Z3237 63),(R Z4350 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4760 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1355,Z6059,Z1355,Z1355⟩,⟨(R u113 Z2537 113),Z7008,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3521⟩,⟨⟨(R Z374 u24 24),(R (R (R Z5026 u38 38) u76 76) u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1627 u24 24),Z6323,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2787,Z7422,Z2787,Z2787⟩,Z3759⟩,⟨⟨Z684,(R (R Z5485 u87 87) u120 120),Z684,Z684⟩,⟨Z1900,Z6546,Z1900,Z1900⟩,⟨Z3086,(R Z7729 u110 110),Z3086,Z3086⟩,(R (R Z4014 u38 38) u72 72)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5815 u38 38) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u106 Z2170 106),Z6703,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3260 127),(R Z4490 u107 107)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u26 Z1397 26),Z6112,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2573 113),Z7104,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3617⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6416,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2860,(R Z7584 u110 110),Z2860,Z2860⟩,Z3808⟩,⟨⟨(R Z721 u110 110),(R Z5620 u38 38),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1969,Z6578,Z1969,Z1969⟩,⟨(R u127 Z3152 127),(R Z7850 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4088 u38 38) u76 76)⟩,⟨⟨(R u86 Z1057 86),(R (R Z5859 u107 107) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2304,(R Z6744 u110 110),Z2304,Z2304⟩,Z3318,(R (R Z4542 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4552 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5867 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2343 u110 110),Z6783,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3325⟩,⟨⟨(R u1 Z206 1),(R (R Z4858 u72 72) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1406 26),Z6128,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2597 49),Z7111,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3633⟩,⟨⟨(R u26 Z471 26),(R Z5094 u87 87),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z6434 u110 110),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2873,(R Z7593 u110 110),Z2873,Z2873⟩,Z3817⟩,⟨⟨(R u15 Z730 15),(R Z5662 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,(R Z6588 u110 110),Z1977,Z1977⟩,(R u127 Z3165 127),(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4694 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1274,Z5970,Z1274,Z1274⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6846,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3417⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4901 u72 72) u120 120) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1496,Z6164,Z1496,Z1496⟩,⟨(R (R Z2671 u20 20) u36 36),Z7136,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3670⟩,⟨⟨Z567,(R (R Z5161 u38 38) u112 112),Z567,Z567⟩,⟨(R u100 Z1847 100),Z6466,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2953 113),Z7642,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3866⟩,⟨⟨(R u79 Z754 79),(R (R Z5738 u96 96) u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2025,Z6623,Z2025,Z2025⟩,Z3210,Z4170⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4743 u72 72) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z6018,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6961,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3489⟩,⟨⟨(R u15 Z317 15),(R (R (R Z5003 u38 38) u76 76) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u86 Z1535 86),Z6290,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2745 113),Z7346,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R u79 Z645 79),(R (R Z5450 u87 87) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6527,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z3023 63),Z7687,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3943⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5803 u38 38) u107 107) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2096,Z6664,Z2096,Z2096⟩,(R u63 Z3247 63),(R (R Z4364 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,Z6068,Z1369,Z1369⟩,⟨(R u49 Z2544 49),Z7036,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3566⟩,⟨⟨(R u1 Z415 1),(R (R Z5032 u76 76) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1659,Z6340,Z1659,Z1659⟩,⟨(R u86 Z2798 86),Z7441,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3764⟩,⟨⟨Z691,(R (R Z5500 u87 87) u120 120),Z691,Z691⟩,⟨Z1922,(R Z6556 u110 110),Z1922,Z1922⟩,⟨(R Z3097 u44 44),(R Z7750 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u84 Z1006 84),(R Z5828 u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6712,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u63 Z3266 63),(R Z4508 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4610 u38 38) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5871 u112 112) u124 124),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2351,Z6818,Z2351,Z2351⟩,Z3352⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4872 u38 38) u72 72) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z6136,(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2609 49),Z7117,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3641⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5127 u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1783,Z6444,Z1783,Z1783⟩,⟨(R u49 Z2920 49),Z7604,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩,⟨⟨(R u15 Z735 15),(R Z5679 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1989,Z6594,Z1989,Z1989⟩,Z3185,(R (R Z4114 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4710 u112 112) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1283 u90 90),Z5990,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2468,Z6889,Z2468,Z2468⟩,Z3436⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4913 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1501 26),Z6242,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2705 49),Z7157,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3684⟩,⟨⟨Z586,(R Z5168 u112 112),Z586,Z586⟩,⟨(R u100 Z1851 100),Z6488,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2961,Z7649,Z2961,Z2961⟩,Z3879⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5747 u96 96) u112 112) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2030,Z6632,Z2030,Z2030⟩,(R Z3224 u110 110),(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z6027,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u113 Z2528 113),Z6982,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3496⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1553,Z6304,Z1553,Z1553⟩,⟨Z2764,Z7360,Z2764,Z2764⟩,Z3735⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1886,Z6536,Z1886,Z1886⟩,⟨(R u63 Z3031 63),Z7695,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨Z935,(R (R Z5808 u38 38) u120 120),Z935,Z935⟩,⟨(R Z2107 u42 42),(R Z6690 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3251 127),(R Z4454 u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z4808 u72 72) u87 87),Z139,Z139⟩,⟨Z1382,(R Z6088 u110 110),Z1382,Z1382⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7067,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3589⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6347,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),Z7568,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨Z702,(R (R Z5505 u87 87) u112 112),Z702,Z702⟩,⟨Z1954,Z6562,Z1954,Z1954⟩,⟨(R u63 Z3128 63),(R Z7765 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u84 Z1016 84),(R Z5834 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2204,(R Z6727 u110 110),Z2204,Z2204⟩,(R u63 Z3270 63),(R Z4522 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4638 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,Z5915,Z1141,Z1141⟩,⟨(R (R Z2369 u38 38) u42 42),Z6831,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3372⟩,⟨⟨(R u65 Z233 65),(R Z4878 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1465,Z6144,Z1465,Z1465⟩,⟨(R u113 Z2634 113),Z7121,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3647⟩,⟨⟨(R u15 Z518 15),(R (R Z5139 u38 38) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1788 u36 36),Z6448,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2929 49),(R Z7629 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3843⟩,⟨⟨(R u79 Z744 79),(R (R Z5720 u38 38) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2003,Z6600,Z2003,Z2003⟩,Z3195,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4722 u120 120) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z5996,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2478,Z6900,Z2478,Z2478⟩,Z3456⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4955 u76 76) u87 87) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1507 26),Z6256,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2717 49),Z7297,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3690⟩,⟨⟨(R Z590 u44 44),(R Z5185 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u100 Z1856 100),Z6494,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u26 Z2980 26),Z7659,(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3883⟩,⟨⟨(R u15 Z764 15),(R (R Z5751 u96 96) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2050,Z6642,Z2050,Z2050⟩,(R Z3229 u110 110),(R (R Z4334 u38 38) u87 87)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4756 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1341,Z6040,Z1341,Z1341⟩,⟨(R u113 Z2532 113),Z6998,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3505⟩,⟨⟨Z364,(R (R (R Z5023 u38 38) u76 76) u107 107),Z364,Z364⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6314,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7411,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3746⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5478 u38 38) u87 87) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1896 u38 38),Z6542,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3062 127),Z7715,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u84 Z951 84),(R (R (R Z5812 u38 38) u112 112) u124 124),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6696 u110 110),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u127 Z3256 127),(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4812 u72 72) u87 87),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1393,Z6099,Z1393,Z1393⟩,⟨(R u113 Z2568 113),Z7095,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3614⟩,⟨⟨(R u65 Z441 65),(R (R Z5049 u76 76) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6410,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),Z7578,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3795⟩,⟨⟨Z714,(R (R Z5606 u96 96) u124 124),Z714,Z714⟩,⟨Z1962,Z6567,Z1962,Z1962⟩,⟨(R u63 Z3139 63),Z7781,(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z1038,(R (R Z5854 u107 107) u120 120),Z1038,Z1038⟩,⟨Z2301,Z6737,Z2301,Z2301⟩,(R u63 Z3274 63),(R Z4536 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4684 u107 107) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1235,Z5942,Z1235,Z1235⟩,⟨(R (R Z2374 u38 38) u42 42),Z6836,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3392⟩,⟨⟨Z244,(R (R Z4894 u72 72) u112 112),Z244,Z244⟩,⟨Z1478,(R Z6156 u110 110),Z1478,Z1478⟩,⟨Z2647,Z7127,Z2647,Z2647⟩,Z3663⟩,⟨⟨(R u15 Z529 15),(R Z5147 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u100 Z1798 100),Z6456,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2940 113),Z7636,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩,⟨⟨(R u79 Z749 79),(R (R Z5724 u38 38) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2015,(R Z6615 u110 110),Z2015,Z2015⟩,Z3199,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4732 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z6008,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨(R u49 Z2511 49),Z6943,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3464⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4964 u76 76) u87 87) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1516,Z6272,Z1516,Z1516⟩,⟨(R u113 Z2731 113),Z7333,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3699⟩,⟨⟨(R u15 Z621 15),(R Z5191 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1860 100),Z6506,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u106 Z3008 106),Z7677,(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R Z3895 u72 72)⟩,⟨⟨(R u15 Z768 15),(R (R Z5793 u38 38) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z2057 100),Z6651,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u63 Z3238 63),(R (R Z4354 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4763 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,Z6062,Z1356,Z1356⟩,⟨(R u113 Z2538 113),(R Z7018 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3524⟩,⟨⟨(R Z377 u24 24),(R (R (R Z5027 u38 38) u76 76) u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1628 u24 24),Z6324,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u86 Z2788 86),Z7423,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3760⟩,⟨⟨Z686,(R (R Z5486 u87 87) u124 124),Z686,Z686⟩,⟨Z1901,Z6547,Z1901,Z1901⟩,⟨(R Z3092 u44 44),Z7730,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4018 u72 72)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5816 u38 38) u124 124),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u106 Z2171 106),Z6704,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3261 127),Z4494⟩⟩,⟨⟨⟨Z194,(R (R Z4851 u72 72) u96 96),Z194,Z194⟩,⟨(R u26 Z1398 26),Z6118,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2593 u82 82),Z7106,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3618⟩,⟨⟨Z455,(R (R Z5053 u76 76) u112 112),Z455,Z455⟩,⟨(R (R Z1735 u36 36) u38 38),Z6418,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2862,Z7585,Z2862,Z2862⟩,Z3810⟩,⟨⟨(R Z722 u110 110),(R (R Z5621 u38 38) u112 112),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1971 u110 110),Z6579,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u127 Z3153 127),Z7852,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4092 u76 76)⟩,⟨⟨(R u86 Z1058 86),(R (R Z5861 u107 107) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2313,Z6745,Z2313,Z2313⟩,Z3319,(R (R Z4544 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4598 u38 38) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1110 86),(R Z5868 u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2344 u110 110),Z6807,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3326⟩,⟨⟨(R u1 Z211 1),(R (R Z4868 u38 38) u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1407 26),Z6130,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2598 49),(R Z7114 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3635⟩,⟨⟨(R Z481 u42 42),(R (R Z5098 u87 87) u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z6436 u110 110),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R Z2883 u24 24),Z7594,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3823⟩,⟨⟨(R u15 Z731 15),(R (R Z5674 u38 38) u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1978,Z6590,Z1978,Z1978⟩,(R u127 Z3166 127),(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4695 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1277,Z5978,Z1277,Z1277⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6847,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3420⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4902 u72 72) u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1497,Z6167,Z1497,Z1497⟩,⟨(R u100 (R u84 Z2683 84) 100),Z7144,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3680⟩,⟨⟨Z573,(R (R Z5162 u38 38) u120 120),Z573,Z573⟩,⟨(R u100 Z1848 100),Z6470,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2955 113),Z7643,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3868⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5739 u96 96) u107 107) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2027,Z6628,Z2027,Z2027⟩,Z3214,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4745 u72 72) u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),Z6020,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨(R u113 Z2525 113),Z6970,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3491⟩,⟨⟨(R u15 Z318 15),(R (R Z5004 u76 76) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1536,Z6291,Z1536,Z1536⟩,⟨Z2750,Z7351,Z2750,Z2750⟩,Z3722⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5455 u38 38) u87 87) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1867 100),Z6531,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u63 Z3024 63),Z7690,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3959 u112 112)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R Z5804 u38 38) u107 107) u120 120),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2099,Z6667,Z2099,Z2099⟩,(R u127 Z3248 127),(R Z4366 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,Z6071,Z1370,Z1370⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7055,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3572⟩,⟨⟨(R u1 Z421 1),(R (R Z5033 u76 76) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6342,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u86 Z2799 86),Z7446,(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3765⟩,⟨⟨Z692,(R (R Z5501 u87 87) u124 124),Z692,Z692⟩,⟨Z1923,Z6558,Z1923,Z1923⟩,⟨Z3124,Z7751,Z3124,Z3124⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z5829 u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u106 Z2182 106),Z6713,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u63 Z3267 63),(R (R Z4518 u38 38) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4614 u38 38) u124 124),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5874,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2352,Z6819,Z2352,Z2352⟩,Z3353⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4873 u38 38) u72 72) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1447,Z6138,Z1447,Z1447⟩,⟨(R u49 Z2610 49),Z7118,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3642⟩,⟨⟨Z512,(R Z5134 u112 112),Z512,Z512⟩,⟨Z1785,Z6445,Z1785,Z1785⟩,⟨(R u49 Z2921 49),Z7611,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3831⟩,⟨⟨(R u15 Z741 15),(R (R Z5702 u112 112) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1990,Z6595,Z1990,Z1990⟩,Z3189,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4714 u112 112) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1285 u90 90),Z5991,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2469,Z6890,Z2469,Z2469⟩,Z3437⟩,⟨⟨(R u86 Z281 86),(R Z4916 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1503,Z6244,Z1503,Z1503⟩,⟨(R u49 Z2706 49),Z7171,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3686⟩,⟨⟨(R Z587 u44 44),(R Z5169 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6490,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2965,Z7650,Z2965,Z2965⟩,Z3880⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2038,(R Z6638 u110 110),Z2038,Z2038⟩,(R Z3226 u110 110),(R Z4322 u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4749 u72 72) u76 76) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 Z1307 26),Z6028,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2529 113),Z6985,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3498⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z5009 u76 76) u96 96) u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6310,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2774 u38 38),Z7361,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3739⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5462 u87 87) u96 96) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1892 u38 38),Z6538,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3035 63),Z7696,(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z3978 u72 72)⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5809 u38 38) u124 124),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2108 u42 42),(R Z6691 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3253 127),(R Z4458 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4809 u72 72) u87 87) u112 112),Z141,Z141⟩,⟨Z1389,Z6090,Z1389,Z1389⟩,⟨(R u49 Z2549 49),Z7070,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3595⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5044 u76 76) u107 107) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6348,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2815 63),Z7575,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨Z703,(R (R (R Z5506 u87 87) u120 120) u124 124),Z703,Z703⟩,⟨Z1956,Z6563,Z1956,Z1956⟩,⟨(R u63 Z3136 63),Z7766,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5835 u120 120) u124 124),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2212 u44 44),Z6730,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3271 63),(R (R Z4530 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4678 u107 107) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1142,Z5922,Z1142,Z1142⟩,⟨(R (R Z2370 u38 38) u42 42),Z6832,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3375⟩,⟨⟨(R u65 Z237 65),(R (R Z4881 u72 72) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1467,Z6147,Z1467,Z1467⟩,⟨(R u113 Z2635 113),(R Z7124 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649⟩,⟨⟨(R u15 Z519 15),(R Z5143 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1789 u36 36),Z6452,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2930 49),Z7631,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3847⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5721 u38 38) u96 96) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2004,Z6604,Z2004,Z2004⟩,Z3196,(R Z4130 u87 87)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4724 u120 120) u124 124),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u26 Z1291 26),Z5998,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2479 u44 44),Z6922,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3458⟩,⟨⟨(R u86 Z292 86),(R (R (R Z4960 u76 76) u87 87) u107 107),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1510,Z6260,Z1510,Z1510⟩,⟨(R u49 Z2719 49),Z7321,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3691⟩,⟨⟨(R Z591 u44 44),(R (R Z5187 u112 112) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1857 100),Z6495,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u26 Z2983 26),Z7666,(R u26 Z2983 26),(R u26 Z2983 26)⟩,Z3884⟩,⟨⟨(R u15 Z765 15),(R (R Z5790 u38 38) u107 107),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6644,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u63 Z3233 63),(R (R Z4346 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4757 u72 72) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1343,Z6043,Z1343,Z1343⟩,⟨(R u113 Z2534 113),Z7000,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3506⟩,⟨⟨Z366,(R (R Z5024 u38 38) u76 76),Z366,Z366⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6316,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7412,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3756⟩,⟨⟨Z671,(R (R (R Z5479 u38 38) u87 87) u124 124),Z671,Z671⟩,⟨Z1897,Z6543,Z1897,Z1897⟩,⟨Z3073,Z7717,Z3073,Z3073⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u84 Z952 84),(R (R Z5813 u38 38) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6700 u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u127 Z3257 127),(R Z4478 u38 38)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4840 u38 38) u72 72),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1394,Z6106,Z1394,Z1394⟩,⟨(R u113 Z2569 113),Z7096,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3615⟩,⟨⟨(R u65 Z446 65),(R Z5050 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1712,Z6412,Z1712,Z1712⟩,⟨(R u127 Z2849 127),Z7580,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3800⟩,⟨⟨(R Z719 u110 110),(R Z5617 u38 38),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1963,Z6568,Z1963,Z1963⟩,⟨(R u63 Z3140 63),(R Z7783 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z5857 u107 107) u112 112) u120 120),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2302,Z6738,Z2302,Z2302⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R Z4538 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4686 u107 107) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1236 26),Z5954,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2401,Z6837,Z2401,Z2401⟩,Z3395⟩,⟨⟨Z247,(R Z4897 u72 72),Z247,Z247⟩,⟨Z1479,Z6160,Z1479,Z1479⟩,⟨Z2652,Z7130,Z2652,Z2652⟩,Z3665⟩,⟨⟨(R u15 Z531 15),(R Z5157 u38 38),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1817 u107 107),Z6458,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2943 113),(R Z7639 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩,⟨⟨(R u79 Z750 79),(R (R Z5728 u96 96) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2016,(R Z6616 u110 110),Z2016,Z2016⟩,Z3200,(R Z4154 u38 38)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4733 u72 72) u76 76),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z6014 u110 110),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨(R u49 Z2514 49),Z6945,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3465⟩,⟨⟨(R u15 Z309 15),(R (R Z4980 u76 76) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1519 26),(R Z6280 u110 110),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2732 113),Z7336,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3701⟩,⟨⟨(R u15 Z622 15),(R Z5192 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6507,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7683 u110 110),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z3903⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R Z5794 u38 38) u124 124),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z6652,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,(R u63 Z3241 63),(R (R Z4355 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4764 u72 72) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1361,Z6063,Z1361,Z1361⟩,⟨(R u113 Z2540 113),(R Z7031 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3525⟩,⟨⟨(R Z378 u24 24),(R (R Z5028 u38 38) u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1629,Z6328,Z1629,Z1629⟩,⟨(R u86 Z2789 86),Z7424,(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3761⟩,⟨⟨Z688,(R (R (R Z5495 u87 87) u107 107) u112 112),Z688,Z688⟩,⟨Z1918,Z6548,Z1918,Z1918⟩,⟨(R Z3094 u44 44),Z7731,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4026 u72 72) u107 107)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z5823 u107 107),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u106 Z2172 106),Z6707,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3263 127),(R Z4498 u112 112)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z4855 u72 72) u96 96) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1400,Z6120,Z1400,Z1400⟩,⟨Z2594,Z7107,Z2594,Z2594⟩,Z3619⟩,⟨⟨Z459,(R (R (R Z5054 u76 76) u120 120) u124 124),Z459,Z459⟩,⟨(R (R Z1736 u36 36) u42 42),Z6422,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2865,Z7586,Z2865,Z2865⟩,Z3811⟩,⟨⟨(R Z723 u110 110),(R (R Z5654 u38 38) u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1972 u110 110),Z6580,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u127 Z3154 127),(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R Z1075 u87 87),(R (R Z5863 u112 112) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2318,Z6746,Z2318,Z2318⟩,Z3320,(R (R Z4546 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4600 u38 38) u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1111 86),(R (R (R Z5869 u112 112) u120 120) u124 124),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2345 u110 110),Z6808,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3327⟩,⟨⟨(R u1 Z212 1),(R (R (R Z4870 u38 38) u72 72) u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1410 26),Z6131,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2606 49),Z7115,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3637⟩,⟨⟨(R u106 Z492 106),(R (R Z5099 u87 87) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1765,Z6440,Z1765,Z1765⟩,⟨(R Z2884 u24 24),Z7595,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3826⟩,⟨⟨(R u15 Z732 15),(R (R Z5676 u38 38) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1980,Z6591,Z1980,Z1980⟩,Z3177,(R (R Z4110 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4702 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1280,Z5986,Z1280,Z1280⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6882,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3432⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4910 u76 76) u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1499,Z6168,Z1499,Z1499⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z7154 u110 110),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3682⟩,⟨⟨Z576,(R (R Z5163 u38 38) u124 124),Z576,Z576⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6482,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2956 113),Z7645,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3874⟩,⟨⟨Z758,(R (R Z5743 u96 96) u112 112),Z758,Z758⟩,⟨Z2028,Z6630,Z2028,Z2028⟩,Z3216,(R Z4178 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4746 u72 72) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1304 26),Z6022,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2526 113),Z6972,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3493⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5006 u76 76) u96 96) u107 107),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u86 Z1546 86),Z6292,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2753,Z7352,Z2753,Z2753⟩,Z3724⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5458 u87 87) u96 96) u107 107),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,Z6534,Z1871,Z1871⟩,⟨(R u63 Z3025 63),(R Z7693 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3967 u124 124)⟩,⟨⟨Z917,(R (R Z5806 u38 38) u107 107),Z917,Z917⟩,⟨(R Z2104 u42 42),Z6668,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3249 127),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4805 u72 72) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1371,Z6079,Z1371,Z1371⟩,⟨(R u49 Z2546 49),Z7056,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3575⟩,⟨⟨(R u1 Z423 1),(R (R Z5034 u76 76) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6343,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2800 u120 120),Z7450,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3767⟩,⟨⟨Z694,(R (R (R Z5503 u87 87) u112 112) u120 120),Z694,Z694⟩,⟨Z1951,Z6559,Z1951,Z1951⟩,⟨(R u63 Z3125 63),Z7752,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4042 u72 72) u124 124)⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z5830 u124 124),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6720,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u63 Z3268 63),(R (R Z4519 u38 38) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4628 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5890,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2358,Z6828,Z2358,Z2358⟩,Z3357⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4874 u38 38) u72 72) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1452,Z6139,Z1452,Z1452⟩,⟨(R u113 Z2632 113),Z7119,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3644⟩,⟨⟨(R u15 Z513 15),(R Z5135 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1786 u36 36),Z6446,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2926 49),Z7617,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3832⟩,⟨⟨(R u79 Z742 79),(R (R Z5717 u38 38) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2001,Z6596,Z2001,Z2001⟩,Z3191,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4716 u112 112) u124 124),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1286 u90 90),Z5992,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2475 u44 44),Z6894,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3439⟩,⟨⟨Z282,(R (R Z4917 u76 76) u112 112),Z282,Z282⟩,⟨Z1504,Z6246,Z1504,Z1504⟩,⟨(R u49 Z2707 49),Z7172,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3688⟩,⟨⟨(R Z588 u44 44),(R (R Z5181 u107 107) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6491,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u26 Z2969 26),Z7651,(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3881⟩,⟨⟨(R u15 Z762 15),(R (R Z5749 u96 96) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2039,(R Z6639 u110 110),Z2039,Z2039⟩,(R Z3227 u110 110),(R (R Z4326 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4750 u72 72) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z6031,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R u113 Z2530 113),Z6989,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3500⟩,⟨⟨Z354,(R (R (R Z5010 u76 76) u96 96) u124 124),Z354,Z354⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6311,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2775 u22 22),(R Z7366 u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3742⟩,⟨⟨(R u79 Z658 79),(R (R Z5463 u87 87) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1893 u38 38),Z6539,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3037 63),Z7709,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z5810 u38 38),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u106 Z2115 106),(R Z6692 u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3254 127),(R Z4462 u124 124)⟩⟩,⟨⟨⟨Z146,(R (R (R Z4810 u72 72) u87 87) u120 120),Z146,Z146⟩,⟨Z1390,Z6092,Z1390,Z1390⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7072,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3602⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5045 u76 76) u107 107) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6402,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2820 63),Z7576,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3793⟩,⟨⟨Z708,(R (R Z5507 u87 87) u120 120),Z708,Z708⟩,⟨Z1957,Z6564,Z1957,Z1957⟩,⟨(R u63 Z3137 63),Z7767,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4062 u76 76) u87 87)⟩,⟨⟨Z1023,(R Z5836 u120 120),Z1023,Z1023⟩,⟨(R Z2214 u44 44),Z6735,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3272 63),(R (R Z4532 u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4680 u107 107) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1153 u24 24),Z5930,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2371 u42 42),Z6833,(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3378⟩,⟨⟨(R u65 Z238 65),(R Z4882 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1470,Z6148,Z1470,Z1470⟩,⟨(R u113 Z2636 113),Z7125,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3651⟩,⟨⟨(R u15 Z524 15),(R (R Z5144 u96 96) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1791,Z6454,Z1791,Z1791⟩,⟨(R u49 Z2932 49),Z7632,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2007,Z6607,Z2007,Z2007⟩,Z3197,Z4142⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4726 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1292 26),Z6000,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u49 Z2509 49),Z6931,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3460⟩,⟨⟨(R u86 Z293 86),(R (R (R Z4962 u76 76) u87 87) u112 112),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u26 Z1512 26),Z6264,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2724,Z7322,Z2724,Z2724⟩,Z3692⟩,⟨⟨Z618,(R (R Z5188 u112 112) u124 124),Z618,Z618⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6496,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2986 u42 42),Z7671,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3885⟩,⟨⟨(R u15 Z766 15),(R Z5791 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6646,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u63 Z3235 63),(R (R Z4348 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4759 u38 38) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1349,Z6050,Z1349,Z1349⟩,⟨(R u113 Z2535 113),(R Z7005 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3517⟩,⟨⟨Z368,(R (R (R Z5025 u38 38) u76 76) u112 112),Z368,Z368⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6322,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7413,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3758⟩,⟨⟨Z678,(R (R Z5484 u87 87) u112 112),Z678,Z678⟩,⟨Z1899,Z6544,Z1899,Z1899⟩,⟨Z3082,(R Z7727 u110 110),Z3082,Z3082⟩,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5814 u38 38) u120 120) u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6702,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u127 Z3258 127),Z4482⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4845 u72 72) u112 112),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 Z1395 26),Z6108,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u113 Z2572 113),Z7097,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3616⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5051 u76 76) u112 112) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6414,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7581,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3803⟩,⟨⟨(R Z720 u110 110),(R (R Z5619 u38 38) u107 107),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1966,Z6572,Z1966,Z1966⟩,⟨(R u127 Z3151 127),(R Z7837 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4086 u38 38) u76 76)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R (R Z5858 u107 107) u112 112) u124 124),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2303,Z6741,Z2303,Z2303⟩,Z3317,(R (R Z4540 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4690 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1242 26),Z5960,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6838,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3397⟩,⟨⟨Z249,(R (R (R Z4899 u72 72) u112 112) u124 124),Z249,Z249⟩,⟨Z1494,Z6162,Z1494,Z1494⟩,⟨Z2658,Z7134,Z2658,Z2658⟩,Z3666⟩,⟨⟨(R u79 Z550 79),(R (R Z5159 u38 38) u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1845 100),Z6460,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2947 113),Z7640,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3863⟩,⟨⟨(R u79 Z751 79),(R (R Z5729 u96 96) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2022,Z6618,Z2022,Z2022⟩,Z3201,Z4158⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4740 u72 72) u76 76) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z1298 26),(R Z6015 u110 110),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2515 49),Z6959,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3467⟩,⟨⟨(R u15 Z314 15),(R (R Z4989 u76 76) u124 124),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1524 u22 22),Z6284,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2739 113),Z7342,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩,⟨⟨(R u15 Z630 15),(R (R Z5432 u87 87) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z6519 u110 110),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z3018,(R Z7684 u110 110),Z3018,Z3018⟩,(R Z3931 u96 96)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5795 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2083,(R Z6659 u110 110),Z2083,Z2083⟩,(R u63 Z3242 63),(R (R Z4358 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4765 u72 72) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1364,Z6064,Z1364,Z1364⟩,⟨(R u49 Z2542 49),(R Z7033 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3536⟩,⟨⟨Z406,(R (R Z5030 u76 76) u107 107),Z406,Z406⟩,⟨(R Z1630 u24 24),(R Z6336 u110 110),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2796,Z7433,Z2796,Z2796⟩,Z3762⟩,⟨⟨Z689,(R (R (R Z5496 u87 87) u107 107) u120 120),Z689,Z689⟩,⟨Z1919,(R Z6554 u110 110),Z1919,Z1919⟩,⟨(R Z3095 u44 44),Z7740,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4028 u72 72) u107 107)⟩,⟨⟨(R u84 Z1004 84),(R (R Z5824 u107 107) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6708,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,Z3264,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1401,Z6122,Z1401,Z1401⟩,⟨(R u49 Z2595 49),Z7108,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3620⟩,⟨⟨(R u26 Z462 26),(R (R Z5055 u76 76) u120 120),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6423,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2870,Z7587,Z2870,Z2870⟩,Z3813⟩,⟨⟨(R u15 Z727 15),(R (R Z5659 u96 96) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1975 u110 110),(R Z6586 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u127 Z3162 127),(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R Z5864 u112 112) u124 124),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2319,Z6747,Z2319,Z2319⟩,Z3321,(R (R Z4548 u96 96) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20325 ok20325)
