import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s37000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 7748515291257270468616) (lf 57349)) (node (lf 417827) (lf 1117005970372755534) (lf 1062950674377605176) (lf 417827)) (node (lf 44535388921925) (lf 1117024657037197352) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751456828358694338600) (lf 120959097626716) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3391821) (lf 909804095912099852) (lf 11476885643)) (node (lf 532521) (lf 7896071238244798824472) (lf 9003074065242245660740) (lf 532521)) (node (lf 50033618214931) (lf 8265105215404137693238) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584161873) (lf 1004423673115541524) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295474325) (lf 3342709) (lf 111060607123476) (lf 14295474325)) (node (lf 136901614297241) (lf 837755297698627612) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608357357961242) (lf 9298122889031309770816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621024313) (lf 14965932092) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 85835946946058649289785356) (lf 117660831105064) (lf 882798990822244394) (lf 85835946946058649289785356)) (node (lf 14228693186) (lf 1080959575597105192) (lf 14228693186) (lf 14228693186)) (node (lf 12986944728738600452128) (lf 1117015860944044108) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105595) (lf 15570108511) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3326257) (lf 8707809033486695284744) (lf 872488965)) (node (lf 126455515504774) (lf 1135026965952036954) (lf 990899676335603772) (lf 126455515504774)) (node (lf 59929625468997) (lf 8855301942174068244526) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 12818907144) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239499) (lf 3391829) (lf 8707854071681992327180) (lf 3154239499)) (node (lf 16308920467) (lf 981868287690899480) (lf 120959835799626) (lf 16308920467)) (node (lf 8043744303020015894674) (lf 8855337977568157040698) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 860288695306485802) (lf 16846332147) (lf 16846332147))) (node (node (lf 13745439023113) (lf 3539325) (lf 134150351650836) (lf 13745439023113)) (node (lf 94905178124558541550600218) (lf 7600959364060951412764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 1080973869248512072) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410180968632) (lf 1004418178778546244) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 990879889489084556) (lf 954870335063883822) (lf 828760191998033970) (lf 990879889489084556)) (node (lf 127008023109831) (lf 1080966172666970152) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 9150566958536455831630) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 6789032397843495747592) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355835527) (lf 3178813) (lf 8707529812508821061644) (lf 13355835527)) (node (lf 10994736881380318601250) (lf 783709901133512728) (lf 15570108476) (lf 10994736881380318601250)) (node (lf 113813078204559) (lf 8265123225404600696878) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408012) (lf 12818939916) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 663561) (lf 3318163) (lf 8117333085738890510356) (lf 663561)) (node (lf 31339772796951) (lf 8043744270026546003992) (lf 120960372670546) (lf 31339772796951)) (node (lf 12544308438262509764628) (lf 900825483691229248) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028083) (lf 882810542271004722) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720660063086346376) (lf 954846689523687448) (lf 882796790993616934) (lf 720660063086346376)) (node (lf 516151) (lf 8265069172313467502620) (lf 516151) (lf 516151)) (node (lf 68725718556749) (lf 9298122893429356281928) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727732084845) (lf 1044943978019749958) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564833) (lf 1080971125435793466) (lf 134152364916786) (lf 1564833)) (node (lf 57729259970569) (lf 1080973869248479272) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 8855446078252865290324) (lf 1892455) (lf 1892455)) (node (lf 17248952545) (lf 8117233999950018412552) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13422895238) (lf 3342661) (lf 882782497342455820) (lf 13422895238)) (node (lf 15839084684) (lf 7084369463003828371480) (lf 13153992772) (lf 15839084684)) (node (lf 6510223439) (lf 9150449851752004452406) (lf 6510223439) (lf 6510223439)) (node (lf 16175194347) (lf 105013293056020) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 81369229656084) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1008892084880736284) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672326) (lf 1135012667535753280) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130803) (lf 891817741928415288) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 1008913529384468508) (lf 115459861659686) (lf 14698111123)) (node (lf 581699) (lf 9150566931048665137180) (lf 581699) (lf 581699)) (node (lf 1008927827197329564) (lf 963886874261880908) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224653533) (lf 122609640030288) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509830173) (lf 113262784528460) (lf 7748515317645549535288) (lf 6509830173)) (node (lf 58829979623499) (lf 981901273039798312) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 9150593986731289870426) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 9002812823478508863496) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 90119) (lf 3359007) (lf 8707745983091911983112) (lf 90119)) (node (lf 56628540153895) (lf 1008922877850550356) (lf 127555697705016) (lf 56628540153895)) (node (lf 51132458688581) (lf 7822239238048180518958) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803273) (lf 1004384089891045384) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1155085) (lf 3408207) (lf 945832893065330700) (lf 1155085)) (node (lf 1369155863667130408) (lf 9150449835259330035736) (lf 115462009143366) (lf 1369155863667130408)) (node (lf 102158438020456222074355730) (lf 9298239977124063477814) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 1062972117538930708) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838675991) (lf 3424633) (lf 945837291111841812) (lf 5838675991)) (node (lf 136902151184537) (lf 9150422815860589019164) (lf 136902151184537) (lf 136902151184537)) (node (lf 138003542139083) (lf 9298140903429819285568) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 1826876) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663780156267462668) (lf 131948911853603) (lf 108863060230186) (lf 85837127663780156267462668)) (node (lf 47833655336967) (lf 864791188308672552) (lf 47833655336967) (lf 47833655336967)) (node (lf 141302345474209) (lf 1135043453861691468) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105535) (lf 15839518828) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 129751499767816) (lf 4630618117)) (node (lf 2751782921) (lf 1117024662070427760) (lf 13288128572) (lf 2751782921)) (node (lf 100344827939109294114947140) (lf 8855337970971087274030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1098983321566609416) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985295) (lf 3424599) (lf 7231871355800711905300) (lf 5301985295)) (node (lf 12416606357) (lf 1134990677303197720) (lf 9003056054142271029322) (lf 12416606357)) (node (lf 1744981) (lf 1135009369000869946) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1004413778987139114) (lf 16577880243) (lf 16577880243))) (node (node (lf 84626873552489231146975240) (lf 3441023) (lf 9003056024455457079316) (lf 84626873552489231146975240)) (node (lf 1126004372998013082) (lf 8855337961075482624028) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 51133398294605) (lf 8043708267617806041160) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255135803) (lf 990899676537126980) (lf 8255135803) (lf 8255135803))) (node (node (lf 270359) (lf 107214598144054) (lf 891810587452342322) (lf 270359)) (node (lf 8486430125394151096454) (lf 105558217064488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 9298167932724164952142) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 630578719991365640) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 91268860657676) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 900803493189976088) (lf 1098999263142838332) (lf 11745452171)) (node (lf 999912930287337614) (lf 9150666020136072118318) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175177963) (lf 1044912086343999500) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812111379) (lf 3473761) (lf 7305712375291212873748) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 8265123213309972791320) (lf 9003002015344788996178) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 8043681241621995257920) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549875) (lf 1004413779524010034) (lf 16980549875) (lf 16980549875))) (node (node (lf 828750302635262088) (lf 981891931351760920) (lf 7453367402570055188518) (lf 828750302635262088)) (node (lf 1564855) (lf 7896161312436369653788) (lf 1564855) (lf 1564855)) (node (lf 105181121531399715726983244) (lf 9298140907827865796680) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727329366077) (lf 945866978798223434) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564827) (lf 927848738507571264) (lf 882806686598266936) (lf 1564827)) (node (lf 128106595147973) (lf 116553870311464) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 9298239993616737894484) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 765686707470549000) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006739467) (lf 3260743) (lf 990868890009960460) (lf 1006739467)) (node (lf 96218744414351) (lf 8855256894083166552088) (lf 1098986069003206724) (lf 96218744414351)) (node (lf 5436448841) (lf 927841584031563830) (lf 5436448841) (lf 5436448841)) (node (lf 16040943823) (lf 1004410478975811604) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182981046451145187346) (lf 3260781) (lf 1098959680723976212) (lf 10182981046451145187346)) (node (lf 31339772715033) (lf 6862972507520915324956) (lf 31339772715033) (lf 31339772715033)) (node (lf 118211661586583) (lf 8265069192104676802624) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 12819300408) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 95660598951971) (lf 134151559610406) (lf 8043618171440365453450)) (node (lf 1630403) (lf 9150666010240467468316) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471708) (lf 1117009263874179148) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606975708) (lf 122610311200848) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 532513) (lf 123158389325900) (lf 8707746009480191049784) (lf 532513)) (node (lf 99740291179273090748661770) (lf 1135023662652096552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 9298276025712291807322) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 882780298319200264) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 8560181037701221892104) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1117009268907638868) (lf 9003002001051137835064) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 9297996778346138517550) (lf 51132458688525) (lf 51132458688525)) (node (lf 136355080093896) (lf 74771019038728) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5167620109) (lf 3178833) (lf 1062926485121794060) (lf 5167620109)) (node (lf 11289668611578869858322) (lf 7822320290746845429784) (lf 134153707094086) (lf 11289668611578869858322)) (node (lf 133605361361107) (lf 7600923351756606799930) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541480) (lf 1004410480183771174) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12282175639) (lf 3187075) (lf 1062930883168305172) (lf 12282175639)) (node (lf 33539064487963) (lf 7600923335263932383260) (lf 33539064487963) (lf 33539064487963)) (node (lf 120410684874907) (lf 9150666030031676768320) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283577) (lf 129749620613180) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230797) (lf 136347495456808) (lf 1044928579018293290) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 1008906378532012072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564941984) (lf 8855392031758801862734) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 1062970465587028060) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 9003074032256896827400) (lf 4764803079)) (node (lf 57727112241161) (lf 6715317487938654404632) (lf 655420) (lf 57727112241161)) (node (lf 1695823) (lf 7822347324439237607470) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 122604942229516) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3359067) (lf 8707610881700160389140) (lf 13892706439)) (node (lf 16443138197) (lf 8265069170114444247064) (lf 14764703824) (lf 16443138197)) (node (lf 64327135158341) (lf 8043744288718243676218) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 14966669354) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84122774184073) (lf 116561319460899) (lf 801731998506172454) (lf 84122774184073)) (node (lf 68723570860061) (lf 963856087936237596) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398229021) (lf 7896161336625625464904) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 1062957271447494724) (lf 16980598971) (lf 16980598971))) (node (node (lf 516123) (lf 1080971125167358006) (lf 107764085456946) (lf 516123)) (node (lf 44535120453701) (lf 981890277923356712) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 8043744303011894837332) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 8559919828922833928200) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2751668233) (lf 3506497) (lf 97865930522636) (lf 2751668233)) (node (lf 15771984011) (lf 1008889885857480728) (lf 891820483728162884) (lf 15771984011)) (node (lf 44535523156041) (lf 8855274924974350483510) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 1099000914021089292) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 3162467) (lf 97866467393556) (lf 5570453523)) (node (lf 101717107859607) (lf 783712100156768284) (lf 134155183489116) (lf 101717107859607)) (node (lf 121510330671253) (lf 9298059838636526469184) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712114389) (lf 11946156082) (lf 16712114389) (lf 16712114389))) (node (node (lf 6107144219) (lf 107212853018652) (lf 8707745999584586399782) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 9150539909450900865052) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103053766869) (lf 9298239987019668127816) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419772) (lf 14966931530) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826967) (lf 1008913531800387648) (lf 945857082320977976) (lf 1826967)) (node (lf 127556839325892) (lf 131948912148520) (lf 127556839325892) (lf 127556839325892)) (node (lf 6912794663) (lf 9298140915524447191126) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 8117333079141820743688) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033517067) (lf 3457353) (lf 7748515293456293724172) (lf 5033517067)) (node (lf 1071961176664260750) (lf 7379535382582227583000) (lf 120959433146436) (lf 1071961176664260750)) (node (lf 62128917192777) (lf 1116992771199696950) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040714415) (lf 1004413777510744084) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321931657363) (lf 3457393) (lf 7748515297854340235284) (lf 86321931657363)) (node (lf 66524816023593) (lf 9297942725255005323292) (lf 66524816023593) (lf 66524816023593)) (node (lf 1108007568553951382) (lf 7896161332227578953792) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 1044940129259290680) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569883) (lf 107214866432040) (lf 8707664936990316838954) (lf 51131384569883)) (node (lf 46734412161093) (lf 837765192095219752) (lf 46734412161093) (lf 46734412161093)) (node (lf 778327) (lf 1080981565829988428) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 14966997074) (lf 1056887) (lf 1056887))) (node (node (lf 12953329821) (lf 136347495530531) (lf 111063023042616) (lf 12953329821)) (node (lf 120410416439435) (lf 1135024762163740712) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500738633) (lf 9298276037806919712880) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277077) (lf 9127297032) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 990866690986868744) (lf 1204363)) (node (lf 127005338427527) (lf 1080981571400237142) (lf 909834881834975292) (lf 127005338427527)) (node (lf 44535388872717) (lf 7822284274044454305838) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 882780300131205128) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3227987) (lf 120955675049996) (lf 1171471)) (node (lf 12282388627) (lf 9298059816646293913624) (lf 990902974870585418) (lf 12282388627)) (node (lf 120410953375891) (lf 8265006138411358617658) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 11140849702) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 3416479) (lf 9002956945263654748180) (lf 12282159239)) (node (lf 67623924949035) (lf 8265006121918684200988) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 954873077803089992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 1004411581708681284) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572181645) (lf 878304193596047406) (lf 129753781469226) (lf 121506572181645)) (node (lf 113812943986823) (lf 864793387331960872) (lf 113812943986823) (lf 113812943986823)) (node (lf 942181) (lf 9150548944137946316878) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1062977062656868447) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 7453151215494289850380) (lf 10134560903)) (node (lf 57728185999369) (lf 702645109854011416) (lf 134148203872316) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 8265096203806836424750) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 909804096918732812) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 122889) (lf 3490139) (lf 7453250299084138692628) (lf 122889)) (node (lf 2007189) (lf 8265096191712208519192) (lf 1062970465587003472) (lf 2007189)) (node (lf 51132995510293) (lf 9298140900131284402234) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250681444) (lf 1098983323848310826) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101715631349909) (lf 878304192119652376) (lf 828753596270444582) (lf 101715631349909)) (node (lf 1423205656265465884) (lf 1116978477548535836) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 53332555767837) (lf 9298113886230101524552) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250171) (lf 1004418178912763974) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 927848738104918074) (lf 1044932977064804402) (lf 86441664369572614215221262)) (node (lf 44535120453641) (lf 1135012667535654952) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 9298122900026426048596) (lf 7047258181) (lf 7047258181)) (node (lf 17249050817) (lf 7231790284410349322248) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 79791760605869319544422404) (lf 3195205) (lf 101164465455116) (lf 79791760605869319544422404)) (node (lf 1400973) (lf 7084333434206809341976) (lf 909834882237677636) (lf 1400973)) (node (lf 53331750412361) (lf 7822284278442500816950) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960527) (lf 1004396185324437524) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 3342691) (lf 7748461254658811691028) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 900805692213231644) (lf 9003056064037875679324) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 981890277923455040) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 1098983324385181746) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 107212853313564) (lf 11140726822) (lf 10537361547)) (node (lf 140750441922720) (lf 8855401011470265925660) (lf 140750441922720) (lf 140750441922720)) (node (lf 123709890928797) (lf 1008919572671742028) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067245789) (lf 1062960575552520266) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1318945) (lf 1116999922857476160) (lf 1062950674377441336) (lf 1318945)) (node (lf 127556839325832) (lf 981897974504865832) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638257831) (lf 9150666042126304673878) (lf 15638257831) (lf 15638257831)) (node (lf 3260681) (lf 7231925392399170682888) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11476770955) (lf 3244363) (lf 8707745985290935238668) (lf 11476770955)) (node (lf 385065) (lf 7379562404179991855128) (lf 8707854102468317904964) (lf 385065)) (node (lf 101553901350691461298487368) (lf 8265069186607118663734) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211049) (lf 9932890132) (lf 7584211049) (lf 7584211049))) (node (node (lf 14295408787) (lf 3195253) (lf 9002893894868871446548) (lf 14295408787)) (node (lf 12953526455) (lf 8855256896282189807644) (lf 12953526455) (lf 12953526455)) (node (lf 51133398278219) (lf 8043744292016778559552) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440393785) (lf 107764957872188) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 33537050976269) (lf 13086851112) (lf 8560118005998136262698) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 927837185984806952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827031) (lf 1080983764853276748) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 14764728412) (lf 1007711) (lf 1007711))) (node (node (lf 15101075617) (lf 954876383787122766) (lf 945857082321141816) (lf 15101075617)) (node (lf 981897982089117834) (lf 1135026961187029032) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129453998121) (lf 12818571324) (lf 62129453998121) (lf 62129453998121)) (node (lf 3424537) (lf 1098953083654209544) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 107761266884616) (lf 90117)) (node (lf 1368103) (lf 1135020368882270286) (lf 115461069619256) (lf 1368103)) (node (lf 51132727140427) (lf 1135039055815114792) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905372803303) (lf 127556167467103) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3457357) (lf 111060070252556) (lf 13624369291)) (node (lf 7583834153) (lf 8043645190834743672856) (lf 111063962566726) (lf 7583834153)) (node (lf 102158438020456222141603906) (lf 8265123229802647207990) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279995991999184976) (lf 1044940126843371540) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 954848893111279762) (lf 3252619) (lf 8117477200926966628372) (lf 954848893111279762)) (node (lf 12953526425) (lf 7822257242551085383708) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608357357895706) (lf 8265123235300205346880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259515496) (lf 122609640030268) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85837127537679366701088780) (lf 119859854393384) (lf 107763548586026) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 1116988373152940072) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450695200) (lf 1135030259721961548) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 15571083368) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 9002956938666584981512) (lf 1409359877)) (node (lf 126456052375686) (lf 1080987068958376032) (lf 1062957271447273532) (lf 126456052375686)) (node (lf 51132458639373) (lf 9150449847353957941294) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 9127583752) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723147) (lf 3424597) (lf 8707908114877520871436) (lf 5301723147)) (node (lf 133602945163411) (lf 1008889885857775640) (lf 127556905664586) (lf 133602945163411)) (node (lf 8929188018558074372242) (lf 9298059835337991585850) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 1004403883382341674) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 3359103) (lf 8707854076080038838292) (lf 31337759301653)) (node (lf 855786745484361882) (lf 7822320292945868685340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555817037) (lf 1117002666804346952) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056315) (lf 13154902084) (lf 2056315) (lf 2056315))) (node (node (lf 990878240020267148) (lf 1135014320159031342) (lf 828760193340211250) (lf 990878240020267148)) (node (lf 118211393151111) (lf 1116994970222805032) (lf 118211393151111) (lf 118211393151111)) (node (lf 876611) (lf 9298140911126400680014) (lf 876611) (lf 876611)) (node (lf 8658067569) (lf 630578718649188360) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208417415) (lf 3244349) (lf 9002677717688710758412) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 819738698689347608) (lf 15838576700) (lf 10994736874783047434250)) (node (lf 131405532717199) (lf 9298140893534214635566) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788191944845590604) (lf 9396019212) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10035389081661311385608) (lf 3375457) (lf 8560054943508725055508) (lf 10035389081661311385608)) (node (lf 65424767508531) (lf 8265105198911463276568) (lf 127557442535506) (lf 65424767508531)) (node (lf 121510330785989) (lf 7600959383852160712768) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 1004410480989077554) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 828750302635278484) (lf 954846689523949592) (lf 91264834306086) (lf 828750302635278484)) (node (lf 516143) (lf 8855364982673246896156) (lf 516143) (lf 516143)) (node (lf 51132995575837) (lf 8265123239698251857992) (lf 51132995575837) (lf 51132995575837)) (node (lf 70926889558125) (lf 1062972120894373958) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1826977) (lf 1135014320964337722) (lf 8707908135768241799218) (lf 1826977)) (node (lf 57729796874249) (lf 1117002666804314152) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 9150593983432754987092) (lf 7449944167) (lf 7449944167)) (node (lf 17248952513) (lf 8559955857719852957704) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 109961364447366) (lf 3162439) (lf 909804095509331980) (lf 109961364447366)) (node (lf 1433647) (lf 7822239225953552613400) (lf 990899676335702084) (lf 1433647)) (node (lf 7583965263) (lf 9298023804341949300790) (lf 7583965263) (lf 7583965263)) (node (lf 16175194343) (lf 122605479100436) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3342697) (lf 9932603412) (lf 1220629)) (node (lf 35737953558569) (lf 1080949679992406044) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104422856248672278) (lf 7822347334334842257472) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 909832140437930040) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 1080971123422527516) (lf 120957419880486) (lf 12550627467)) (node (lf 614467) (lf 9298140883638609985564) (lf 614467) (lf 614467)) (node (lf 9298167940976811344028) (lf 981901273039798348) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664527069) (lf 1564752) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270361) (lf 116561319460940) (lf 107764488110136) (lf 270361)) (node (lf 50033081278475) (lf 1008922871206674472) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 9298167939321234718810) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 828737102253850632) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 9002893888271801679880) (lf 155655)) (node (lf 30239724199943) (lf 1080980466318344227) (lf 129754720993336) (lf 30239724199943)) (node (lf 59928551710789) (lf 8855256906177794457646) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465800) (lf 860280996443275272) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5167489035) (lf 3440975) (lf 9395896332) (lf 5167489035)) (node (lf 1466419) (lf 9298023787849274884120) (lf 120959567364166) (lf 1466419)) (node (lf 120410953392339) (lf 9298276005921082507318) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 1099000914557960212) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838921751) (lf 3449251) (lf 9932767252) (lf 5838921751)) (node (lf 1116998273120780440) (lf 9297996768450533867548) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 121510733373595) (lf 8855446067257749012544) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 120952655151164) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736230924) (lf 131948912074792) (lf 111062083518506) (lf 85837127663781805736230924)) (node (lf 47834057990151) (lf 900819985864507432) (lf 47834057990151) (lf 47834057990151)) (node (lf 140752589668572) (lf 7896161339924160348238) (lf 140752589668572) (lf 140752589668572)) (node (lf 2056439) (lf 16376127604) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 134149546344456) (lf 4630683653)) (node (lf 7046766631) (lf 1135039060579942512) (lf 13556596796) (lf 7046766631)) (node (lf 100344237589254090412032012) (lf 927837185985052718) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1004384090159480844) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3473751) (lf 747678907372978196) (lf 11745222795)) (node (lf 16443187379) (lf 7822347312344609701912) (lf 14093533264) (lf 16443187379)) (node (lf 51132995625029) (lf 8265069188806141919290) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 1004418177033715754) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330428900450345598996) (lf 3506559) (lf 9003074038853966594068) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 9298059818845317169180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605909) (lf 8265069196502723313736) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 1044942878508122180) (lf 16980599027) (lf 16980599027))) (node (node (lf 778273) (lf 927848737836482614) (lf 945853783786094642) (lf 778273)) (node (lf 8486466154191170060422) (lf 927847081589604392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892547) (lf 9150666037728258162766) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 7748263089678137262088) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1122313) (lf 3375425) (lf 8707610877302113878028) (lf 1122313)) (node (lf 15772016811) (lf 83567984312344) (lf 1062977062656868412) (lf 15772016811)) (node (lf 1071978770998050958) (lf 9298239972726016966702) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980484331) (lf 1062926485121916940) (lf 16980484331) (lf 16980484331))) (node (node (lf 3422724115) (lf 3490145) (lf 7453286327881157722132) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 9150566928849641881624) (lf 9003056058540317540434) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 8265042170506912530496) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 122607492530226) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 882796791798988838) (lf 1269787)) (node (lf 1564847) (lf 8043735265026314502172) (lf 1564847) (lf 1564847)) (node (lf 123709890978005) (lf 8855446071655795523656) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329235005) (lf 1004418179181199434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826971) (lf 954870336271843392) (lf 891813885987225656) (lf 1826971)) (node (lf 110514274869385) (lf 117653516156968) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 8265123247394833252438) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 7231889363602151653384) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885787659) (lf 3293511) (lf 1062926485121630220) (lf 2885787659)) (node (lf 131403384971431) (lf 9150404799263056248856) (lf 115461874925636) (lf 131403384971431)) (node (lf 62128917192781) (lf 954863182198439990) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 1004411578487455764) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981044251920580612) (lf 3309933) (lf 7305793440084505690132) (lf 10182981044251920580612)) (node (lf 66524279136297) (lf 7084333436405832597532) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116066455) (lf 8855365002464456196160) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 12348809272) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 95662008287272) (lf 8707908129171172032550) (lf 1286173)) (node (lf 1663171) (lf 9298239962830412316700) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 1135023662652096588) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 134155384815696) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 794657) (lf 131948912148515) (lf 9002893914660080746552) (lf 794657)) (node (lf 99740291233316286277107722) (lf 981902372551442472) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500755017) (lf 9150666047623862812768) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178773) (lf 891787497708158984) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 111059801817096) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1135023667417153620) (lf 8707908139066776682552) (lf 88859811120682653817520134)) (node (lf 59928551710733) (lf 7379562416274619760686) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549880520) (lf 105012487749640) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 9887797112474035109892) (lf 3211601) (lf 1098955282677628940) (lf 9887797112474035109892)) (node (lf 11289920813158002606098) (lf 7896107267041817853976) (lf 9003002008747719229510) (lf 11289920813158002606098)) (node (lf 120410819158163) (lf 7822284280641524072506) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663525096) (lf 1004413778718703654) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14429659287) (lf 3219847) (lf 1098959680724140052) (lf 14429659287)) (node (lf 67624059232307) (lf 7822284264148849655836) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407790235) (lf 9298239982621621616704) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905641238713) (lf 129757338239036) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88521223348365) (lf 136352529055784) (lf 115460130095146) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 1080963973643681832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140752589668512) (lf 8043744299713359953998) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023663) (lf 1062972122370768988) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617368583) (lf 3522871) (lf 6272559594774731063308) (lf 2617368583)) (node (lf 3825541129) (lf 6862891440528599253016) (lf 120952453726268) (lf 3825541129)) (node (lf 44535523139655) (lf 8043708253324154880046) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023324234301610) (lf 882810539720867852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892968591) (lf 3391835) (lf 9002758786880050085908) (lf 13892968591)) (node (lf 1515669) (lf 9150512885654113337368) (lf 15570108496) (lf 1515669)) (node (lf 46734814781461) (lf 8265105217603160948794) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 1004423674591936554) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462613) (lf 878287699444989976) (lf 97867675353126) (lf 101715094462613)) (node (lf 68723839311901) (lf 981870486714155036) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718605853) (lf 8043735289215570313288) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 1062972120760156228) (lf 16846315739) (lf 16846315739))) (node (node (lf 778267) (lf 1135014320695902262) (lf 8707746006181656166450) (lf 778267)) (node (lf 57729259987013) (lf 1008911876090232872) (lf 57729259987013) (lf 57729259987013)) (node (lf 133056612319426) (lf 8265105231896812109908) (lf 133056612319426) (lf 133056612319426)) (node (lf 17249050873) (lf 8707493781512778776584) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4899151881) (lf 3522881) (lf 7231952416195958210572) (lf 4899151881)) (node (lf 102816082649227) (lf 1080947480969150488) (lf 108864805060676) (lf 102816082649227)) (node (lf 53331750412365) (lf 9297996782744185028662) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211051) (lf 1004393986301149204) (lf 7584211051) (lf 7584211051))) (node (node (lf 10134659219) (lf 3228003) (lf 8560090972305744085012) (lf 10134659219)) (node (lf 135802102669479) (lf 819740897712603164) (lf 129757942218856) (lf 135802102669479)) (node (lf 134705007206549) (lf 927847081589702720) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549845) (lf 14966734898) (lf 16980549845) (lf 16980549845))) (node (node (lf 6107127827) (lf 878301993364799516) (lf 9002893904764476096550) (lf 6107127827)) (node (lf 106115624272032) (lf 9298113862040845713436) (lf 106115624272032) (lf 106115624272032)) (node (lf 121510733455517) (lf 954876376337989708) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 990902975072010314) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564815) (lf 1080969471201902627) (lf 12348522552) (lf 1564815)) (node (lf 110514207752328) (lf 136347495530536) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040927463) (lf 8855446079352376918102) (lf 16040927463) (lf 16040927463)) (node (lf 3318163) (lf 8560054936911655288840) (lf 3318163) (lf 3318163)))) (node (node (node (lf 80396297311661228071944203) (lf 3490121) (lf 107761535320076) (lf 80396297311661228071944203)) (node (lf 1071961176664227982) (lf 837753098675372056) (lf 127556503011396) (lf 1071961176664227982)) (node (lf 6510223433) (lf 1135007169977614390) (lf 6510223433) (lf 6510223433)) (node (lf 8855513644349823500462) (lf 945860935041040404) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268876947) (lf 3482023) (lf 107762072190996) (lf 10268876947)) (node (lf 66524816023577) (lf 6863008536317934354460) (lf 66524816023577) (lf 66524816023577)) (node (lf 1108007568553853078) (lf 8855392024062220468288) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 1062950674377728056) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18143888187405) (lf 107215269134376) (lf 828755793951522858) (lf 18143888187405)) (node (lf 97926681115943860034904130) (lf 864786790262095912) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778319) (lf 1117010363385823308) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 1044950569250971730) (lf 1056879) (lf 1056879))) (node (node (lf 15100813469) (lf 136347495530563) (lf 8117477220718175928376) (lf 15100813469)) (node (lf 129206509461643) (lf 1008926169741606952) (lf 129206509461643) (lf 129206509461643)) (node (lf 66527500738601) (lf 105013293342740) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293461) (lf 990866690986704904) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597579) (lf 3260715) (lf 1044909887320621064) (lf 1597579)) (node (lf 127005875298439) (lf 1135024766928781398) (lf 107757508788284) (lf 127005875298439)) (node (lf 59929625501773) (lf 7896071250339426730030) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315742763) (lf 1004410478170505224) (lf 7315742763) (lf 7315742763))) (node (node (lf 122887) (lf 3277139) (lf 127552744914956) (lf 122887)) (node (lf 16308953267) (lf 927825091357147160) (lf 1044946171204337738) (lf 16308953267)) (node (lf 133605092909203) (lf 8855301948771138011194) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332403) (lf 14966636582) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642887) (lf 3441021) (lf 120956211920916) (lf 14429642887)) (node (lf 94902964506261946789871642) (lf 8855301932278463594524) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029609626) (lf 963880277192048712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153058410315284664) (lf 909834889686761540) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 720662262378037388) (lf 878307492130979886) (lf 134151828045866) (lf 720662262378037388)) (node (lf 127008023060679) (lf 900822184887795752) (lf 127008023060679) (lf 127008023060679)) (node (lf 827427) (lf 9298122896727891165262) (lf 827427) (lf 827427)) (node (lf 1958079) (lf 1099005865245966440) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 666609716033650700) (lf 11208302727)) (node (lf 1400875) (lf 7822122132363240767512) (lf 14093533244) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 8855392014166615818286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623630630988) (lf 1004413776973873164) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 106505) (lf 3539291) (lf 765693305882492948) (lf 106505)) (node (lf 134152768077972) (lf 8855392002071987912728) (lf 1062977062656868432) (lf 134152768077972)) (node (lf 64327672045589) (lf 9298167921729048674362) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724918087124272316500) (lf 1099000916034355242) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 101715094446217) (lf 878307490654584856) (lf 101166210285606) (lf 101715094446217)) (node (lf 1564735) (lf 1134992876326453276) (lf 1564735) (lf 1564735)) (node (lf 68725987057741) (lf 8043744296414825070664) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846119099) (lf 13289119814) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 954870335869190202) (lf 1062947375842721842) (lf 1319067)) (node (lf 57729259986953) (lf 109956263641128) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 8265123246295321624660) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 666607517010395144) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 110511187370119) (lf 3227973) (lf 8117396131735627300876) (lf 110511187370119)) (node (lf 1941675) (lf 7822203197156533583896) (lf 111063828348996) (lf 1941675)) (node (lf 62127843434569) (lf 8043645207327418089526) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 860285395295158292) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 3178857) (lf 101165002326036) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 85767007567900) (lf 9003074085033454960744) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 1008911876090331200) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 105015708975160) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 927848736091652124) (lf 1044926379995037734) (lf 12550643867)) (node (lf 1153027620231119008) (lf 9150548916650155622428) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103322218653) (lf 1080977167783411788) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 1062960569982378058) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830105) (lf 1135014321366990912) (lf 1098979471933276216) (lf 2214830105)) (node (lf 127556839309448) (lf 1008919572671741992) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040911047) (lf 9298239994716249522262) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 801715505831755784) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624254603) (lf 3293515) (lf 9002893890470824935436) (lf 13624254603)) (node (lf 532527) (lf 864774696439644184) (lf 9003002007648207601732) (lf 532527)) (node (lf 1728595) (lf 9150512902146787754038) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 14966489108) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537345173) (lf 3228021) (lf 108861583835156) (lf 10537345173)) (node (lf 12416639129) (lf 9150404801462079504412) (lf 12416639129) (lf 12416639129)) (node (lf 67626072694859) (lf 8265105220901695832128) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926621122665) (lf 107758515421244) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 51129237020685) (lf 113254932480035) (lf 882798990016872490) (lf 51129237020685)) (node (lf 97926681115943859833552900) (lf 954858784151683112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 1117012562409111628) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 14967079004) (lf 974959) (lf 974959))) (node (node (lf 1008911880453062808) (lf 963883583041880142) (lf 12348686392) (lf 1008911880453062808)) (node (lf 1053955576127045770) (lf 1080987063388209192) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500509225) (lf 107764958093380) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490073) (lf 7305793433487435923464) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 8117450172732132589576) (lf 155653)) (node (lf 30239724216359) (lf 963886881576763476) (lf 9002956965054864048184) (lf 30239724216359)) (node (lf 59928820162635) (lf 1135043453861691432) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404873) (lf 129755190755423) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624500363) (lf 3539277) (lf 8117477196528920117260) (lf 13624500363)) (node (lf 925737) (lf 8265006119719660945432) (lf 13288210502) (lf 925737)) (node (lf 102158438002440724053245970) (lf 9150593966940080570422) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107241) (lf 1044916484390510612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 3375481) (lf 8560199058696801173524) (lf 1237015)) (node (lf 16711688377) (lf 8264979100320919928860) (lf 16711688377) (lf 16711688377)) (node (lf 121510733439179) (lf 8855419045659984740416) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943288) (lf 1564732) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280084) (lf 123151745089571) (lf 8560172049193664806954) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 1135002771930857512) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194929471084095471648) (lf 1117024657037197388) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 15839256684) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3227955) (lf 120955406614536) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1117015865977405536) (lf 1098986069003108412) (lf 1035927981531652230)) (node (lf 59928551661581) (lf 9298023799943902789678) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 14966390792) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154239495) (lf 3359063) (lf 6567788569145960087572) (lf 3154239495)) (node (lf 1089973376620322962) (lf 1080947480969445400) (lf 129755928952906) (lf 1089973376620322962)) (node (lf 8929206032956583854226) (lf 1080966172667117626) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 882810541734133802) (lf 16443662515) (lf 16443662515))) (node (node (lf 31338296188949) (lf 3383707) (lf 9003001981259928535060) (lf 31338296188949)) (node (lf 1126004372998078634) (lf 7896107269240841109532) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725987057755) (lf 7822347338732888768584) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 13154115652) (lf 8389615707) (lf 8389615707))) (node (node (lf 990879889489035404) (lf 878304194132918326) (lf 101167015591986) (lf 990879889489035404)) (node (lf 8486466157489772093634) (lf 1135009369000722472) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 106994141370981130044981282) (lf 8855446074954330406990) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 7231754255613330292744) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355901063) (lf 3277117) (lf 7231871351402665394188) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 837753097467265048) (lf 16375513148) (lf 10994736881380117200906)) (node (lf 131405532684431) (lf 8855446057362144362542) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314358860) (lf 14966423564) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1204243) (lf 3408225) (lf 8707628896098669903892) (lf 1204243)) (node (lf 31339772698647) (lf 8855401009271242670104) (lf 129756465823826) (lf 31339772698647)) (node (lf 134705007206611) (lf 7822320312737077985344) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114419) (lf 891817741525762098) (lf 16712114419) (lf 16712114419))) (node (node (lf 828746454143238280) (lf 954870333587488792) (lf 11140562982) (lf 828746454143238280)) (node (lf 1581247) (lf 9150512887853136592924) (lf 1581247) (lf 1581247)) (node (lf 68725718556701) (lf 8855419050058031251528) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558077) (lf 1098987173548294214) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1269911) (lf 900827140743299136) (lf 9003056040948131495986) (lf 1269911)) (node (lf 12101532530700077023240) (lf 1135017065582231592) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7986815079) (lf 9298167936022699835476) (lf 7986815079) (lf 7986815079)) (node (lf 17248821441) (lf 9002677715489687502856) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13423018121) (lf 3211591) (lf 76971183144972) (lf 13423018121)) (node (lf 3154468903) (lf 8043600154838469885976) (lf 1044942872669454404) (lf 3154468903)) (node (lf 53331750395977) (lf 8043681236124437119030) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194319) (lf 882810540257738772) (lf 16175194319) (lf 16175194319))) (node (node (lf 46731190542357) (lf 3178861) (lf 990873288056471572) (lf 46731190542357)) (node (lf 35737953558553) (lf 1116978477548240924) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104422856248573974) (lf 7896134310629814681664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 1004413779926663224) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 1116999920441557020) (lf 127554489745446) (lf 14698111115)) (node (lf 680003) (lf 9150593952646429409308) (lf 680003) (lf 680003)) (node (lf 1135030266232520860) (lf 1008922871206674508) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 778320) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346521) (lf 117660831105100) (lf 8117450199120411656248) (lf 4362346521)) (node (lf 99740291233317385855918146) (lf 1080980466318344232) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9076870068535266164902) (lf 9150666044325327929434) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 828737103596027912) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3473695) (lf 891787498379329544) (lf 155659)) (node (lf 56628540137479) (lf 1080980466318344259) (lf 134152767569976) (lf 56628540137479)) (node (lf 42336231399437) (lf 7084387489496965791790) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549880550) (lf 860285394489851912) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 42333143932939) (lf 3457359) (lf 990868890010124300) (lf 42333143932939)) (node (lf 32439284424723) (lf 900803493458673688) (lf 127556637229126) (lf 32439284424723)) (node (lf 133605092925651) (lf 7379562422871689527354) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507124990184) (lf 1004396186532397094) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10268893331) (lf 3506553) (lf 990873288056635412) (lf 10268893331)) (node (lf 1531963) (lf 7379562406379015110684) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 9150593972437638709312) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456441) (lf 122610311200828) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86322065875085) (lf 131954482479144) (lf 11409162282) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 100060658843688) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 123709958095008) (lf 8043735292514105196622) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056431) (lf 16375513183) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3359031) (lf 8707854069482969071624) (lf 1105927)) (node (lf 31338833174537) (lf 1135043458626453624) (lf 990902974870536252) (lf 31338833174537)) (node (lf 100344827939109294114947084) (lf 1008901980485681198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250187) (lf 1004400582834143244) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3490135) (lf 91269397528596) (lf 13892706443)) (node (lf 1466517) (lf 7896134288639582126104) (lf 990907372917112912) (lf 1466517)) (node (lf 64327672045651) (lf 8855392020763685584954) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 12819185706) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428900450345598984) (lf 107215269134371) (lf 93469628776486) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 927827290380402716) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 9150512912042392404040) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 1044942872669577284) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 954870335600754742) (lf 11945869362) (lf 221207)) (node (lf 8486466157489704943750) (lf 954868679756480552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 9298239990318203011150) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 76974940848136) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1677795335) (lf 3408193) (lf 9002758782482003574796) (lf 1677795335)) (node (lf 12550758539) (lf 927825091356852248) (lf 1099005860212703292) (lf 12550758539)) (node (lf 1071978770998018190) (lf 7084387493895012302902) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980517101) (lf 1062972117002059788) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570207763) (lf 3514795) (lf 801722102901522452) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 9150593950447406153752) (lf 127558113624156) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 8855337980866691924032) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 1004418177570586674) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1946378251) (lf 1080971123154092056) (lf 107763280150566) (lf 1946378251)) (node (lf 1581121) (lf 8265096193911231774748) (lf 1581121) (lf 1581121)) (node (lf 139103322218715) (lf 9150593976835685220424) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 13557555274) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237135) (lf 963877535526600768) (lf 909828284765143096) (lf 1237135)) (node (lf 128106595147913) (lf 119852807847976) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 8855419057754612645974) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 765686708812726280) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033271307) (lf 3342663) (lf 7453367388276404027404) (lf 5033271307)) (node (lf 855780147877691534) (lf 9297978751853001097240) (lf 8117513256112264724548) (lf 855780147877691534)) (node (lf 6510223437) (lf 1008906378532192310) (lf 6510223437) (lf 6510223437)) (node (lf 16040911055) (lf 909832138022010900) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981046450943836164) (lf 3342701) (lf 7453367392674450538516) (lf 10182981046450943836164)) (node (lf 66524279136281) (lf 8264925057125391384604) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108007568553951430) (lf 9150512907644345892928) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 14966784056) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 107214061027368) (lf 9003056034351061729318) (lf 15944730714125)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 981902372551442508) (lf 794719) (lf 794719)) (node (lf 1139548161054703836) (lf 14094426194) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6510092321) (lf 131948912148547) (lf 108863999754296) (lf 6510092321)) (node (lf 99740291233317385788735498) (lf 1008923970718318632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 9298240000213807661152) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195157) (lf 74772159889416) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 8707773004689676255240) (lf 1204359)) (node (lf 100617059360903) (lf 981902379597906006) (lf 9003074058645175894072) (lf 100617059360903)) (node (lf 51132727140421) (lf 864786791067549742) (lf 51132727140421) (lf 51132727140421)) (node (lf 1925227) (lf 74773166522376) (lf 1925227) (lf 1925227))) (node (node (lf 10537246859) (lf 3162451) (lf 115458116829196) (lf 10537246859)) (node (lf 11289920815357025861650) (lf 8043681219631762702360) (lf 945866977925791818) (lf 11289920815357025861650)) (node (lf 133604958691475) (lf 7896071256936496496698) (lf 133604958691475) (lf 133604958691475)) (node (lf 1990771) (lf 1004418176765280294) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 3375485) (lf 115458653700116) (lf 12282159251)) (node (lf 67624059232299) (lf 7896071240443822080028) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675210) (lf 9298276011418640646208) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 134155384815676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506840682645) (lf 138551552344104) (lf 120957688315946) (lf 121506840682645)) (node (lf 118211393167559) (lf 1116992771199516712) (lf 118211393167559) (lf 118211393167559)) (node (lf 843877) (lf 8265105228598277226574) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 1099000919389798492) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 6567707499954620760076) (lf 4765048839)) (node (lf 7046897705) (lf 7084252369413516525592) (lf 127550328799292) (lf 7046897705)) (node (lf 61028331806735) (lf 8265069182209072152622) (lf 61028331806735) (lf 61028331806735)) (node (lf 1941613) (lf 882782499154460684) (lf 1941613) (lf 1941613))) (node (node (lf 927837190347636870) (lf 3440987) (lf 6567806583544469602324) (lf 927837190347636870)) (node (lf 2007225) (lf 9298086838244058185752) (lf 15838576720) (lf 2007225)) (node (lf 64327135158293) (lf 9298122885732774887482) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 1044940128319766570) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 101715094462601) (lf 107212584583192) (lf 828753594928267302) (lf 101715094462601)) (node (lf 1423205656265465914) (lf 1008892084881031196) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 53332555767885) (lf 8265096218100487585864) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846315707) (lf 1098986074036666436) (lf 16846315707) (lf 16846315707))) (node (node (lf 188431) (lf 878307492936286266) (lf 11946033202) (lf 188431)) (node (lf 40136939708425) (lf 1080969471201902632) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 8855401042256591503444) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 6567707497755597504520) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4899282953) (lf 3547567) (lf 7453313345080875483148) (lf 4899282953)) (node (lf 129205167055019) (lf 1116976278524985368) (lf 8560181070686570725444) (lf 129205167055019)) (node (lf 62127843434573) (lf 7379562420672666271798) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 860280997248581652) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 3260771) (lf 8707664924895688933396) (lf 10403094675)) (node (lf 135801968418983) (lf 837755296490520604) (lf 134155988795496) (lf 135801968418983)) (node (lf 134704470204565) (lf 954868679756578880) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135043461982863572) (lf 1044940128856637490) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6107389979) (lf 878307490923020316) (lf 108862791794726) (lf 6107389979)) (node (lf 140750441922744) (lf 8043744272225569259548) (lf 140750441922744) (lf 140750441922744)) (node (lf 139103053766813) (lf 963883575726948428) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 1004423676739420234) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826959) (lf 1080969471201927232) (lf 990893079265771576) (lf 1826959)) (node (lf 1044945627757707400) (lf 138546787221544) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577798375) (lf 9150593984532266614870) (lf 16577798375) (lf 16577798375)) (node (lf 3326211) (lf 8707628889501600137224) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597722763) (lf 3162443) (lf 8117450174931155845132) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 7822257240352062128152) (lf 129755526299716) (lf 8781505959233624260750)) (node (lf 7583965257) (lf 7896134305132256542774) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 1004418175557320724) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235091) (lf 3506545) (lf 8117450179329202356244) (lf 117108257235091)) (node (lf 66524279021593) (lf 7084369465202851627036) (lf 66524279021593) (lf 66524279021593)) (node (lf 9076798001593970114710) (lf 9150539929242110165056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1062972119954849848) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477269) (lf 109964249595944) (lf 828755795293700138) (lf 33537319477269)) (node (lf 97926090784102505085681668) (lf 900815587817930792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843423) (lf 1135024762163740748) (lf 1843423) (lf 1843423)) (node (lf 1056863) (lf 1062972121699680338) (lf 1056863) (lf 1056863))) (node (node (lf 12953329817) (lf 136352529055820) (lf 8707773031077955321912) (lf 12953329817)) (node (lf 129207314768011) (lf 1080983764853276712) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528037642313) (lf 105015306608690) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 1044909887320457224) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1098953083654373384) (lf 1597587)) (node (lf 100067236438150) (lf 1008926176385433690) (lf 945863679390810172) (lf 100067236438150)) (node (lf 51132727140365) (lf 8043645202929371578414) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449960491) (lf 891817738707189768) (lf 7449960491) (lf 7449960491))) (node (node (lf 385039) (lf 3293523) (lf 129751768203276) (lf 385039)) (node (lf 12550824083) (lf 954846689524023320) (lf 1062960569982255178) (lf 12550824083)) (node (lf 133605361344659) (lf 9150449853951027707962) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 1062972118746890278) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 3473789) (lf 127553281785876) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 9150449837458353291292) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 981894675969966152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1121531563521933496) (lf 909834883244310596) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117288054694580748428) (lf 900827139535339566) (lf 8707908131370195288106) (lf 8117288054694580748428)) (node (lf 118210990497927) (lf 102259682132008) (lf 118210990497927) (lf 118210990497927)) (node (lf 876647) (lf 8265123242996786741326) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 1099008066416705644) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 7748299120674179547148) (lf 13355786375)) (node (lf 32438747488267) (lf 7895909108658213191704) (lf 1098993765584617532) (lf 32438747488267)) (node (lf 100949364644900102929432590) (lf 9150539919346505515054) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 76971183169548) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5435924489) (lf 3195229) (lf 7748398204264028389396) (lf 5435924489)) (node (lf 1499191) (lf 9150539907251877609496) (lf 1099005860212703312) (lf 1499191)) (node (lf 64327135043605) (lf 9298239979323086733370) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 1004403883919212594) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 101715631349897) (lf 107212584878104) (lf 8707691956389057855526) (lf 101715631349897)) (node (lf 532543) (lf 7896134290838605381660) (lf 532543) (lf 532543)) (node (lf 53332555702301) (lf 8265105225299742343240) (lf 53332555702301) (lf 53332555702301)) (node (lf 9298289549712696230074) (lf 13288333382) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 981891933633462330) (lf 127555295051826) (lf 1319063)) (node (lf 57729796874309) (lf 963880277192015912) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 8855419056655101018196) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 7748299118475156291592) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10201669766) (lf 3260741) (lf 8560117989505461846028) (lf 10201669766)) (node (lf 15906201741) (lf 8855220865286147522584) (lf 8560199085085080240196) (lf 15906201741)) (node (lf 5436465225) (lf 8265006136212335362102) (lf 5436465225) (lf 5436465225)) (node (lf 7449927727) (lf 1004400583371014164) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 3211625) (lf 9002839851673342902292) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 954848888546983964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 1080969471202000960) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798647) (lf 882810542673657912) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698127515) (lf 954870333855924252) (lf 1062940778772955174) (lf 14698127515)) (node (lf 1597507) (lf 9298122869240100470812) (lf 1597507) (lf 1597507)) (node (lf 139103053717661) (lf 1117005965339246668) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719085) (lf 1062972121162809418) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270365) (lf 1080973869248479267) (lf 7453367412465659838520) (lf 270365)) (node (lf 1663051) (lf 1080977167783411752) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 9298276023513268551766) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 97865662087176) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11476787339) (lf 3342667) (lf 891789697402585100) (lf 11476787339)) (node (lf 7583834159) (lf 7600923333064909127704) (lf 8707908145663846449220) (lf 7583834159)) (node (lf 50033618231379) (lf 8855392018564662329398) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584194665) (lf 990896931314827284) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108525703317) (lf 3277173) (lf 8707754996888236507156) (lf 117108525703317)) (node (lf 16711622839) (lf 9297978754052024352796) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 8855401031261475225664) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926621122617) (lf 122608700391484) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 51131384569877) (lf 113262784528424) (lf 11408998442) (lf 51131384569877)) (node (lf 116561655931074) (lf 963865983540641832) (lf 116561655931074) (lf 116561655931074)) (node (lf 1843297) (lf 1135026961187029068) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 15570108479) (lf 974943) (lf 974943))) (node (node (lf 319523) (lf 1008919579315667022) (lf 990893079265935416) (lf 319523)) (node (lf 1053962173196812426) (lf 1117015860944044072) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 108807751488355205487820872) (lf 115461539487826) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375389) (lf 7453367386077380771848) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 8560172030501967134728) (lf 286725)) (node (lf 30239321546759) (lf 981901280086278228) (lf 120958627840056) (lf 30239321546759)) (node (lf 44535388921869) (lf 7084369475098456277038) (lf 44535388921869) (lf 44535388921869)) (node (lf 136904835915977) (lf 860268901815189512) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 8707773006888699510796) (lf 7453250302387237781643)) (node (lf 925761) (lf 8855301930079440338968) (lf 990900775847329862) (lf 925761)) (node (lf 102158438020455122562727954) (lf 9150666024534118629430) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419347177) (lf 1062930883168428052) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691192343) (lf 3408249) (lf 8707773011286746021908) (lf 3691192343)) (node (lf 16711622809) (lf 8855274910680699322396) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 9150566950839874437184) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515448) (lf 778300) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280076) (lf 123158389325864) (lf 8707746001783609655338) (lf 85837127663781805736280076)) (node (lf 43435608825863) (lf 837769590141796392) (lf 43435608825863) (lf 43435608825863)) (node (lf 12987084341976450596896) (lf 1135039055815114828) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105567) (lf 15838576735) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 127552476479496) (lf 1409392645)) (node (lf 3825541159) (lf 1135030264486920288) (lf 108857020432444) (lf 3825541159)) (node (lf 59929625468941) (lf 8043681231726390607918) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726059) (lf 1044940126038065160) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723143) (lf 3408215) (lf 6789149498030877360148) (lf 5301723143)) (node (lf 1515699) (lf 1116976278525280280) (lf 134153975529546) (lf 1515699)) (node (lf 8929206034056095482002) (lf 1116994970222952506) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 1004410480452206634) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 3408255) (lf 8707908119275567382548) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 8265042150715703230492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555816989) (lf 7896134315027861192776) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 14966882372) (lf 8389615675) (lf 8389615675))) (node (node (lf 270363) (lf 878307492667850806) (lf 882803388063383602) (lf 270363)) (node (lf 7896134315035445444742) (lf 900825483422728232) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925351) (lf 9150593980134220103758) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 7453115184498247565320) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13356032135) (lf 3326269) (lf 747674509326467084) (lf 13356032135)) (node (lf 12550791339) (lf 864774695634141208) (lf 1062970465587003452) (lf 12550791339)) (node (lf 1071978770998051014) (lf 9298167915131978907694) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091627) (lf 1004423672578670604) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1543675923) (lf 3440993) (lf 7231925398996240449556) (lf 1543675923)) (node (lf 30239992635415) (lf 9150548914451132366872) (lf 134154512400466) (lf 30239992635415)) (node (lf 121510330785941) (lf 7896107289032050409536) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664576213) (lf 1004411580500721714) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 828750302635278472) (lf 963877532842246168) (lf 1044926379994873894) (lf 828750302635278472)) (node (lf 1564859) (lf 9298086840443081441308) (lf 1564859) (lf 1564859)) (node (lf 68725718491165) (lf 9150566955237920948296) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727329366109) (lf 122609103142986) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269903) (lf 107215269232704) (lf 9003074055346641010738) (lf 1269903)) (node (lf 12101532530700077006856) (lf 113254932774952) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274567) (lf 9150666041026793046100) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 91268592222216) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1138699) (lf 3227975) (lf 9395732492) (lf 1138699)) (node (lf 3154468879) (lf 8264961083723387158552) (lf 1062957271447371844) (lf 3154468879)) (node (lf 62127843418185) (lf 9150485880549023481910) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 882786897200971796) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182728842672787832836) (lf 3244397) (lf 1062930883168141332) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 1134992876326158364) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164807) (lf 8043708263219759530048) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 945860937456959544) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 1135014318951071772) (lf 129753513033766) (lf 14698373275)) (node (lf 1614019) (lf 9298167905236374257692) (lf 1614019) (lf 1614019)) (node (lf 1135028616763703452) (lf 1080980466318344268) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606975724) (lf 1826896) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6509830169) (lf 119859854393420) (lf 8560172056890246201400) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 1117009263874179112) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 9298239996915272777818) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 101164197019656) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 548875) (lf 3490079) (lf 108860778528776) (lf 548875)) (node (lf 88859811120685952419553314) (lf 1080980471888609364) (lf 8707854095871248138296) (lf 88859811120685952419553314)) (node (lf 59929625469003) (lf 8855274920576303972398) (lf 59929625469003) (lf 59929625469003)) (node (lf 131957033582792) (lf 860288693024784392) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5167489029) (lf 3490127) (lf 1044912086343876620) (lf 5167489029)) (node (lf 63225878470707) (lf 7600959361861928157208) (lf 129755660517446) (lf 63225878470707)) (node (lf 118211795902611) (lf 864793388137316410) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541484) (lf 1004400584578973734) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268893319) (lf 3539321) (lf 1044916484390387732) (lf 10268893319)) (node (lf 33539064487979) (lf 864776895462899740) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 9298167925027583557696) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283625) (lf 127556167467068) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230805) (lf 136347495235619) (lf 990885382684540970) (lf 121506572230805)) (node (lf 98530627489893313900199942) (lf 927841584031383592) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564941984) (lf 8265096221399022469198) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 16376389748) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 9003001974662858768392) (lf 2617319431)) (node (lf 57728185999399) (lf 702645107438092312) (lf 1062960569982206012) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 1080959575597350958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 1004403881369075724) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3539287) (lf 8560036929110215540756) (lf 11745222791)) (node (lf 2007219) (lf 8043708241229526974488) (lf 1062964968028782672) (lf 2007219)) (node (lf 51132995624981) (lf 9298113878533520130106) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 11409285162) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330428900450345582600) (lf 13086851107) (lf 9002776811174164250662) (lf 10330428900450345582600)) (node (lf 68723839311931) (lf 954848888547278876) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605901) (lf 9298086864632337252424) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 1062957277017636932) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 1008913531129298998) (lf 1062947375842558002) (lf 221199)) (node (lf 1646665) (lf 963875879145439272) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 9298276019115222040654) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 8117197971152999383048) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1677795333) (lf 3440961) (lf 93467883945996) (lf 1677795333)) (node (lf 15772115115) (lf 954846689523728408) (lf 1099008059235991612) (lf 15772115115)) (node (lf 8781650092016033906830) (lf 837769591349788726) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573168874) (lf 1098983321835044876) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 3422773267) (lf 3539297) (lf 7748434233061047418900) (lf 3422773267)) (node (lf 101717107957927) (lf 9150666008041444212760) (lf 129757136912476) (lf 101717107957927)) (node (lf 134705007206597) (lf 9150485886046581620800) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980582645) (lf 12819251250) (lf 16980582645) (lf 16980582645))) (node (node (lf 3959660571) (lf 1135014318682636312) (lf 8560172046994641551398) (lf 3959660571)) (node (lf 4362575929) (lf 8855392004271011168284) (lf 4362575929) (lf 4362575929)) (node (lf 123709890977949) (lf 9298167929425630068808) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419804) (lf 13556768842) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564823) (lf 981891934036115520) (lf 101160438956088) (lf 1564823)) (node (lf 128106595131529) (lf 123151745384488) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 9150566962934502342742) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 93467615510536) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2885804043) (lf 3424585) (lf 882782498147827724) (lf 2885804043)) (node (lf 1071961176664260774) (lf 7084387477402337886232) (lf 9002956971651933814852) (lf 1071961176664260774)) (node (lf 7583965261) (lf 1080963973643862070) (lf 7583965261) (lf 7583965261)) (node (lf 16040911023) (lf 909808494965243924) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046451145187332) (lf 3285391) (lf 882786896194338836) (lf 10182981046451145187332)) (node (lf 35737953443865) (lf 8855220867485170778140) (lf 35737953443865) (lf 35737953443865)) (node (lf 999917328870719638) (lf 9298086860234290741312) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 990896933730746424) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537051025429) (lf 107214597963816) (lf 9003074048749571244070) (lf 33537051025429)) (node (lf 1613893) (lf 819750793317302312) (lf 1613893) (lf 1613893)) (node (lf 778331) (lf 1008923970718318668) (lf 778331) (lf 778331)) (node (lf 1153060609204256988) (lf 14093639762) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10805813401) (lf 131954482479180) (lf 909828285167910968) (lf 10805813401)) (node (lf 129207314800843) (lf 1080981565829988392) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642341) (lf 9298276029010826690656) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227925) (lf 945830694041911304) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 9127460872) (lf 1597575)) (node (lf 127005875364007) (lf 1008923977362178134) (lf 891820483057057852) (lf 127005875364007)) (node (lf 59928820162629) (lf 7600923345159537033262) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 882810539452432392) (lf 7449976939) (lf 7449976939))) (node (node (lf 10470137994) (lf 3195219) (lf 9002956940865608237068) (lf 10470137994)) (node (lf 12550856883) (lf 9150485864056349065240) (lf 13556645962) (lf 12550856883)) (node (lf 133605361377491) (lf 8043645209526441345082) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 12819152934) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642899) (lf 3391869) (lf 8117513229723985657876) (lf 14429642899)) (node (lf 32439015923739) (lf 8043645193033766928412) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191345281055680184474) (lf 927851479636213832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284712) (lf 891820491177246788) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506840682637) (lf 878301994572759086) (lf 127554758180906) (lf 121506840682637)) (node (lf 127007486189767) (lf 1135007169977434152) (lf 127007486189767) (lf 127007486189767)) (node (lf 876645) (lf 8855401038958056620110) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 1062977068226936936) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 7231790286609372577804) (lf 9597689991)) (node (lf 7046766601) (lf 7379400274593406222360) (lf 129749620490300) (lf 7046766601)) (node (lf 61028197556295) (lf 8855364992568851546158) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722712141) (lf 1004410478438940684) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 122893) (lf 3473755) (lf 7231889370199221420052) (lf 122893)) (node (lf 16443187349) (lf 7896161310237346398232) (lf 16375513168) (lf 16443187349)) (node (lf 64327672045637) (lf 8265123232001670463546) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 1062972119015325738) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520954912905) (lf 878301993096364056) (lf 7231952430489609371686) (lf 88520954912905)) (node (lf 1423205656064114716) (lf 1080949679992700956) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68725987057749) (lf 8855392028460266979400) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250203) (lf 1099000917779185732) (lf 16846250203) (lf 16846250203))) (node (node (lf 778263) (lf 107214866579514) (lf 990889780731052082) (lf 778263)) (node (lf 57729796874311) (lf 1116998268757737512) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 9150548947436481200212) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 666607515668217864) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 828739302619283468) (lf 40134926082057)) (node (lf 1053944579064422538) (lf 1134990677302902808) (lf 9002902928456405270596) (lf 1053944579064422538)) (node (lf 5436465229) (lf 864791189114060854) (lf 5436465229) (lf 5436465229)) (node (lf 7584211023) (lf 765693306889125908) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3309923) (lf 7231952420594004721684) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 864776894657396764) (lf 134156257230956) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 963875879145537600) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 1062972119552196658) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 900827138327379996) (lf 111061815083046) (lf 10537361555)) (node (lf 1153027620231119008) (lf 8265105201110486532124) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103322218709) (lf 981897974504865868) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067245805) (lf 1044946171204460618) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627507527822) (lf 1080971125838446656) (lf 1044936275599523896) (lf 8191210140627507527822)) (node (lf 1044945627757707400) (lf 954876376337989672) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257863) (lf 9298167937122211463254) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 801715504489578504) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10403029131) (lf 3195211) (lf 8560172032700990390284) (lf 10403029131)) (node (lf 4362461225) (lf 9297996766251510611992) (lf 134153572876356) (lf 4362461225)) (node (lf 7584096337) (lf 8043708257722201391158) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 12819005460) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537312403) (lf 3178869) (lf 8707745989688981749780) (lf 10537312403)) (node (lf 11511056563710617518104) (lf 819740899189112860) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1794139) (lf 9298113881832055013440) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 1098983324787834936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51129505521677) (lf 5100822568) (lf 101166478721066) (lf 51129505521677)) (node (lf 97926681079912863791333380) (lf 95662612267048) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827035) (lf 1008926169741606988) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 14765514844) (lf 1007727) (lf 1007727))) (node (node (lf 15100813465) (lf 138551552344140) (lf 9002920936257845018680) (lf 15100813465)) (node (lf 1053962173398212802) (lf 1117012562409111592) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642281) (lf 105015709261880) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375385) (lf 1062924286098374664) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 106662426919046) (lf 3326251) (lf 115457848393736) (lf 106662426919046)) (node (lf 126456052433063) (lf 1080983770423492698) (lf 13153894460) (lf 126456052433063)) (node (lf 59928820162573) (lf 8265006131814288850990) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 909801897895477256) (lf 7181262891) (lf 7181262891))) (node (node (lf 647183) (lf 3342675) (lf 134149814779916) (lf 647183)) (node (lf 16308986035) (lf 963853888912982040) (lf 115462277578826) (lf 16308986035)) (node (lf 8929206034056162730178) (lf 900822185156345914) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 1004400584847409194) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 3506557) (lf 129752305074196) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 9298023790048298139676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 1008916274136842312) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 1004413780731969604) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 990879889489084564) (lf 927848737299611694) (lf 9003074050948594499626) (lf 990879889489084564)) (node (lf 127007083520135) (lf 1008908577555300392) (lf 127007083520135) (lf 127007083520135)) (node (lf 942183) (lf 8855419053356566134862) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 5460866824533992112136) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 81373255860236) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 9297861658262689251352) (lf 14764703804) (lf 10994520702000933650442)) (node (lf 131405532717255) (lf 8855401021365870575662) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144652) (lf 1004418175020449804) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 663565) (lf 3244381) (lf 93468420816916) (lf 663565)) (node (lf 31339772796967) (lf 9298113859841822457880) (lf 1099008059235991632) (lf 31339772796967)) (node (lf 12544200348022960848916) (lf 9298276008120105762874) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724936103172250566740) (lf 122607492366386) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6789122479188201341064) (lf 927848735823216664) (lf 9002839861568947552294) (lf 6789122479188201341064)) (node (lf 516155) (lf 8043708243428550230044) (lf 516155) (lf 516155)) (node (lf 68725987057693) (lf 8855401035659521736776) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 14966898758) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 1008913531397734458) (lf 129754318340146) (lf 1319055)) (node (lf 44535120437257) (lf 1008916274136809512) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 9150566961834990714964) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 81372987424776) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 109961364447366) (lf 3293509) (lf 8707691942095406694412) (lf 109961364447366)) (node (lf 1941645) (lf 6863008534118911098904) (lf 8707773037675025088580) (lf 1941645)) (node (lf 62128917192783) (lf 8855301946572114755638) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 828743701672427540) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3228009) (lf 882786895388966932) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 981870486713860124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653250196) (lf 1116998268757835840) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986667575) (lf 1004410481391730744) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 981891931620196380) (lf 1098969576328790054) (lf 12550627475)) (node (lf 565315) (lf 8265123215508996046876) (lf 565315) (lf 565315)) (node (lf 1135030266232520916) (lf 1135020364117164108) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719069) (lf 1099000918181838922) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346525) (lf 1080973869248479299) (lf 882806687403638840) (lf 4362346525)) (node (lf 50033081294923) (lf 1117005965339246632) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 8855446081551400173658) (lf 16577781959) (lf 16577781959)) (node (lf 3457291) (lf 8707664918298619166728) (lf 3457291) (lf 3457291)))) (node (node (node (lf 13624270987) (lf 3375437) (lf 108861046964236) (lf 13624270987)) (node (lf 925743) (lf 7822284261949826400280) (lf 9003056050843736145988) (lf 925743)) (node (lf 47834460741651) (lf 8043744286519220420662) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584194641) (lf 990873288258060308) (lf 7584194641) (lf 7584194641))) (node (node (lf 14295441557) (lf 3309941) (lf 7748542319452104507412) (lf 14295441557)) (node (lf 106115288719513) (lf 7379535384781250838556) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357961290) (lf 9150548936441364922432) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306077753) (lf 122609103093820) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51131384569869) (lf 116561319460904) (lf 7453367404769078444074) (lf 51131384569869)) (node (lf 13423386818) (lf 1008901980485435432) (lf 13423386818) (lf 13423386818)) (node (lf 12987084341976450695248) (lf 1080987063388209228) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 115457138689183988937637950) (lf 15570821224) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 352291) (lf 1080977173353726030) (lf 1044936275599687736) (lf 352291)) (node (lf 8634058124478159274122) (lf 1135030259721961512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807456308923179341512744) (lf 1564767) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391773) (lf 882780299124572168) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p37000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x290e5308fc1148e0b9c5214fc185e60bb45c44a6185ea0bac1788a609f633fd47d881791f853ede7db8fc102fa05fc7cf4fc19f8205e47d7541d8bb218327dbcfb71f4605ec7f9541b8b6618349c2936aa593449493d84b325912a261af802b01d6232c1bc44a38d5e128a535ca8914d550661b6836709b9505e0ac8095033550563da864d0ecd48f62bc86ed073613ca874d0e9247a12cc912541383ee050a251c0df094550461b586310b65503e2d58017044550362ba81f70f6e163a193c347064d502e0dd81c5027d502601d805c98c3129424f811709e5207e424881e95132a2417782e517292a265db82e918c129ae5358a5505c62a22a03c0d90949501600b805ca807040ca00c01500b94ffe01d8222a7fb15dc2bc849ea7f717842ee879ca7f3091c192429384020a4a9fbc1ef027d4fd613f8c22a7e70db406c84a2a7e31cc419353ef99be2ce41968ca6a7db186c0ff9356a6d71ed49b543578f720d5a9f5c36d09454fa632585b2a7cf171c018860100b223843edc8c10fb54f962ec821ea7c70d140fa835686530d1c19453e1868e1cc419453df82b60682139c34b04e54f761a281f106a54f6e2dc8600847f07fc035823ea7b309bc9ebc66f0cd616ca1bac35f06e94f4e0ff806b0489164e3e08592a7a30f041da928ca1434f449e99075081642829e9d3d127a6102483c53d5878216e41bc53d3881e4f468439085084241b27d0c0bf01823e829e7c78b0f021c7a9e6cd791b0e14946bf53cb8f461d4a9e4c11309e14f1e1a386a10d4a0caa9e2c411081a49e29e1c02927794f060dd81c502814efe0ff807104894ef62de837a90bf230442f53bb837607140a347f391821fca9dcc2f50d75232e43087f590921fd23ffc7b1065a077c0aa833f1186231446589251232233441b87ff10a24dbc0c292dd0516038c17082baa607178c98153b78bb24e129dac3450f8a07e41ab53b38f721daa9d8c7b906b14ebe3d38350a75b15b43d784770b091dbe04a876f007e007a9d5c35f082e16f41bb535b8b764d6a9d4c8230fd54e9e9c287b30f394e961b4857b0af20eb29d1c7c5257d1c5638687150f394e860388242a73f092412583fc9047244441152bf8aea07e42c95269a4d2499c2df92bea4d316ec2de9268829316cc360864e828b05140de8148a73b03fc26f539b81be129a165c34105954e660128376a72f0da402080b307594e5600f811505460b6a9c9d261084a422a9c8c07b07f14e3e0ae815907f14e362b6858503064e2e462938992321ffa9c3c113028d4e16396872b0b654e0e03d83faa6ff4e0c933937f24b14e0e9c1840d081642429c1d29d084a42021adc34506b54e060a88502a6ff104c205906e889715ec059844aa6fb01ec1fe537b8e66124428c53798c5a16ca9bbd37724ce108c84853778842109c8375375a11a4ae42129262a6e721449b8c8cd11954dbe3948155063d4db61a3873926d719843ce53698aea15642c753678aee0d1c39d879c834b1b343b441a3834606ec0d253578b4a4d5c3215365897a032c07653638ba200d41c947218cce1a3a38ec7210f061c729b0c7b50ec94d7e45289250fed4d763a384270c854d6e3a48642a6b3469415690daa6af239448888d0a6ab186431f53538c3618fa9a8c7490c811fc60f781428f9f21743e787f101d94d3e1bb8643269b216c473c90311cd4d2e1329176a6931d2435e534783de075a9a2c7cf11fa1af29a1c6f1023a0b6a9a0c3bd241121d643a891110ad4cfe09b813103ad4cf62df802b097a0dea99dc6870d0a1e7299cc4b5019a03b299bc6f1023a13c299ac1e10372160c404892511854cce47787f0a6631c2c387879ca65f042436c932d825a1c24995c7fb119a2432994c6650d1d4c9e3338272a64b0d0408386db059a1c24416892512094c8e3978518a643070c0de84f10f3a123431785b2a63f15d42c9531b86d64c6a349c2d10c8b010c11146418c8a165c320468d8d1a1e14349531b8c6202141fd40d58e720c92003c007000a4c6a069c0d501a6075a225c67108954c761a5867104e509c61a58270a5c715ec338844e8edf06340c9809503ae034c971476d8eda1e043b752e3812e007c0c6819325c54c6e34c8292a61f15ec225486b918221aa40bd30f102d218e48888748f971f2c4315319800e00042e48210910723cc441487b86ce21ea98bc911102d21964328876a62b001c001861b048545fe30d861922fd226e3e7889a91bb171c1c847cd8f9a2372413c7cf104d21963e688648fa71f4c40e53138c864c4643a930f9222239243dc4d5070109b61a5826c8fa71f4c43d48139222204a986c8251033240c40c530b91921f9e47987e6a613045c08d801e822b046408a801ea60f043c086801e86b30d141ac53058e5e057428c5303808e088a980c837124a245297fc6810cfe484a97ec1bd038a068297dd2fb23ca10348f952fb8822108c8ee52f982b205741fe52f7a5ee47d421291dca5ef104c20691e8a5eb109490c52f3837e071c0d052f1a5e241ac2119246a5e310942109068a5df1e243c0815b064d4bae33f868124954b9e97592e708e24bb623b8d1e88e311c422d8d58a5d74bac6bf84731a414bae23492e988da352a973c46708d6115469552e5807e4b8e02181d6a5bf4b7c970d09d08464b3a96fc4250842426296ec1ed06a1) (ReplayFast.packedGroup 6 0x42409654b183e64c7aa57c15d0a3552b632b843aa957178c1d554a98e4a140aa53c1ef01fa0672a52c0e50309528e3c984f2a9430c8411d8270a91b07842c247e98fd221422adc55b2919527e9c58186a93b4dcc2c2549b8222050aa4cc09f0875525e0c3938b0b0952560fb931ea92700d4a48c7c910ad523e3fd8850a91b07cc2c8548b870a0f12a44d3f900c1521e0a8872508fa1402a42c66704e1520e3388270a9031fd4407547f8bb24ffaa3ec5d70c2151ee3928500a8f307340a354778eaa51d647788c4a8e7207c4075471821204aaa2ac7d5118550a60f8835aa7f300dc01c81d6a7cf175c30653d98372235a9eac66508994f16009805ca78716fca2853bd91b216929d7c6650d114e861ca84f2a73f1c9446653998f4a4e5629f946ca71b199c1375381907e233a9bbc7530b761d520d4c52d035131861b68c608fff149c3ff537586924e5299ac56d26694d3e1af934ea6d70d2c9ec536587764f9a9aec1e12719160e3d58582a64b16ec9ae52dd85da4c92535d37726e924ae1a394548b1f15d42c749298ade50a2493c4132789249621293c2924700949ea49198e5a4daa48bc34b27f1244e5218a6a92230cf49d7490b86be4ef2481c35f273123f630f93a091e71f0c34748dd86d64e7a466c56f270123061b088dc917300ac9b241a58f660692148c201052109060ff8240848b07fc122424383fe090a1f6c36307d916162b68584871b0d841c6439386c20e4a166c3410599084e0fe8212841f07f4107421183fa08421f4c36307d10b261a082c8863b0cfc18e429584020a5242ac33d25b90d4619e835086ef0d7c1bb437386be0dca1bdc35f06f512161b28484871f0d841c7439186c20e42241c365090512261b284888a0715bc281443b8ae610ea27fc56f09fd202642a880890a72154429483f90aa20fa419c855106506e646681b8900b2334402488f919a223a439c8cd11711fa646687e89093233443947fb919a1fea008c8490021211e42488469043212441047e590921f923eec8490fb920ae424882a8fa323043e8489d91822272039c8f300e523c647988f0911b23cc446487191e621c2451c90b114522a648588a890df242c43748ef9232245a459c9191165228648c88a0910324644404839923220e2469c92511a51f5649287d49163249445848a5924a2292443c925110d20de4928836905b249441648d991de23f2422c8ef108920d64778834917f240c45f4879920621e2421c9031085224e48988929023244440847c992221f2244ac91111291dfe493877e91af24ac3bf48d592521dfa469c9230efd169646a85a491a3234c2d2481191a21692407c8d90b49203646b85a48373203c0dc480b901a06e2404c81103711f7e40581b88fab20240dc40738fbe01ca008c7d500211f463e880108f931f24008546f89a251aa18dc33f06350c7e19f831e86430cfc19045018ade1402270c57109c1138e2b884e289cb15c427244398ae610e221ec573087911c6233847087cf0d8c1f343eb86c60faa1f2c36307c9121e1b28486a8db15b42c1457f8ada15fa2c0c56d0b0150de0f69436a84f0d1ca1353238aee4c8a2c9c5750b250d5e1a28356a79315e49e453f1868e4fc2a03c36d280d4eb60f593aca77f187c9df538f86d64e3a9c8c36b27214e6e357939aa6fb0dac9be533d86be4cf29b4c1f326d14dbe19f936ea7070dac9c1536386c24d8a9bdc57726f54c9e1a5932681ab0d1c06a53058aaa4c12137c34b04dd09d61a58274889f15ec227438186d60e021bfc36706fd14562bb8514a8d70d9c1c0437d86ce0df21ffc36b07fd0fe61b583f887ef0dac1fb44498af61122223c57b088d11362bd844c85b30d2416c42dd86920b7216fc34905bd127e1b6849e86570d1c1954325868e0c92191c3470645129e1b684a689430db425043ab86d20eaa27ac57909e913ce2bc84f289e315e427842d786920b5a16dc34905b50eb61b483ac87530da41d443a586d20e921d3c369074d0fee1b583fa87fb0dac1fe44a586da1292276c57909d913be2bc84ee86ab0d141aa4353868a0d4a28ec5770a3914662bb85188a2f15dc28b451b8aee146a97cc36b25f116362ba858c8b1715d42c545918aea1642a1fc369287d50e61809438a7fb0db49fe53b183e24ec299bc579266d4d0e1a49342a8d3199c3485467a75203b2a32c03f0441518e0959461918e1fe648587f8a8bf09b4057805ca8bb00ac1bc545b81da51664658378915b2334456482f921620baa2bc6670d1551561238322a8a7056c0cd54518d76513e1bc944d90be23faa25c0cb151151260f88358a88f07d41ac54458fe623faa21c03f287a0882a20c1f7028d191e32385b2a87f011c2f183aca87b02bc055801e86f30d7c1bc543b8b56005c110543986921b9c08882daa86f15b43d885828b1f155c2c754358f6214e40728a61271650b2a19d433096a12c48795433a22a12f493544a386da128aa18d14d097a42b2a17c113247950b60ef832d2857053c0c2526d896a49b20d4c14f0ae250a423e88b11166249448c87fd114e06140d484e2900f2154403542982aa1ca423e8500a84f1cc419245878ada161aa12c5d90c21508e856914502f24122a10c6630cc216caa0fc34902220b5a7e1c56d0f56160c3818fc1918e2426485890894c315b40f085390b05)) (q (ReplayFast.packedGroup 6 0x1d8c36a565b8a0a127aa25c4bd289559660188058acaf1a8c06c84cd27d55956435965507f559161a383490696087410f80152c8959562188390aca70d1c1a596518c62021412b564f8cfa17fab26c8ad11ad3d662e383611eb1592e202863e9eb31f2c40888c10c3e186c21883fb1eb1592630d8810ac8f187c1f456458b520a92b1bd6371d2d590e44d8868ac830ad438b830aac7f01643ec933301d558f6236846908ae34aab1bd63906920d2cb1b837eac771e440e484c9099e1462b1cc3490696178c0238224ac6f4f94afd83d8ac6b3ba47c586ff1efd58ce3048716ac6318949be562f895251aab16c05f2c57004c04b438d8b8e0e32b14c50526f90eae01e83aaac4f01c430f83eaac4b1a8c36a5623899e51aab10c3470692587e06f86af05495876312864eac37239c31e5619800600141229617a61a0a52b0ac73f0c9d584e34c80cb2c260a4c41488230fe623dc9dcd3b901d5584e17482eb01d6511435d56118b6a583e33e863eac1b01ac049560b861e4f4e30d93d287270eec2e38031072558262eb83aaac0f1a740688484ac0b1e243cb871aac070f3c1bf56018d321aeaaffc6a3280d57f618380ff028557ee1a4834b2bf300ec10e46ad867e1c9c46946a98d5a1aa2afbc7270ea9553e00f943d2a9d57d604881dd030d57ce36393d6abe3071428e55ef82260502af6c7ab0e0d57ae3c195e98f261a2aaf3c0532005579636c810909c922ae04f88ab114a2234461843d0ee65742af1c1f506a557860b3873b0a31577e3d986cd0e3555b63d2956cabbb1ef438d55db829e1c9c18f556183f25582aecc6ef05bd575e3d285250b09575629183df08a64a62ae9c7b12ba307ac2398586ab9f1b7c08582ccab9b14fc0c355cb82121b6427155c98a8e530aac5c14f0662562aa61c3312985562eac594eaab8f231c464890911e21c243bd8682ab8b161c85095c39066233aae0c115003e0a6416d55bf853a0c9aaded30909e556ee36d82ed0e09527ea4f946cab430bb4ad052dfa61213c2850c2ed020e1b6c1664927a142249c96f925aab731adc7e155b782fa05fc81f55b5823a13d2ad9c1e7025956c636c8706ab43041cad055af82ae066a06dc0dd01b6075aad6c4930ac956ae5d08c0329d62b8a5b1c53b0a7a148c5b155a9891613b2ad3c0f9003d5696080819aab4714ec29e853516a556863d594d983ce5362acfc1f30ab21632acec46d08ae369aacdc54f0b2154be05886652a5d56660ad8328ab2f1cd439c85b2aa2b014ca8a559581fa05026f5d5951bd611846d5559588ee118c6d355938ce202cc22654dd82165372ac8c729297d563e23684731a455636ac6846d08ee3612ac6cdeb08de3602ac5d557030d562608586df037220c41655587815e085413940f581ea007aac2c48b09e1560e2b6810928aa161aac0c14f067e0774ac08181016e02ec3ef87f90251560640087fd0ff21f5405c8128aaff00bc10955678ce2559aabec1cd05bd55ee029812caaf31f149b455778e4a1d52abac7fb10615316a62818aaae7555c0c24b65aae62d942a38d80aae714fc29d8b38aae32234464556f823a13caab6d46d28ea1d4aa3bc7a528ed55aea1e8272aad30db41b58516aacf02cc139556582b6067aa6ec6df0595222ea6e888aaac705840eb55618f8a1642aafc7810f0a557628d955b838e4c3aaacd4c1030d555e402883ca987053c39394c3030d55563fc87deaaa701440975551a9821d4aaa7c24904e1553608993a0aa970cfc41b87d5063e0414aa4c28b05b5551e0e3851a903b1fcc40e554589164cdaa41c0b32905550e3e68858aa83199c138825d0e4153a60f994e8aa7f1ce41278328aa130d1ca84553da7f2007aa9dd24521c612f490f5539a7f20172a9bd47528d954d61cc8448825f0784072812f14c154ce0ae854f034154c60b38326aa5f0e64226552d81ca060aa95c8b3118954a60c39527900a2142a92c1bf263d548e3da864d0e415486a78824706b206ec0df94ecaa3f1e34a63551d914a230c2c3551b81e2066a2adc7b70ab50c860a78320aa33055c0ac801eaa2f044c279432186620c82a8ac107025922264598888aa27056c9f0551183de03f49e0819a825f5184097550f8f061e2c3b5550d8fca23b2a85c6e90f39542639a83270d531aa43ce550783e254163e18358aa071e14139550190a24dc42c354ef82b653baa7fc739065153f6397854d0ed553ee12394c7038e4f82a7cc14f065a061aa7bc1dd29e61976198865ca9eb0a2c16554f38a7e1e942c254f1848e1e043c28329038e531aa77c24729db531c3c68328a9d7053c190c727064153a63e08590a9cf1f0c34854e58eaa538e477884ca9c321cc280487190e22322a6fc0f1003d537645484e4a9b702640d794a0a9b3161ca30812ca9af15342c854d58e520f7c28154d3849618caa47c351291e04b2a68c11505b9533e054843ca99b1cec28e54cb870a1b7c9bbc10b09c91976393814f067e14fc3d281e10ada230c4628837271223bc190831f030a061c3aa875326ee01ac30d86990196024431f88e5262e208c408824305261b7432e88d2a993044416d54998cae5262a63c24704e1531640087f90255530e3aa94c1900e2482a5fc1550a0552f60df81cd028152ee08882dca9730e5c2d954b780760882a3bd4770b0952d62ec8220a967) (q (ReplayFast.packedGroup 6 0x15d42bb84b72c82217446c968d09ae36fc6e185250d7d5a3625b85b90af215dc06c84a70d2a1aeab44c5750aee14b4b44568bac2a3dc2b44c5391aed5a1e15c8e7aad0b1d3473056838f9e0dd2b40c5770af64e42b3fc0350ba20e42a75c697288a4ce234dcfc10e1100ce34c87f50b7e0d7c45c80cb0d7a1aec0ed81510d360a5414985330a020cc408388b5117620bc41f8809214200cca75567d91521f7ab3dc10903ce1e94a31946cacf30bd49975677807a4e92b3ac4c92c2959ce2bc857b2ce54d169a2885cace700f41e583a6ace31d8c2ba857709a6157ab37c40d06f559b626595faacb316b42534eb59d6a2182621c27d188559562bb857b07ff021431883fe814f1dcc2c240a38146029c3e4564f92121c22b25d4e30ea159162bc85772bd15906211837aac7303aca22d4450d7958de080819eac33036425355fb8af215dcafd56158d464ff2afdc0d9094139ce34c80cb06f2215c430885d10461fd47394e2d9c7e38b4af4c36d273556d62bb857b2a8718941fb54ab807a0e9aa28c73b02ce0ca29e9c333066229ba70bc6190b7a385a34dc69b0e4e0a52184c1f506120d6a9b2c04729554d262b685370d6e160c7e08706a64b1eec38f531381961a640758f9ba7520a527cbd5430bfd3d6611b964e9e8b00d41084f418cea585279ac295261a4f4a797c5d707513cae44e88289e3757a438b4f17ac86120a77bc47b0a3e3bda787c17926713be639785149def145427c84111ac53bc627c8d629ddf1d2c5a94ee78c4a0fea771c63107f93b8620f867b0c7d3b7603481b89db7057428e4ed98c3219ecb254eb980da186475c4ec59c1a05e447f87f326713b062e4957e9d73104c1f44eb58fea03aa752c6f12b693a861d283ad007a0f6a74bc06d0c32104c98983e89cfb09340b183229ce7236414a88b91cdb0cc435e4e6581a21a742434e61881618643214e55801a0a52727c265048138ce429890e9c532364474480f852a20ac407406f90462102019c1fd00de00cc0084c538b5a1b52405c34706920d146268c5306662bca039c0731015389e42f933c91830d3c016822706960d144604e1d8032025a70bc37b1c274d3431f4e0f8a3a1592706c4b50d2e4d22144c2650511382e25886ba9c0f1bfc35d48c184ca2dca436c61b264921962e383b70fb71a042ff428f80e2187c21983e8851b0c3cb0c42398b8e17fa046c86507d100b674b834906964f94b1b8e97011a3dfc3ed95fb2c720d241a5821d043e59140168013002a169c2d485c10472385c7078e0d1c3a0acc15a8e071c5200ac06584bd051e047c5444239868e0d2c1a4821f0b4e087400982570b8200b4b22808d1efe1f6cb1c82391e2e3b747608ea506c20eec15982b50402399479a8ef901961a64187823d052a3c6cb2a8828847302347bf87db04720a3477483490f121e5c1a2964090d721ac406428f851e08041af83470696095c1a483450d3221b418586f528a212a425e84b70962398473e8e73094a14147368e55061e08f2436c6b305750a3e100835f068e0d2c12b82b305723b847508ef71db61a64187823d1dc60fec1fe8431118221b43e5882b10ae0a541bc80d1096e3b9c2828eee851b080401296392bf638741af834706960d2410f85a7043a004c12b85c1005a073c0e0811f051a3b84750813f05723bdc76d8699061e08f477183fb0862230443687dd046e0162146d5fb039e07041598140847b187ca3993be84735914767408d9efe1f6cafd96390f120d243cb834b068a0b84719821d043e591401680130b4e17040468ec51c1a009411c823d26ca047c09389131c4e396a11ec2e1039e07041a483450dfe290c75a8ed8811b0d1c1a582571c3a0b840e781c106920d141008e0b004a08e47098ef1011a08f402c87d70fba238c9ed86ff14860b9c09f8b9905720a3c7278f451d72097c7ac423d84720094100835f05c20d1c3c483490f2e0d2c1a2811f024e0bb4172891327b62dcc5cc871911b60a3415c87c9047a3952778c34907ae2e2a046c239004a08041af82e1039e0d1c0e08349068a3bc402c87d70fba238c9ed8a4305ce04fc07d8b9915ae0a3404687c89de308e4012820106be0b841a3878906921e5c1a2811f024e0bb4172891327b62e6438c88db051a0ae43e4806b1ca93b5611c802510c221643ee87cd00b20bb49ed4e13804a0d241a2837717522e3443082e50fba0162705ce0b068e0d1411a8e13069e3a0e1878b989c673dfcafd8e17047258e478b83bb0062171c3ed834706920d2c10e821f2c8a004c2d38ec104ae08047528e831daa18049b288db004600847328e330572097c79a86991eb13b5617081cf03820d241a286ff14863cd475ac2b9027d3a0e170878906921e5c1a2811f024e244c7328e2785721c6270ec3b3078238723edcf2f1e5616fc2de8f9b1f2e0ad43ed825b1d691f6e7978f2b0b7e3e6cb1c8f412bf6389c1da80250b323bc471381cf068e07041a48345055e0ae476a8f0f1d0604fc1878127019629bc52f829505c620a43ed96589e5f57ec0e78347038207241a4834b0b6a16e42db8f2f1e6a385c10e821f0572591412f80130b4e0ad4732813f1d8238cc0cd82571dba3be409381791d4a0c3c519566b8b4e193ab34c6d52ccf16b43275665821256c4b31d32b02555986143827f1831597e3129382acbb) (ReplayFast.packedGroup 6 0x30405f8fac9ff7405c05d908a87773fec80393d107764952803cffb20223ffc1db90069ff73fec9e8925124a93fee8088ffaa4a34f441e19250a4ab495493242118b92084292ac3c307724952808d01120360ecc8065011877a0ec480842a98552067a4a3c9470b654fbe45f8898a7374e6c210840b24594e6e910840f24313e562b685711ba93e4e31880850aaa0ff27b5c6690b653da63c6930e9ec3027c231865708793d7e35286d49eab020c28583fc9e8f1e143c687649e671ecc38b4f1f8aee558a184c7bf06113c56368871c9e27052c0e394a09e1b0c1c0a14eff83c2061277ec1e1030d3bde0ef94f89deb1eacad84ef1880a10cc6ad4ee59ef63b0e261946a9d773d7cb2a8eba9d3b1a641494de98f56079ca8e95ca833b0ecca2e41779b860d840e181cb0aee15ec2f38de92cea3a747228f7102ee009c0719623033a3dec0bd8ec31d9a3d44b2a83f92b6a3ac40338f8903fe109c0498b33165a12043f04ecd89f210445994ec38aea15e42bb8b3116aa148c5ab4ebd855e3b4a74ecde92cea3dc4b118f7b2d023d4427c8dc30aee15ec7b384331d3937a62f38de91bcd3aa69c88f509bd30abc6e18ea91e4e39446f485b91512031475e80cd01963b3217fc2ff02853af62bc85771d6f1a8c2534ea99e4e39446e18de91d513ace15a8ef49d5316e4015837910b21f3475486811ecd3aa674885fd0bfe0bd415a8eec9d4f033434e8a8905d20a4a74ec4031aad3a0622a8bda9ca358bc7288f27097a3e3a728ce5109525a2a728d62f09663c9a723c2db06b6244a71fc4b32cdd38de42d88e70c7538c60cc85609c5f07fc13288fc9c5712ac2048ef09c27234440688e710be18ec35b83729be339d4af48e5c9bcf39ec621cde704be310c6f381990f1e1e1c2ba85770ac2159426987669bdb1d9c2b24de987663c9a6f3c1771c8936fe0ff85b52c91310e3c787871bd21dac621420f8b92099415f820e988737c46f48c43057236fc7ce8f950e9a3c526dfcdbf0e8e1d2c7894dbf9f261d247864c439be237a40bb8f830f321e3c3c381c303961a2c6218dbf1c8e3e4c12c867d06b23c3475983291a2632f41a7830f1d79310e3cc81d50f0e070c2bb8de70cfa393412c835904e2310c6844dbf8af215dc6f6867d1c9a384c12c96811e263adc7ae8e2b03fe0d8c1b6939b2cda36fc76b8f330d2a0c3c2dc823c9bdb15d42bb8ded0a464f32715cf5d09f23dd26f8ce811bd23a240bb8e2b1f061e643c787870aea15dc2bd93911ce2103c3b5868b0cfa4f326f4c1771cf60ae46f48f830f1e1e1c0e181cb0f2a0ab4159832706b61c6412f8e310342394471786ff27dd37a66f4825f1c8d37a615c878f0f0e1da46f884091f061e542bb82b30e32097c71b8e311ca238bcb36874b0dfe38fc27c8de89be356d47c1878f0f0e15d43ca85771eaa3bfc15c82b30ed23d7c38c8ee50e961bfc6f785231bd121b6068869d101d05de0bb95b510da39ea6f5c4c52c2921b67c18f8902ee37ac4368ef71d3a3dc434b8df09d3b3c9cb2a8eb106be3bdc2da81ff0c363dc415c8f8f0962249442b88111d2317242e38dc290db37acb2a8df11d623c9c7bd835f096e21b49a689249be30ae47c74deb90f63e3c43d946b1f063a443ca887b0f0e1c5c3c784d10eca3e0c3cc868b0aea15ec6f58f690e8e19f46f84e9185665862709c5790af617242e38e9c82ef05dc73d8e13005251bc7934e139c263e240bb8e7b28de3e0c7b585b71dee56947548f1f1e423a441b186971dfa096c75381ff047a0c3c1568ec29d533aa420c840d1e8d3c0606882949d531e643c781d50f0e070c0e5825b06b209c41948ea92d1a3d8405f8f00ad1b3bdc2588f70ace310ccb3f4f619f0616dc77b837b10c221743f288d92ce202fc34b8f609d5301b40358ea8ace3024c73686bd0666326c13f8c0cac1f0cc414a55a582ee02242ba81c3039615dc326855f2b4a15927b5c1771cf6384c79b9671017e3daa79bc2b91f39384e73d81771f06384cb0784a909a2134c7af968d1e6d583eb0782b91ebd384e7c185b502ee39ec77b8e132d1e3d2c33e946b1e3e1094258837b10b6239c32087491dfd5a3e7c1960f8b6a1864209968f0fca23b4b07568f882601b42ba8577012605ac2b04e139c2618647a84e1382ee39ec26884a91f0616d477b968f1e963c7c1b2867d084a384c492568f82ee39ec26884a91f063c9cb46c4130cfa385ab43c16b0e7e158ab20c3c1120551c62e4802f046208429f6c6970e924fb27a1c5b928e13a767a1943f1d393b561e08ed4a8e30ddc1de8f669def131cafd4aa1833615920bbc1771cf51afe59c85271b0105deb438f7b0d7e3d440bb966d0f0e1e5438b84110aee3dc427c8d7a82ef3decb4386bf1ea21044b368f830af215dcb0c8ef71f1e1bec7b884f92c8205dca388d6d1542161aa38c5770af6355c219968d1e7d2a862bb817705c2231c3fc968f28e22a82b47c57701fa2ccc0bf8f0882ef05dc0f38b3301fa2a82b46d6731c4a02f47b356418aea15dc6bb4ef79f1e1e3c7b884ad1ded58667c786ff1dd93c663fb812c890312041c587c89d7b0ab41598ebc9d2315e42bd85c90b8e3a44a1f8f188d7f3c9c3ca96870f0e1c5c7bd8f831f1e1afc37f82b31dd9370e2bc857b1d3650fc79f46bf8d7e3e3a6dfc5790aee586235fc0290b72)))) (q (q (ReplayFast.packedGroup 6 0x4a4abc9c79b0f3201d603b807503ad5e46265946a808301041d4578f8a7a2f22bc6c4b312455c9660f9725182d5bfe08596feaf170a5c9f89789838a0b6abc3c36d06ce135abc2d73d09b95e0e1e08facaf030064081577985da5de2bbfc7a10a7651b2bbec2f32ee15dee98095f6a8c714e4a3156ff8a4e054499a55cd8a7e5bfcae654c581ca150ca625663acc61c2266cc53319b15de63d081db01ca5dde35b8c34ad470a7cb5157478aa65d1abbac6c90d611a6eb8686d90d353a8675083d0aee71e143c99632a99f11641c294cf0b0d5d3e2e9860ea99f55c4a6740a981521164445573585f65cd2719c1df06662444719974e8ce716a42d68672ada3076cb688350aee303940f283330a8a2444b68c84f10a21fe440296d0986b041c36d8c34aedf06f4278406f80de0cdaa98c29f2a615db616d82d902320882bb5c48d09e15da607d8144aecf1b3c38d486d840221b2bb2c0e518695d8e2a58590aec3056cbafc297064d5b46b68812aaebb24543a9575b91661dfabacc5d30c195d5eaed8331029e55cabaac5d30c155d4e1ca972a9ed719b47b55751853e0c9aba7c7a10d6e1c1a917d73f0b6541ae917906b24455d3687990fb076a3efaba5c79b0f32034c0815749a23e19f488e57478922558aba2d20b23c6109482c5529aa520d42ba1c4910a295d0607f8144902b20544138294ae7f0db41b484ecae7b0db435785b2a94706f4a51573b85f65322b9cc29b05b55cde183871aae6b0a6ca64573385fa1c62b98c72902aa1402b97c28b0d615cb624693c8ae57123427657298b66123499b572783ee164a2bfc7a50afd5c9622c8c12ae470cbc39386b70ea55c86a8b8baeae3f02d40eb54f9822653e22bfc53b0afd5bce27996f309d95c76959926107664a12b8dc51d038a13d202bc10700ad5c660f3810728c55c5e054888b8216222aa60d4c1030954dea9b95f6aa030bcca80488b870a1b7c4455715820e5c4e3d294d8ae231bfc95943c78bf60f1ab87c555295d5b9eb738706986b598c3834c2b985630b422b8c34985711842368c2aae1b1eac2c341f983f2164aa31d4630b015c2e14b9342a30346441e09180ae13047416f57078afa11b4b4757058216138ab81c0e50d6e5992b80c0512b415bfe9c5946cadfb1eac60056fb9f52423c1e0906e921b00f422447fb820e1ea4ad095b30d021fec48696a6adf306ec28c488b911610f2b7bc47d09c5522e204906ea6bf4d7c09648498a7e0ccc9b9445b88b61ea42fa86831092522ab7ac2e72d4d5bce08b84a4ade343cc87d83b322395bbe14b93f0addb041cb2456eb8a3614540b093eaadd30dc42a1842ea93b1ec4a4e8854ab8b1eacae256e791de241aae2c1e72b895b96083812aadc7153428d56e18db60bb438456dfa04e19f481452f7a65604b282fd2f720be414c2059054a4231d343a49210adbb5b7480a840d1f655b762059012adb74a141da9260adb3059c0af84a4adaf1eacb6ac12d26561c1a47ac11d05b9212642488f4a6174c2c0614f458ba23d12abbc1df066624420d3c1512ab255da0c5c8b129a906260c481a703155b4e28f9560ada306b40c25397870613ca691d43f272e09b2546ca8d19820bcc69156cf85d6317ab66cbb505ce2e4ab65c7ad291d114e5ee845317f55b2617a8a86ad8f294c5da82e51725114e2298bd0ad8b011c11056c38db64d22b60d2b30cfa4ad2b27c3512c9e213ab5fc7850f261c7ab5ec6db020e4f62b5dc03b00720b7ab5cc7ab03ce161ab5bd30307a55ad6205890290e321c42c3548f83ca523aa80c1e52a015acea318586ad630e1427256af83da54029b9d43726e62152a80c7b12a022152b56c6ff25ad53160ed94c4ad571e143c98716ad531a6c2c356a78db61c22b52c3cd007a3cba7e0cfc10b0d5a8e0ad8326ad4323244788682a0c7418c2059060a0d7103483556978db620b4b4b569f82125362b08c59d2c215a7601e83a8a63317241de85ff11b62384409885f26320ddab4dc69901960a527cbcf9706ed5a660658e9cad2f2414383558982ae0382436c36510d953ae25a94ea847b0d8c11e55838ae256229fec1e72b0531869fe8c60a6eb16c49ba534f8b7a4d3a703c5b71c0d5a162de9684841f08ac1074e3f805638fa9a4c7a126913b162dd8ec49dc316d47704e178816385a7acc5b51eb122ae22e88aaab9b0784ae6551583c654529e8c5d327a159be014966e833b16e40ce4f0f804e3c3a730c5bd1cc13b662da8ed8a9ab0554a6a54878a5a521a2c1c56d0b055a563e1835aad13150cb444ec184623b02aedc3312bb5566e0f9959aaa6707cca9954f383c253caaffc1f7270d163e3db858e924b0d7c492492386be248a47ec1ff11f921563d888549887038c62144cd899a57fab49c7b9288d4c162bb9304ad234644132915aac8316e4b20568f978e11845e7568d80d6186c121568b8a0a0ff2026c36300da01343e45675815a1122ab7c6f12add59b62e985d50f3956562a99594ac931b6c1655619848e5142b0ac07900ea09c2ad2c5852ae210f2acac48b2ac7057428c551d83e61632a7cc1ef2b29015e02b82e92b6552863c9878d0d625082807d00f077e0ee4929500fa01e0ec480153d18c4216ca92ac04103ad4946234847308ba3562808c47308ea11a46bf4ccb99d211746655007813e118421c4ffb9ff6) (ReplayFast.packedGroup 6 0x4c7a077c7bb0d2103a6077800501d161ee2eb83cd0c1d61e62d386230e2a1832c3bc1bf264d61d60d7843aa26f08d41159136b0970cbc56a508786d2421aadfc0852ca256fc00f4a6785de0b8c5334c91962232441988cee99332b5c5dc833117312dae1978b6a960b2c1464c5845844e08d48a34e0d8b763832762c0271d893a061268e80af6b0664c1d4d0f8f56343abb5c6e92ed55e863d497b4adc71cbcb7157478e565e82b9cc6eb2e715bb617696ecaa631ceca98572b8dd25caab9ac6eb2e695cb63999746ad471cd4b51570f8e5e5c3ab62c6e92e5923d637888f4a643178cb624e1386be384a026c1c126410086010804c9d4f12cc753448186c21202407c201101d60d63c687850ba661ccc1a876698e36114638984b19bd31c617182f118e1612e1758c569c2f00ac70b4c67b096319c17582f118a9319e63382e3199d61ce342974ea6ff0bbc1788abca1b347ec20291f0a10f176c2d9506da6fe421c20b841f080a41b2553d0d930e62a9c66f587385e20bd453d5871a69a0dcac37c40523b961b69389099081a4a82c35c227046a459235fc6bf1af52a9e1778aa6a6272b6c5ce832d1751497e31483f6a10f421c203841924bd421e83c8401210d11c65e08bbf08d62eea232c30f26251166920822b22891146b8e846508e2114422c8d5ab0d34984c33c42321156046c0893d6b0cb04d40eb5863a1164a5c2069260b0c3501c2aa97c088cb11c46bf845188e211942288da4a3c300ec8f0585f838a1462c21c5310a7a36ea838c4b520e13a060b1832888a7114cc21846b1d012b361788accb0bb0a9c16f585b85720512c1fd83f190b0b8c1788c84b0b34824c2bc22b227561562ee821eb0a7091c194585198ba0ba454254738c3e51cc47e584f8c560982c26cb87065a2b4ac25cba717860b9c5c55849974e2f0c1798a48a84f0a5ca1356a18f5e5a842c25847b0662ed2b68c0e52da161165e98ba905ce2e32a31c1e101ca518ac21cbcf08be2f1ac20c41f080a420aa62c41f298960fe68682eb18b9591e5d98b9105ce2ff286ec0712c8d43665258bd305e62ea286bd0d721ba12c486c583d819a12cc5445205932625bc1738972a3c317741105023804a4f0a7e2cfc5097a12cc9024fc5a3d612d48f04fbda0463ee47de84b11f89408ec1e84bd0966408ac1ed00b096a4002c1dc4c72f8160e646c98378d2e1af2c1ac6cf0c2160ce5d0832d15c560c63c687850ece1b24a10582fad9a3002c0ed13b241208c47f351818bf617e46c24fd3a3023f2c7e983bd1f9946068c083c3303960b62da85bd24e560ae93a92d709624b12c14c02b097a4f0abeec6af2fb9609e3c687850ece1b247b558258a4e358ac11c6d30ac1445e88b84b121e93bfe0a885271dfd608636984d6aeeb1e343c99774b03f035c081581d877e4612c0dc1db2a59606692286ff2481138636c84e0a433606420a84032431606691684012441605e1b4836707a52c16c0b832f06662c12c0bccbb065a2d9ac0ac0df09b9604e1239598b023091c14f9426b01f1c940a885330a015306a608754b01b036435857b38d924f5a9c0d4f327020c8265fc1612f652c2665f832f06662c2265fcb6d065a32fac05c4910ad1602620691eea45f5cb491758078a7616127e0c7ab1f823bd2b6dc1c5039a021c983479b8f361e6431582572db601f40eb58058aa21d9277ec65d0642053c29f94f3107a02fc4028efca92f07aca4b556d8d6e14dcab6580391de57daa4bc0910a7a525ac00c6a30a393f9682b80bb1fc95ffe1ef9080842700d410957fdaa96230a97bc10925ee56c2bfdc101034552962a294a4a72b1e849ca57f981c604aabbdd77b06415fde8e491d908164732425c84b2f895fd63fa88e29a1f1eb468757f38c6a530a66cccd919c15fbe22b8da4acc35984bf78cf2afe31e343c285572f795fbe13d8c3aafdb47ecb88d711256d5fae310864eae1b07acb8657e98a4a2c5abf3c78d0f0a097c3b357e591de1d3a985d30b0b095f8e3c697a128415f8698381468d371eac34d57df872a55babeec0df09495f6ea9397c4af130a5cbc48326afb31b6c173964eafaf11dc2368cdcafab1e94ad256a983d61eac23996a8afa706ec2c857d18f1a1e143b34c3f987e09fc13d8cfc987f306c1438c3ea7eb4fd4688827b18914fd614393f4aea71e4cba98f6aaf9f498495a840b252d5f367f880bb20cd5ea680b97a923f53c0634c8f00af9703dc0cd571b8f1a1e4cb8d4d0f8f42343abe4d1ed24120ecc8f155378a7e54dabe3c2971cf95b6e04096da90e321c41e256d783ce5b5abe2c7ad06a1326658c8c990662343abe1d7c316762c061978b00af8721241968ca8af83036408157bf8f1a1e142a897bd8da61da257fc32f15fd5eee2ed83acaf7348dc33e9234af6f103487b57b3af661472bdac7ab0f5a342ab27c7ad2c9d5ece28d84930ad15ec63c683272db55b06b6086810cfe4b4abd7d16704ca4662bd6d241243e0f047f856db8c56095a807d00f2db6405abd5d01724c20f0495957a9824e442abd3c5db07495e966898b1b0662326abd1cb1f0a4e3422bd0c6c9282956f6b9f95bcaf3f17248aa57858d4a5e12bcec0f502815e6e94b9261255638ac958579984c20c9c12b57978a8e14cc6bb57958f1a1e4c2d886b1092a007a949c62907f549ee93d92d90766)) (q (ReplayFast.packedGroup 6 0x59ca6658f98ada15cc5a084a9156238e407281031ccd120e2b9857109053d263db8f489ea73c7420a8f52b1ef10042018f289eaf3d5c2008f2cafa711bc6da56e39ae635d435b8d6090cf15cc2b788669e931534be996e29cdf10147984e39882a12c420c8401097a3d4c71c8e6f2f6a3d22696cd2d0d6e34bab8dd71b088d1cce39987370b6563d6332930eb1bf18e47c8579188de374ab31c5712c1e0bd41798baeac870bccb07c77d035606dc3ba96628907362c6cc86b71b350e3e01884832c860e3a996c5710ada3dce6b784691a7934c62348d309c0715ac2eb85df1c061e72721cd431c1b35dc2338dde9a67020c1fe48bd8efa06ac0db87752659226e3c9843f09e9225e6998d490d6e351a449c79d1123175437485b290ef357c35b8d5c90cf368435b8da28a933dcc1be84b11e5911e63a48d5e871b3e34433838d08f23c9443b8f79083615247b7487788f2219c7c68f6f28de39e425a8483112a23dc7068f0690d301ec04b44799f1a219c1c68f2508f2106c43b447990d23e34433838d1e4a11e443bcec31ef111e67c68867071a3c9433d85730ada21dc45e889308f20ebc1bf4877b22a63e2434cf8d10ce0e34bc88f24871b19ec2db83bd082e640443b889111261f2c42c838d267a0dcc9d58903096200a47218f4f06d601ec79e8e791c463dbc06c803d003d0e361db838c90cf6434c888f87112e51ac7c6886728de130c25499130b6e39e47b7837f0d2e120c06683cb113e225471187f5105623dc0118e071dd60a9c7838ed12672583cc1b486789520d9c7c698df06fe0f2c7bc8e431e7a0e344348867113621e42418f6f31ee097475783ed1e9e58c403d849309161a04c7a58f7b1ee100cb2f8f4eb1ef15cc2b798f71aad6476058801eb23715cc2b8856d1b323654c82c7bd0b15637e1b385e71f1a3de4721837f07b2637c265990508063d3cb18807b1dce124c1cc801eb1bf12a426d8f6f0d2e120c44a88f70566381c7754897b21a64447c38897017a388a44bc3671f1a0dfca3583cb0952225cc6f8f790986644e79e99131edd637e2b9856f0ae215b428f841d09b663dc6ab8d6d1aee5d4cc6f858cb1ef15cc2b8856d0922122c6b78d550b1a3dacc6f4897a8d612a47c6946f09963de420e98f73232225c2418f6eb233188c3128514b22b12ec73c59058ae615bc2b8856d09b66414c8a8d6f1aaa35b42c583970922557cc8bc6250b6564562b9856f072a122c6ab59058ade15c4c825913871a590c2415911b21a3c947c399110832644ac88d9110052644e12f8e42b2233e342db85730ada0ddc42c88930d0211e21f6c5730ade01c430f83ecb21f15cc2b785710ada372c1ca8d9cb21b0ebc1de837f1e49642e3db858a90ef15cc2b6840507ca11e44498876b16b1eecc5a5909807a0f2c0315907802a040ac82cd1b09163472c81c54f2a3964062b9856d082e19ec23c58ff898e501ac7cc56f0ada63e2241c56f0ae21a5c24153ef9e4a0ef47c045498ade15c434b84ad0a924fbc24145498ade15b43a384ad0a9163f603d801eb1f701e400f58f98e8e1522c7ac5710ada025ca8e98f51ba50f962b9856f0c320f921c6c5730ae20e32c7bc5730ade15c42b68d771aae35b41bf858d072a06f42774f418f82162a45fc6e52791225e2b9856f0ada225c44c8893117e11e47a08548b1eb54bc00f58f385da1802149c69d052555fe3dc8354847f0c3c132823e9dab172401788571daa204cabf58f18f5e1612c77c7490b7618f2a39c1ff28e552760f6949cb1db00ec0304d17ac7a347c2308d16b1d71534ab058e986921b9c3ce58e78dae1e4c166820304e5639632485b2acf3078c02896789dc7021477143a9808e0ea2c71c1f70b19638630185b2b1bf06fc22652e5a5ca0892c6ed07320fe0ecc84d43a98bc60ea254cc0511531636e37684f2b1b3169c30858d784460b4c3ce5557829e0c84aab95f4946f2b640288a3694e32e6c0288a70aae7053cab98320b1ab078c028932ea247448c87b8409220d634e00980ab31a3088c99358cfa6363cbc1fd46a78d561a9c3ce58cd8dd21e7435584f4b1973b9c98d8f2f815609c268ccd191aa60e146b040419e5e175c0208047264d632601f98c78bb2088a980c72706424c043a958c58d421a7c3ce58c38e4a14ac3a7579d942e012c028979d15853bb607b943c9dd31eec39047719bae0cbc65941859dda3ba40eb4129820e061440093890ff220bc426812906a208a43b882ccb183193434658bf8dc61b842d958bd8f7e0c14a1458bba406483425891e2b1730c1c3094301860252eac5bc5570b1562d63728716b1671b94c58c395274262be0e6844cb15b182499258ab8cca1f0434857f5afea03b2abdc1e32af562a63039384b14f1b3479958a18f5e6282c52c7b30ec9628e1ca9592b14307ac23b8586b13f1b04799589d8dca13cac4dc5bf11721a64a225899b12a2e0413d8bb4b12f177c3ce5895850e09fc5b95365a6ca09cc33897a6b12703c41a5943d03ae0564a6f52d9803e50f401d8272a5972edc1438c009d6f137c75b84d8a5534aa496c84f925956246351849e88b7195c22d47e983d2030c3f48350b11f16a4020588d80c200dc01e844cb11700f403058898f1a1e0434558878c0a4e12c42c7810f161c5ac41c78d0f021a3ac40c1771f0561fe0fb987d8f7a) (q (ReplayFast.packedGroup 6 0xe747cc87332e56059428d97db1b526184b9b952cb1f315cc2b5856d028e62de0e08919315f11bc6d257378f665cdabedc5730ada363c35b8da70c1236941428bdaaedf0a0c674572b8ae615b44fe83a31c920f4c2b88d95009a597c24c839d003d597e2b9856d009a39241d183db07a6175c2b88d95073a27f4399851d2a4f05940b0801e9f3315b42b989fd0e6615c46ca848b09ae1374aca85511f32147465f8165003d3e662b9856d0aa236a428f8f990ae615b44fe95a69f3315b42b989fd0e6615c46ca95951682038c24581ab07ea16cc44886b105160a7cbab8caa9c9315cc2b689fd0ae236541d1804d071a549cb958d591a6a0f347968f57082e10647cc965f1c915cae1c68f812d4a15c42b685731b2a363cb95811302360172baac04d1f1a15cc2b6855531f23562b95cf8d009a0e8ca9383d10ae215b42b98d9509e6627491e878b1b4e1adc6d4952da82a1832a93c5730ada27f42b88d9507965396a358d3589165cacad484ef0f161bb40e293090b660fd428e43a38ae615b41d18d2b1a6a35361bf95f09a6b34d41c695269a6b15b42b983a31a565a74a7243a3809a3e342b5856d07460db4996848b092e54b469a8f6b2ea6139c1d087330b660fbc98781d30f3a353468fcd4b08de347a6a6c56b0ada24643dd8d4f0d6e3532ba9cf6b088e11341f781cd31b616caa96c3a3009a4cb4245952d06fa57c679283b11e7954b6694932d07420e8c273804d06da15ac6ff952d0c1e18443dd87330f3954b6332974e8757175c1d5937887470e8c99655278bae3e02a72c37f26f33c941df8e229ed307140e68f690a390e8e0268c2707461e4c6dec78d087e57c427843a3984e36f402681cd261e0fc408b83a31de70da400f4dbd984e0e841b4804d09e21e2c3748549261e367e1f785b28a93071c220851c809b15cc2b785710ada01342a48dcb1b3a309cc878c77b242350a613c4ef09da07343c9844c914715bc2b685731b3a1994baa8f80912f0bb4b0745498a9204a2433c4691ad91526451804d071a3e3444b84a9315e2abc43383950742152430585930f8207ccc954aafb0fa1b94bb7489791464e8c0268f8d0ef215cc2b781ab0eea309c27893c909da06f42c6987d263e147c3e088970ab231dc6738b3f155e36846d18d9f1aae0bcc19986391b1b53941a84c77984e013427881bd263e1f04276856f072a347244bc56f324e36f46b1839508ce225a613c8a327461e0c3c986e50b1652c498f851f037e07dc63b930f184d31de0268783263e06f4277836903ee162c28f94b10dda1b94374879311464e8c2b785b30c4a309c1ca868f1a39309e2b9856f036606ac3ba8ce7167e355c5578da11b460bcc1998bebabea2f66a93835091474e8c026838d1f1a15bc619855b0f6e4c7c0de81f711464cdcc5784f106d21e4c37486e50dda2f641ca8d1d0c8f191c3474bd98ae615bc6738d8d167e2abc63b8da101ca0b94b0748a38ade15c450a8d6d08d211bc69d8dcd26f24e14a0a404d809a04a4ba944bf9b9a0a0c5f54129a74615c42b78cf905022faa026d753184e3bcc9d1838d1f1a15cc2b781b303565f6c1ca84e719ce01346c684bf324e368cc3e87bd30fe57740f9858b155e0b8459f851f01ca2f6417e8333025231da25fc56f0ae6309c7c6838d2ea63bccbed8395009a3634273847b06da15ac0d981ab0ab61edc9c28b3f0b164c7c28f81c103ee355c3ce8aaf0122497c072952d1c72200445184be98671edcc5b404d8ae6309c7c6838d2ea63bccbed83950ade355c2b98c271f1a0e34ba98ef32fb60e542b793a319ce64b40df848d09ce0db42378d9f0f82508413d804d290a30cac96c573072a15bc9d18ce70b2664a66cf828317b15f6ec5797db0b1a164cc3e84c30c1a0f42bedd59f274615cc2b781b3035606f40df81f709e662743c187930b1662dc226851f1b46355c6738da1155e2cfc19982f32fb657d2c57d3a30ae615bcc5781bd037e07dc0f984f3313a1e4c2268d8d19ce36845578b3f2c870394b2158afb0fa4c7c3c187850f6e13ccc5799269de716a49bc931f0f063bcc24f839b2de53bce9bc931f0f0a61f42c985a7274615cc2b7858f0c9e64a491e839b285e073408e844d18ee355c6738da3155e367c172830b0c723bcac94c5a90b4e15cc2b785711b26129c1cb801907fa111a9bcc5730ade15c40de81bf247a364c6bcc3970cda1132613d7530ade309c3e08d1c9a530e347c04c27aea664a49d1836d0ade15ac2b8931f1a3a07046138d790cca1a9c987844d08d235b427383a126f21e72613c5730ade34a46648665261e3b8c13d9483184d64ae2b3858a9af315cc2b784691aad34766bc8d1d1a8935e623484751af164a60df931f324b1f04c9259278ae615bc4338d8cb24b15bcc9284751a3b11bc68e59258ade35142348d78aea715b42b797531a86648e2b6856f32415d4e2b6856f0ae636742b88dcb06da643cc918dbb091e5d4c223844d00fe6472c91c56d0ade3e346bb992308de377a74ccbf3040a3a62c91d90f0ae615bc2b68d9d0ae2372c33293d5088e62cc0e6807f07fa37849d0862d0c4a1adc3c187671bc564862348d768a9312a42a4591f888e11243c99913839a13d2c88c1c70a3964362b8856d1ba664062b8856d08de35baaa3c44708921e34aa3555b8a2a145c3c6955aa99b) (ReplayFast.packedGroup 6 0xe346718c271a371e2c273854899c7074c0e6856b0f3a338c1b483a10e65338e27a850f088d31ee4729352888b0e340e68793088a13ca44cc89918f533162378bfa98f73ca420b8f9097d737ec20b8e04968b1514aa894a49133105420d8f3090f301342b58483b18a1b521f6c66d074211321f3c4671af50e3602685730ade15c42b6838d168a1e4c332867109061a5435286a3184e13c41ca843f038a06f498f8d431bbe119c7a78f6f1da20344244889910f20fb41f38eaf00ce5ec25a2c38d009a15ac987844d156a0e541d08b450c6a15bc9948d1c968f35dc23393291bbd2d161b599171f0d2c8e1b59916956b63143518b22871b0e3422683a1261e0fbc1b5804d0ad621dc2d98ab516471a7c0e784f090ef0dac35185b289d3105c33d8f2c871b01341c686a309071e4cb9f8f6a871f38647ad84011e610e363c98dbd184d01367c6804d071e120c274931f037a06fc1c688771a7e4c3c22487930cda19a41b484f1092e16ca43bc38d071e13a498f81c1037e06f4026858b0a96120c2b5887713c634a455a87931ed6125c2784ab58e661e7498786e91b3d21de1c6838f09d24c7c0df804d0b16152c2a6851f2962120c9d1846f08d22c8c5a288771b922ad469c4b45998a2ad46794b2396462d3c55ac39527a921de3bc81b30eea0cccafa8805123e1d5431a93291a6e628cb30438d871e0134274858b0a964e8c2b9838d19c60a045eb438d871e13a498f81f7037a01342c5854d0a3e52c424193a3071a3e342b98d1b2ade627443b8b4519de36bc5a3964315692d162b981b303561dd435b8ced168a2acc63d833305ca2faa68dcdad1f1a01341c784e90b16364498f81c1037a06ec2a684830ae615ac1b48e391a3611a4696923d0e66147424b84e71c3d346e1c784e9263e0704026858b0a96120c2b586e5155e62d42838e232676346a71cd31f0382162c2a685730ad621dc3728aaf0a0e125c70fd4210f3936b61c784e9263e07dc0e081bd009a162c2a5854d2962120c9d18f8d0ae615ac6d686e5313a1c5caee82e1155e141c3ce97eb1c46346c70f4e2387920df270fc5731536357c66997711659346e7c6804d071e13a42c58d91263e07dc68d4dad9b5a21da6c8c5052a5a51bc72444e9809a0e3c24187831bb213a43e093a30ae6387c6718d9105062f5a70fc5731f1a0e3c3de87b709d221dc3e08dad88de36b435b8daa9c33101420b8f1c9bb3152cac28db7837a1632274c48309d235ce3c28783316113a602684830f065cfc694838f0f821ef42744d298b520e84ba944e98c1634a2241c38f0ae213a424187bd0f82349e6ec846f1ae5120e1c793a3009a3e343bc8573036606ac3ba85710b1652c498f851f0a9a152c0fb8db71b16120c6728d9b167a3554556846f08d20ccc0728d971a4e530430486351e3536de1c7804d0b16152c27485711c3236dc6b0846f1a6236d433286090d2138661c7931f037e01349d18f8d0ae258bca96844b261e199461f4d1b9c7239bc78e44e9871e01347c685730ae2386468d86b709d2162c98f854d037e366c69f930e89d33e3468d86b7071e15c43e087b709d235d269fd62f2a59346e1c7804d0ae615c468d8d8b0a96162c3e08d9708de355268dce19071e01342b88e1f0a965e1c2c5858d2abe1f040dd81bf07de4dec2268d3f1ae216cc23a83971a3534fe2b8846908de52e469f4e1f809a0e3c2b88d611c3e1f04be94e1f8ae24e8c67881b303561dd42c594b1263e147c2a68b4903ee36e40488ab706660bcca944e198dea0e3c0268f8d0ae21e142c5854d0a965b8c24186652fa613a635b83a388de376a1c7c3a3071e0e347c083cd0182388a1c7c4e91f1a01341c78e192a5a0e8c22384490f2619940e693a1321938661c784e9074601342b8856d1c32387c1b4839507320e5c6d9873309ae13742a4851f0aa2154c0718dd716ae3cf41f895a69e7b15c42b681ab299a4c3c65987931ed65cbcbab4e1f9c3213a402685710ada309c6d98e1f07e259d270fc3a309d20e3c1e9856d0ae2309c26e8d6f1c3e4f54bc84e1f8ae215b450b80b101ea017270cc38f09d20e8c026856b0ae215b41b68e1907a63e646d9849309223dac223844d07e214440df81d32a7938661b6838f09d20e8c026838d0ae215b41ca8399072e36cc2488f6b0b660fbc98781bf039a02b46b78f57079a2fb4bce8e1f080238621c7c4e9074601342b8856d06ce58bc1c78f3d072a0e646d984930922007c7b583f1015a4c3a79ec3670ae215b47cc8db3092612442618f6b2a8e11341f8991c871f58bc1d183af071a3e342b985712cbe3e041e48e231ede0e3c79e565f879e3e027ccc4972ea5392673c84b51edd13a61d1804d071a15cc2b8856d1b2a27f4274946b1a6a0f247c044e99c9215c42b685731b2a0e8c0268f8d07b60f4c2eb839d1f32363c274952d9e4a12c425b8f6f0a0a3de2274c5730ada3e340268e4907460f6c1e985d70ae236541ce8f991b1e597c273952d09d236a435b8da70c1236945ed972b15625cdc182976eae6f15cc2b6871b0f7e33a41778eeaae570c1c0a244e99f1a54b42b9856d009a39241d183db07a6175c2b88d95073a3e646c799151ef227f4b2f84970b66139c27484990ad65d546ac98b7028154b62b9856d13fa0e8c72483d307b6175c2b88d95009a597c24b84e71f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x631469b43ed87de0aac02683ed088a1a8424144458ad60134155844507da0fbc241c36b0b6511163518519038a072444d98c485570e8c1c6804d0ade15ac2b8856d1b96285c6d984830556375c363872f1ed655741f785b3088a11341cb85df1c0634f43ce83bd2c7637ea222c56d0ae20e8c50b838d1b6601341558dd70d8e15bc6e584830e5e3dacaae83ef0b6615ac0e381d308821464b36932d09920f42155c3a30ae215b42228483071a0e8c2b685711b66285c2b78dcb05562d5cb96815d091204040cf88798cca15b42b881bf089a0e5c7b944898e6616cc1f7851a8557013424183a30ada15c42b78dcb055615c42b68f0b0a8e35ba241c38d074615b42b88db30ade372c02685510aa6375c5ab848305570ccc1988cfb1966059c39d832705560d52241c04d07460e342b685711b6615bc6e585510aa62d5c6b78dd70a3e1acc3bc81b30eea331a222d7911add0e8e2c58d1d0746152c09443a39a3a0e342b88d612fa601343328571071a34742b78db11ac2162c2a6856b1a620e8c44f98c48747199436a85930c1206fc9d78d7b261e0e5c591438d8ade15c41c684830746156c2228b5510f263ac2378b590cca1222222c38d088a120c02686b315021e3450a85912ac206ec0fb8ac12ad21464592c6a31ed52b063be856f035606dc3ba857115265d945604a159502120c1d1838d009a15bc2b8854d0ec62854c134a938ade15c467c82f315812a061d18483071a01342b7857109125584c7587631ada4ed4b4982b7158212fe0728c4089130e8c241838d009a15bc2b58571091233e44e6854d1e922c941f785910d3e16cc0df85df08991226241858b0746120c1c6804d0ade15c42a68763265212fa1d1c483088a1bd41c684a9009a15bc2b585710daa1a8434f84891ba2566c5ae83a30f3a4d9c1a28cb51a020cb46fc43a38ae212241c68d750cca0e8a244c04d0952111437a86d50d3e1a84241838d0ae23644acd848910f22a04332846f16b12a062b5879d113f070498f4489809a12a422286f50daa1a7c35186a10d2a3d7c2b7856b0ae22a043ce8dfd1bea0344244889f10560a541988df89503120c6c8804d0952111437a86d50d461a841c685710cca4c7c9d181bb03ee1474540843f152635ec2f38dad01ca598a6d6c46f15892a4e2548a929b3f0b9c7194d9189060e340944d4189d23e1a69fc2f927692a0666b8d752efa2a7a43cc5711661120e22286f5071a12a4026856f0ae215b46e58a8110f2120c5ab86d51a771a843519562890715c42b68dd7095215ac2a28e011a7619942414d3b8ae215b46eb8dd31ade59a4c6f4879871a2a0422286f50952013443c965d0ad215b42b8856b2d4659a433298c51bf20d143b88cfa90f30e342b8856d1ade12a4a35856d0ae20e345408dd7088a1bd42548beb10f219946e98cff8c723e1a540c56f0ada15c41c68dcb095201342b5872f150215543b18d6f19fe34ec987844703a61524c6293eb1c3a51ac8364d3b8ae215b40268763142e609a67fc56f0ada15c41c68dcb07de01342548a811ade1d8c3978a170d92609c2d983810ada15c42b58beb2cda1a24bc84c41809a3a1c20b96231ccd2a062b7856d0ae2372c3978a17095215ac54083ef1ade31045ab85431e1633fc99195e1037632cc1968cfb2d260d6c56182b701ca39e267fcf0b0ade15b42b88dcb0e5e12a4b2b84a30a2239fc19380e519662b0c196969319f53106397815d260a1a8cb2b85b31ed6067c0df81c1312e1132540d6eb0d46556a51ec1670e760c9a222c4450ae20e342b68a3d16ae2a045618f95009a1b3c1838dd718820ccc9f18cfa98830e342228f950ada15c451e8b57009a1b3c6eb8545095215a47854a3d888a15b41c685711f2a285c02686cf0d8a62f47b58cfb147a3c1a540c38d088a3e5402685710ada2a045ab8a170d661de40d587750d9e1b14c5e8dd71ed633ec51e8b5b1242214c48882ef17d92d6e3a985411add28f62b8856d142e15bc6e58a3d0ee12a062b8856d142e15bc6e586b30ef206cc0d587750d9e1b146eb8f6b168a0cc46598a3d96b65142222c38d009a1acc3bc856f036606ac3ba8571088a525498f93a30b1652c40df81c1158e04a428f9495071a0134359877903661dd42b8854d19fe310454f8a3d15020ccc663d5512be931061c6804d0ef206cc0d587750ae23104598846f16b219949ea86090d8a331a67fc04d0ad615c46ba846f1bb619949ea8609318a331e987839716461a22620c6b3168a0ccc19889cd192a1b14a288f6b16b7093cc5f9366958f373c5638cff16b615344338ddc888b0e34254844515270df45494b258e5e15343ce81c10b212a4eacd804d0d661de40d981ab0eea15c498f93a30b1607dc2a683ab198e2c945498d4110cf0ccc5a243ababe20eac9f74445871a15bc2b88d3b071a15bc2b88866871b0e340df81cd088a310498f856f0ada378463b8d398dca4e82620c56d0ade0e342228d1d1a72350c1ca80b31882074c0df81c70ad634fca17956f25ca3a646414d7ba8d60f4269fc4a9009a1acc3be856f035606dc3ba856d159235ec64182ed1a7d35ee3598ea52fba4d0c1708d3fadaa01445f94d39888a648c68ed525071921de20c8e4a888b0e342228ce31a3a346c22383ef0dda21dc0264d3786d65d4a696cf79082a0e047924d1d888a) (ReplayFast.packedGroup 6 0x1f14388877107b51f162b9856d025201342b78d9d075615542a986d5317a33a421f860b1a560f443b8c6091b4a0a0c5ed471182525a942d685730ada04a42b78d9d075635642a9804d08de369433083ed0d21182e094937927de5a94af84589883e105c71a450b8226110e0f7814087570eac21fc5730ada04a44fe85711b2a15bc6ce837f28d6565469a839b0e650eae02681290ae615bc2b68d9d1a7605744fe85711b2a0eac6ac8899071a4bf491e963c8757013409485730ade15b46ce8d3b02ba0eaa1f3c2af064d0eae2b9856d025227f42b78d9d1ab22264c7b838d0b4e4e0c7a9438d8e662c8c28d42abaab21d4a094c2ab075635cc1f3856d0252404468f412985561e0c1d5973f025234a41c687850f0201341f6848b0b660fbc21f43ab8ae20f9c2b6838d055601346b783ab2f220fb63dd87b50da90eae2b8856d07ce0aacc808dd30f6a0aac1f385710ada35bc1d5838d142e04a4aaf83ef0b6664046e983ed10f20574b1b43ed85560f9c2b8856d1ade0eacc808dd31bae1f0c67d8b570a8e0ccc78543ab8ae20f9c2b68a1702520e3415587850f02013426784c5087e0fbc2d983ed075634f21f6c3e70ae215b41cb83d10c0a5e421f3c12905561f143db87c10f7a0e34026857107ce0fb42218d7119ae35d428585498a961b52285c04d0d661de40d587750ae2638ca8e8a9f16620bcc19984838cfe592cbe2444382520aac3db87c10f020134221854b2abe16341f781bb0c9e1464264889888870aac3db87bd0a150fb61f382ab0f821ef42b88d2687cf04a415587b70f7a0e343c1804d1bb21b521d0c333088904a61c682ab0f0601342b783e70dea0fb41d087c10a9204a46b984430906184c9f7454985560e843db83e70dea142e1c686d50099110e3e282e10f06110c6b98a9505e633221d0c3ed05c215bc2b8856d1b960e842a48c8326865f7499b43a18ada15bc15583e707da142c6a185711b961bd43c1804d0b122b24a8b93c90742132491798d927dd16262b6856f05ea2fca2a4c56d0ade0aac1f383ed0a16350c173860b1a05142e2b7856d0ae235cc6e543ed855615bc2b8856d07da372c2858d731a85142e1f682ab0ade15b42a4850b1bc61ed433f8dde8a170f9c2c4890f10a6241441683ed05561e042b781ab036e15b43058d030a165f12305c2ab0ade15b43e18e0c8a930f9c2c483ed0556013435987790ade06dc3ba856d1c1a1ed43e18de30a92340a2c4c04d0d661df43ba87068a931e044828907105a23bc3a8850b86660cbc5af8cb725de5d84145964919050fb61f68128890713242678db709e10fb61558d7332490f9e1c682ab07da1f1424183e687db0aac1f687850ade15b46f087bb3166390a241c2e107da1e0c2b787bd1a0e110c56582ef17ed110e08981f731c6050cc7f93c887cf0aac1f383ed8ade15c42b68dcb0f7a373a1f3c3e7055601342b7856d1bc21c4477543e7855615bc3de87c11bca35cc1f38d4687470e8c17982e714c90e8e54182ed18b50e3615584430f8a1edc3e087bd0746013435287830d661de42b781ab0eea15c41c68dd119f2373c1f698e30a3e120c22282e105ce532463f44838ade15c4199832f16aa4bbc65844458ea6538cbe243ed8ae215bc6e68dcf19f2374402686b30efa06ac3ba8a9307da179c382890f10a62444199832f16aa5a8c65843ed8d023e021c6c2ab08861edc3e087bd0746013435185a90f0a1e0c1c6839509e24cdc9e4860b037a163428f83ed088a0df49f74445809a1acc3be87790ade1dd46a38d451a92319454a82ed0e0e3e04483867b2fc9110e2b683a30ade0aac3c18785009a1a8c2b88dcb08860e321d1c04d0d460aac3c28781087e0e8c1f68d2d088a0aac3c0804d0d460e8c28c81c50f0615c42b684f11add11161558781009a1a8c1d183f18a3206ec2c643ed8d9601321d1c04d0d960aac026875f0ef206ac3ba85710ada0e8c1f6856907e2375c6d986b30f761f0c6ea8cfb2d461dc45ad892110a65f1417982e715865cd4640443f888e152498743f18ae215b46e98dd70b5a35bc3278cfe87db0e8c15585710f821f141f69593187d0fb6155804d0ebe1f043de85890f8a0e8c35185b10f121e143c0856b0a924c3c28583f103ae4c1c2d6864f0a9e013435987790ade06cc0d581b70eea15c41f68ac71f0e19fc5628cfd1ae22d646ed833305e653121f6c5711b7236d46788d61169218e41998f1087470aac02686a30b621e143c08783071a152498783f125bd0e36c89844c855701341c683a305560fb422286a30d3e10fcc8f839509063da42784483809a15bc2b5856d1b76350c26786c3156a4fbc2f388a2887f013422286a3055615ac55a843f184d11161558445113615ac241489b86da0dac1b4971a89073dac69497530e6616cc1f7930f03a6346c3ce444587da0aac1d1838d009a15bc2b68dbb098a110c61343ed85560e8c026856f0ad615b41f6844509060e541d0843f1a862ad45918b4689070aac02684830d46309a241c56f074615b41f68a1d05560e346dd8f6b089a0734222804d184e636c2648b23113235da222c3a30ada15bc1f68a1d05560134222991f164a111a222c56d07da0e8c2b782ab08870e5463b43ed855601341f6955b2a8e1a8c273844319c64c3a221c669210d0fb6155804d0ad60fb40e984430882)) (q (ReplayFast.packedGroup 6 0x13435987790ae606cc0d5877507e2122c91e8d251a5e330c4338a8e87e3059427393a30252013435987790ae606cc0d587750ae233946cd8aad0666219c6c5854b0b16646c3e082f30906365a1c6c1653206139c9d18129009a1de42b981b303561dd42b8838d0d421a8c21f8ce5167a11142a583f0887f013434f81651bb210fa222cd9b1b161acc2a2886706662ab4c3f8d992e6a11141738c74887f013434f86a30d4216b40b284e7274604a435987790ae606cc0d58775155e13c49e481c5037a164c28e85190a9e4e0cb348589097e2cb21c6c5710eea06ac0d985730ef20134094816507560db40db81bb09ce1ccc2d9843f0a96122c1c688991aa9139e3db854d0b1510fe2b88775035606cc2b98779009a04a40b283ab036e07dc0e093a30d6615ac36a87bd0b16141421f84bf071e18843ce86e51b1633946cd8867155912fe6698d5f1536219c6a9443f82ca1ef40f981c1025215cc2b58571167a2cb4372846f0f3a19845a143ab836e07cc0fb81bb27461acc1d583f50a961b545578d8b19ca366c556886716790fd628c87810b150eae2a69322836f4c7c2c6987d0ebe15220b2c1290ae615bc2b8856d1b3a36544fe843f0c8e0e74a9385730ada04a402683ab0c8e15c46ca843f07360fd41e48b41073a5a940b281b71562044c25f84f10d3e1b9436a969319d227f42b78d9d0e66147459194111f0e4f846ac841719560cb477d44bf8ae215b42b981291b2a01341d58647087e0e6c1fa8b41073a5a940b281b71562044c4fe856b0d46139c2d984bf0daa3564c7c82b702820704a0d44bf8ada15cc094864707ea18246d2846f1ab106de2b9856d1b1e2d044fe856f1b3a1acc3bc81b303561dd40db8713097e1a8c2d987710d9e36a225fc5710ada15cc6ca933718f21c4477541658ae615bc2b68d9d13fa1ccc2b88d950ef206ac3ba816515621b2c25f4165891627f4359811327921b946d381650a32147c2698551028205146d481f505c20e84674416582ca03d49e044bf8ada15cc4fe85b30ae236542b78d9d09164cdc63c85e70e661acc3bc87750e2212fc6d395bb120a241c41688ef2dda0a2ca9389fd0e66147428c94110a3e15441958da919560cc43a944bf891615ac37287132b0a37dc0e293310c5214721fac04d07ea1b441fa804d0d8a15cc2b681291b1e191c2b88d9507ea1b9421f839b07562d044fe856f1b3a013435987790ad606cc0d587750b6612fc55880e509d237cc74287711b524e9c48c86211b4a19ec7434771968a0cc4655824f28a113a65588d8f16821acc36782b71b521c7c5a287bf066633a225fc5710ada15cc0948d950c8e0fd43728bdb060e62b41428da487eb10fc2b8856d0ae604a46ca8647073a27f42b78d9d2a4e0fd20dbc5730ada363c6d385711b2a1acc3be81ab036e1dd4072976505c21c4473c8c7905624d0a1fac5730ada04a42748d8f0ade36744fe85711b2a10fc323839b0e660e741d58b41009a51ac3e286a3093216cc00f83db1ab20fd43b8851b1562040cb2e84be8f8b013409485730ade15b46ce85711b2a27f421f864707361ccc274946b0756146428e8d590ad21d8c3af87c500f616262c488771e611f162b9856d0252356494986891a8236923b8c1290ae615bc2b68d9d13fa15c46ca843f0c8e0e6c399839d009a15ac1e587710d46126427386d50b66007c1fa8d590a3611bcb2e875f1b4a2facc18879c8ee3191c21f83cb0ae215b42b981291b2a15bc6ce89fd07361ccc1d5804d0a3214749e4869f0b6659741fa8f871ab2025c2c444e9825215cc2b7856d1b3a27f42b88d95087e191c1cd8733073a0134245877109d22ac4b6293c90f061e4ca93851d1646356434498ae8ee3133ca93851889d315c42b6857302523654323856f1b3a10fc1ce89fd2a4e15c42b6857302523654323856f1b3a369c3e295850f261e0cbb5848b13fa10fc1cd873307562d0428c851d0aa22c8ca088d591b521a246d2945109d21dc465547c58ada15cc09485711b2a191c2b78d9d09164cdc63c89fd087e0e6c399839d07562d0402686b30ef21dd40e281170a32147428f84cf0aa2356498d8da931fa16243a7891b105e5bb4145832b0d9632ac591877186623c42323c56d0ae604a4695837f0c1510fe2b9856d025210fc6a68d2a887f15b409485730ae23654026843f0d461a7c276443f8ada04a42b989fd0ae236542b78d9d29ca15b4094857307562d044fe85711b2a15bc6ce804d07a210fc3b881132a2e62743c187931a6a183432386d48ee304a42b9856f0ada36744fe83ab16820f4421f873307a6012c2b88d952ade31e42f3804d15621c443b886e5117a369a3b8c5730ada2ac42f38b410ae236542b78d9d0ad613ccad481bd039a073c6c780e52c1e369c38993312e96397a388c2e917b510fe2b9856d0ae23654ab78c790bce15bc6ce86ed285e181cad48ab11b4e363c0728896875715c42b685730252365421f860b1a560eac2d4839b0f890eae388843f0ae615b4094856f1b3a0eac6ac85551b52147c0ae89fd0ae2365402686b30ef21dd439985b30d461a7c76d9337279213c49c1931b18f22ac40de8589278e1d3c7c38cab1242193c42987712a0a33a23b8c1ab0eea0b9419783508e2315b40948573087e182c695856f1b3a0eac2aa8553009a16b436a98bd19d2) (q (ReplayFast.packedGroup 6 0xa544148825113a206473287e309ee3e14b188e2f1e99152673b8f0503820724720819b02f21524782802d068e0d2c405825b1d5a23b6187826515d1202e7c58f05005a1e443c4834906963e143b3874915ce2bf41028af08a9339dc7828e4102f207040e4819b005a073c1a381d306920d1415a818502860afc5188af505de613227dc06d02fe1044049433b91da3b3c4058e7709f6022419d8f8504b63ab41a381c103920d2c782819b02f20c3c2a48ae891db202c0e781d30f1207040e483490f2e0d1415788c1854e06140a1871b1225202e19d8f8504b63ab478281cf03a607040e482b31182061227dc33b1f0a097c720433b86763e2c27d82af1d9d13ee19d8f8b09f63ab4405881b104e3c14187802d039e074c0e081c905720ad473b818501960afc148480b89f63ab478287e38c3600b42e7c30f1c9d13ee19d8f8b038207242e784fb04b20ae40cd45cf8052096472044fb86763e2c15c8f0506960d1cb288f4d1cee032c12c840b0c323904036817901261f843f187e510c64ccc47683eb01da3984b4284f709521cfc2b38f7686770cec2588f6d2c423b3c25e8e77096e3ddc3598635005a073c3c881d30f1207040e487671e0a13ec720825903323ab4159830f030a0afc40544fb867612c47b68f050e92588476785bd084a13ec7a696531d5a0fd440b960a89f70cec25e8e7709623db47828029084a1d243c886350f121acc3b396211d9e1a642de835f005a07f40e781d3038207241a486191d2e4d5c9a78431056617042e883af030a3cecb4e82bf1c42051c0298a6c867716f41af834706962afc75696511e9a186420582591c8200a4492806d10ae218442e88630fea23641f58eb90862173c73b88950c3200b40fe8dff0676083476796211eda1a5c0668485306e13ec24088110d7603ac36c95e50e861734b26420d904607f434c80cb10221f241068e9c8b9f00b40fe8dff06760ab47678699102217442e485cf0b9a3cec7bf96a51c4200bc00880d102a61aec35e87a10e821d1ca7088d6957f2afc20b8f62958716b42524abf8b7a00b4561837b04ca4c5498b88e5157d2b0e42d88e7157f186c9ad8f04957b16a43084ab9a0fe0ec48394ab78af2542a558c6a905490c6e0a7831a955707342774a9b8f8252c228bc4df2d1613720b0c1610926145a275c4eb075928064e4897d05e2280254ac619080a190a53ac341020e2022450c1c5064d1306a3684c11142231251dc52307be1614a95850292870c1455a43c5878a2af44a0c7bf060a0d52449c7ab2dfd0f164a08abf0f722b0455d864d27462ae41e2846126522aaa1e2ca9b1476250455f87b915822aec9d18ab9152a1eac55a82e12a0a070c0df81bd0c9a293c0ee8345128a1614463886f04f2296ca2b85e70d362adc1e2864d0cce515c138824b310e224a1e2cab915220154b5483c50dae4e5a4a0c94127462ae24a0ca4f15822aeca828ab5037e0be44a0827914b5250655d8a9b1476250c4a09521264e29d4981865d27aa2ac2560c285149d2ad63e1835495632aac557c46129e52ab639a9750953f11b4a4b4a9d85f20d4a54dca9b317a2af254dd3a3157207c4a828abb27622afca2483530f061e1454d8a9d05f2298a54ec2e108ee07ac52785f70d362adc15e8945153a02640e381cd1dda02cc279819f15560e0c28f86572fa92a76138827304924c0cade4a9b83e2541455d827f14b52a5629e8a9c95271b3c38e4a8f8dce1c7a541cfc521ad24f649e801e950348649cd923694cb107420d9078852703441494a15942a106421292ba942b49f420f926493eb1e4c8f082dc93cf18941fe49199232414c82b840120a9246648c91df080e477248cc4193011243e2d8897913ea278c4f789f713ce17dc35b86d52551241e20b92e0917b16f42dc85bf25b5228e95984192135227e3e2864e913716e42df92d49133478c90184b321b5225e9c9841f082e41ca43cc2f12d9121de56782ef1a21219e7718260905b20b4c2092970826422a416d2b5213a101c95247c58b4e18321d2c3a524a51df69149231086648aa3bcc5ab0c191dd62d7864e8ee34cdc9814711aade4c8447a46c386961f04333879c8c8f1b9c16d460baa32066a2c4d4210d15082e10587c88a9300b41a3834915aa081457944e9804e05e404944bf8662323a241d11f24ea12cc962444585f652ea21fc65f2e2d0fd630d864287e32cbc6b5853f1ac901ae0ff806b0f910eae23598f0874b4a4425892888747033425a8697090d0e863e1868a871f05740f9854f033d0e360de835a836f1b0c2d941b3869619bc3ce41aba8421a420b2c1e1293d04a62eb83a4809b05940268129035606cc273858d0b1606ec3de83f50d46132436a41b3825205940d5854b28d506ae094804d2c460e32094c165274604a402686b30ef215cc2b781b303561dd42b881b71b26339c1c683f11b460eac98f987d0b261e0c6d083a1025201342b9856f1aae59a421f838e8743147c9d18ce70d66567c2629337167e4f241d183a0887f04a41fb93910c4a16221f8c129009a15cc2b787631aae0e3c9c88588875707cc59f851f06660aac0488d56871b15cc094856f02ca4e8c673858b0f8264a20dbc1653206182c094804d0ef215cc0d981ab0eea15c41c685a9036e0eac0de81f707e22cf491e8b2087e3059427393a30252) (ReplayFast.packedGroup 6 0x126ca1e423fa4ca423c8ad92352322089c8ff82b3056a0a9c88792bd237205e411f881d1171309e12f83cd164930863dd81aa97d709e41408c1896bb0a0460a4b5b8ad215945acc50509b92d5ead6856896ab32fc2b24b4988ae33a25a2c5bf289522762d6889c96830da41cd972885130a1413c828894630da41cd96c50b6517be1428cdc862b06fc139428985023082006c5ef062a00341448a30967b03ec3f846fd88ae2f6a144c3cd23f6482437e82890d1a02fc12f90588dfb0da4115913b0bc62cfc55f930326421bf4b9a8299049650f49eb8270851347ec05f905917a247ec1448af988da3312518c03d00b9228e8fd8417241520869a5913a89370da41cd81170935207e12d826e8fdb1a6414a449b89e2126c2d946fd86d2178c59e93028df347ec20c905889d71ed43484289a3f6100420b91f1241618949be84e72c39099e107841723fe08ac89c420fa42608ac89e41258802102c95a412385120492033c41530cd003600686ff00ce03241a782350bde00f409182b9055e2cfc27590d1168242b2091c00d0dfe019c0648235062a16e42f783cd075e4484b8882ad2382048c96b8b3f22d217242ff88db1026083c12d919a824716e420b812306ee00a484f86f90bfe237c473935304cd1be62ce859f051a099e12c919a8247216442d87cd11ce58442ff40c9a48a031e15c90e280cf003403386ff018e0abc92240c7862a17bc01582350b720ebc8d69231167e45142e485ff11b62384409885f041e4eac8be825b2485019e071800d046a0c542f783cb079a0ebc01e8369069e019c063801f01920aec12f8b3f09d6017434695e32d99032606280e30dfe16e415780df258e12cc54482ed04cd031e01e85ef001a08d41a780e3079a031c1578b3f09d603240bc942316824142064c03d0bde0c54006823500ce0f3406382af167e13ac1b4801f018a0d3c1d782af005616e437a8af905da2a2407384a909661fbc3f688430f9a0ce42ff873f0b921b543519160818f1bfcb8880bf213d019e18a802b001a1bfc11a85b90bde0ebc01e836900ce0064091837710ae218442c93170fca1f3427485ff0b3a172406398fd00f2032437c82af233645a447e826326411be659f9133225a0c3c12240c7a13e031c8244123869e003437f8235062a17bc1e58123112e0a24092808500fe020c37c84150832426484e909f209e1d8c157961d0646414455a8e828df3003411a83cd2e2246341578323236a2cfc187915904da09945b84289880210348454125a52e10648414123803216e41d7803d06d263f403c81230b9217fc471881f10420494144918a824b1004717918c82470324200840b04be4ad2064d2a722ae031e1578b3e801b0c542f783cb079a0ebc01e8369168a4acc15782ad25aa490488e86fd0b7e1be41a7802b097a0de442b8861262e218c3fa87e5001a0bb4092812304ce007c06480c711461004c7e92a2818f019c1e6803d06d213a484d98fd018e4a8a064c16f019203b2133c0df0532137462c8ab518f9031e7be8f8100ce01e41339196801b00ac1bc885710c64c5c7be8f81151228c400680c5018e03240ba8179003e426c03d80792546465c20082678c3e0fa412282430cbe099a5a2c3cd237a0f349208b4516920f34b1a83cd25663e0c01e836900ba03cc0988137003e01d45924b4985722d1253fc3c514fd2d1e3c187930d212d162f783cd007a0aec59f84eb069e45941138b41857e2be218ac3cb079a49cc1e58b4123c5099e18a824304ce4f625a1c30f1caa09125a0c5ef079600f411a86ff24ee0abc8d8921f069e2cfc8a682bf09d62be65c4957f06aa0d4c9ee87810f8606ec57c832718a20cc464444eb86d20b5c16c81cd022a1e4c2ef869f09d616cc1f9930e967f0da42f1930326422c8c124824b022a2cf6b9c85b296474c849819483268650fa2f7c3cb079a2c8c59e85ee8f9f4f5caa745efad820ebc33a92b324c25c442f782b9055e442c8da92310196097c84581790f9e4ac43b18b3f081a587494b4b3f80560ddc43087e52c1a096c8c647cf8056108c25c87cf06ed2cf61e696c10d02097c592c0bf21352c8e8fd868124112c8617c95e295fb1f0ca344af382124d7caf24acb8cca5eea564d2d325aa1d249204ac78dca13c2562c1e10a4e161255fc1110c8928c6a2c80e891db1bc4b8448c1849e1ce4195489d84964daa3b8c771287d0e4e78b83928a1318b428483fc902f3b8ca4183f89017088c9f2803f04e11f8e20f91b48fc3492425e922086031b9c1804791852e50e23a6c643102e4efa2a4c14f0662061a0d3c533034d0cee142820b850e2ee20e9c20b1d9e074c1568e7683a73c140e98f7704163b3cb108f6d0f221e240e081c901c605f4257819f055e3e2c3b484db1ddd074e2a4820b1d9e0cec79181cf03a61e240e081c906921e5c1a2946f1181152619d96231e45082e19d8f23041651bc01681c10392073c0e9820b0566061415f87970f120ae438d8f8b1e0a1e441a483451eee1da43a58c8b18c60bc45cb420b9e0a00b40fe8791068e1e240e081c906920d2c73b80cb0a923ddc0cf817d0fc63ab4b28825b04b23d347c2876b1c820d8c036874d004e13ec57e8af104161f823f1c02d068e0d2c47645499cee032c19d8f231e0a00b42a482592c4651ac7568f8b0952130c18786991eda)))) (q (q (ReplayFast.packedGroup 6 0x1944600803d00ba33c41e5838306d217245e881d32e1a3d9cc31908b11860f74048888715c6401c0f7951917ba110499f860a8b9300341078c410ca200f402e846117ba559c2e44651807a0174678800d041e08441e683832e4e1944108864d007a0174006820f07960f3466386e92ace2bf4333938d31965c1c123986317aa2ea45ce832f19651ba63d581eb04221924326800d041e0f2c1e6803d00960e0c1b486e915961a44a7387870f122f5c681846d0a7628c42c28be1118e0e5c45498e51a0e2df436c93772e6a2dba683c7ab03d611b42c288c711520e0c13d809d175e4c2c36c809130c6139456b92f9088204149a34d03975209ec5bb4be196f209ec5d54a3183d6027c5184bd7970a09ec5dc4a318f5614ec2c288c3110e10e41ee98628dd30e54b83839507361924326972706d228c4c7286e92792125caa1855f1a062f245eb95d517c1340ec3192b10a6e2f52663d727198e2dfc13d8bb319ff1f0ca234cc7979e559c33398cb17b6115cc31465197fa2f4c0f5863508da194457e8cc7271a2edc60287b10a76091c2c28ba3118a0cbcc01465188da07ac5c1827b013a19345db8c0529ce1e9429d86510cca56945ef4cf980ea5c7a678c25f0421339613f8a40988331046724ce7837a0734a81835899cb00346728211007a096c40e4ce58cea338e006820f313123b615388ec999319d414385ee998f199c2754cb7850a31d2006ccb7260600f41b4940905f6003416a95c0998b2edc5d1832f1809330e364966896430a04689400d996e4c0c1e6803d06d20bec5909439001a57045a385fe996f00f42f19303264208441b480ab00ba5cd465ad3d70b66189c1384cb3a0ce02fc9184cb1a21602fc81f4c7798ee294a655c2fd0e39322e3c086b096d71ecc38f4b07af4a2dac583833319792dae1968b6a9903559c9498c808bdf17bc5d44c89837e1e141384c83881647ba640d31b04dd31fe3de94b098ef0a045434c75948e0a1c5294c65891e045c56346c18d8216ca613d6ad25a52cfe07981428bff17fc96547cf83de624c0a145ff850a0a0468842118bfe0f34346803d06d20034620805d04224fd4965820f0bc64c0c59f8abf2e720a643e7421198820f34346803d00ba17fc1b4871d0d8a0ae41578b3f041e0844c4c810d27ae09cc470c1bf028517fe01e805d0bfe0bec98148df91be2f922ffc8e104b200f440e85fe91c300f402e8135027a04ec2ff83cb079a0da41308249048e182c00f8c4111c2083c61395672635309e346906d26261a045e84a1584e64c743c993c92f7523861a585e304d24e9406d8f1f0ee2237646e844a91bf0a0467948db850a0a1c5d64681a5d65ee22ffc3cd0d1a00f4990820f00ba0c0cc4c45c9987e6262133c27f1705090e84a84b1213d084634082430422105c133867d079a1a341078bd08423456413386810cfa090c2dc820f075e17242ff88db11c24c5c409885f04220f2c1d7918d11be422c44b8a148d034ad48b382670d020da401e801f048616e410783af0b9217fc470885f164a4274c7e8079184e5ebc98c4c2788024a92592c419142b00a41bb424384860f2c93a48df807a0da4c7d42438486099c107867d0b6a0ebc50a85c90bfe237c47383cb007a0da400f9261010a3b6492d4243841e099c33e8a150b6a0ebc2e485ff11b64c5c40982110796460a108c2650c3608440048242942b0f2c8a64459883e4112133c3cb079a2854592826700f601e434696c108b24aec93296912536102c61744598d1a01ec03c916525a6465c1328459185d2c9601e8ef2942b0da4a1e826d007a0da4124801e847f28548518a15047e423a22cc41718e9099e59292b2847f285420b9076841f08fc1e583cd075e31946138c7704ce49f48b58227041e0acc15a82a7224e4b6c92591c3005639ca133c3cb047e0f346138c7718ca0ebc939826718fe116495e82b523fd116620b867f06e6215c430885b10461fd4473845905660ad41539129249a471401580cb01da18fc32083310b420a5263fc22722c9116633f9353017e45e412c905c84cf0f341e5823f18ca309c9398c77075e1164133822722b6105c33f837310b6239c9a8914684cf47fc97f826706e6216c473935123ad116615982a718fe19fc20b837310b6239c9a8845898ff48d488791b90e9200ac34c944f0d7931de63f85bd0b7631da63fd27d22d622f411382b5041d309e11f83cb0456309c2da85b922a1309e11f822b190208d41e683cb18ca0ebc63f8c77184e00ac1bc885b11ce320c644915f082e02fc9a9904d04b244ba644c23f046a08ac1d783cd079631946408c7f190631dc613802b06f2216c47388590f9a0ad400682672c2217f2641d13d056a45ba640c6810cfa457263fc22b08b245348ac91670e92105c63cd8710c8131d6202925c98cb31d463c8c65286245941598235227531e663a8c79229e50c4159913698f308ac9394c7598ea31de63b82270456479c15a927e98ef453c8a982b5226d31d6632916522d208d415a913a984f309c11a8c75227e0acc8594c7585720ad48534c65844e08ac62dcc5b18ca4b5415a920898cb12f488e4c5b85664822613d0af057245b211fc3cb079a096c12f8c27047e31661159158984f309c12f80bf18a308ac8244c41807a017461fc3032bc520761b4826f290609b444e87932f76) (q (ReplayFast.packedGroup 6 0xe1c4e683850dbe27144d3860909ff1eec27f863528ad13fe393874f0d665cca1c3c6d72e7d062e1b4836d0db61b644d38ea51399054e1b6836b0116273ca6689b5067e15dc502851f03d625744e489c708ae26b404f857306961ed4982872f0aa225543ce851d139602440a781bb038a054c4ec87ab26164d7402580e301ca050449d4153b1d21b944d389cd021651542c040a7940a147c0f5895d1392271c22b809f014e1dcc21d888711861602053c95d1392271c22b8a050a3e027c0f580a702a610b431a842b0116273c4d6801b06d60db42c2930b118623144439389200e10ec1da877b138a062c4ed9305012e420a0c5c36d06d653344da851f0a9225542a98edb13961e04a2b85e70c1256e44ec415392ba272404f89c708ae07ac502851f014e022c4e7836706d60db4044809112aa5c3c2a98edb13b6272c39187a50b0a2314477808f0c6a41b2047c36b06da10a43a784b12529022e502851f03d615f44ae89c9138e115c4d6809f125a0d7427b83df031618d4053842d0852022c047864d13b6157c3d295d70e4a12a446188c51476221c45888ef02a6401c21d84ff0e9e172c32c86970b7e203442f87d1070e0de2053c87f1106221c46480a70875062e4e3836706d641b40f5895d1392271c22b89ad0036025c0c58720940b25744e489c7135a006c1b58a05012e0ac4aea89ce8317148c4ae89c90f3e1e042c298131186062c4da4a0592ba272422b836706d6249c50289cf0a460f7c842809112aa096c9799484940b0dac1b694cd056255a428a89b512aa071c397948513b608ec9c049ad935a25ca4ebc9c700360dac2ad8f4912aa025c4e780912ffd26ee2a782b0928b25144e649ad850a275a4aec67112b922ae1c288ab299525761b4836b0166113a4a2c6e52e7d2156960927109624b4227cc36906da10d608984ee856f199422342b182ba55a2154c5410a5228820d0c95d0342071c1548a0902ba281c1b4836b089227e4aea89e285534e8c4e5828112fd06860d08a0905524e8c4e542a983422824a748c3483432aac4a281a109f20adc4dd96ef27e226b415489cb056221543d8843490ab544c12e876c886b1acc3678a112d2e34aa154c7b903e20aa215bcaab128a13e40f38a0f2ad2281c2b7836906d60cfc0aa872910aa272c3dc98bd1a4a25fca148a1101c60bd417c82b70f5604acb5989ad0ed21fdc3fc86db0f1a1f5446a8447086a27e242ad569140e215429189e290ab1ec4ab48a070e52055419f8aab128a13e40f38a0f034215bc502946d118622c43ea94bf10aa1e143b5825d013a027c4d0948313f1283e1b4836d020e04246964a058e52055419f81e70ade0da41b6878b0f1a51b446188b1297e21543ea8105021213d4502485586d20dac04c844f13f20f7c4f144f995562514ab48a071426149427c89bb10aa2844c5e89cb065e0ac49b9485589f226ecab48a0714261494555894503ce160c4678853141e272c19782f310a9283e46188b109f226ecab48a07142614941b4836b03e254144f18a0f29aa09fc4fc89a11a5f02cc97144f9aad2281c5098525155625140f384f9139662f45088583118e20bc69592ef289134ae14582972dda26b2154c2a9285113e65098aab09f22512555c1ef01f6067a27cd569140e0ac427c80e3033e06fc13d94ef134113e6292836906da59ec5028aab0a4a59ec502836906d60db427c84611a5d13e61b4836d0a4a59ec5028ea5135a041c0f695d7118e09ec417973f31ce2682158c2ef12fd0686ab48a0725fa068c0d080e301f607c40f989451396282427c89bb0562284c2928d2b05c20bcc1728a11135a0a5c3234d2b86d20db4b3d84ef14090ac69f8873105621da43da8c35850e283a27cc1a103e62824ab48a0706ce0dac61a84f9142614948349221245a10344f144f9986a06840f98a0903e2272c3d881a301f625140ec92f32ad2281c27c8d2a9a5f647c4fc44f986d60db436782b714220bcc9b991d109f2473261ac1a103e628240f889cb0f62068c07d894503b2038c9799569140e0da41b6832f142634ac35986cf14220bcc61a96651a5b26b47528a049a571ca40aa836906d61db432689e3141e11ac51d827f13f24b8c4d045898b52180c2c44d298e4a521c3d086b711625d72693c15701ee067a692c1f1033d347e0f393952b865bb268ec2f915692f865f08bce9a374c0cab34d078502336a678c5451669338e197956c999333245e84471a02211c2663c7610eb61e7260ac28104f23052006c03d001a0182659c27b16e931d6a3e8690988319445fd4be195b621245ea4b4b852e0b7a565d261256e12f48854a31865e57da438c5fb10e12856291853d0a6a2d2a40ec53f03c251da374c7bd0e3d0846283873c841f14ec29a8be8801b003410883cd0f761a443c98717056a5afa006c00d146200f440e800d0422083c51886e9159631d401e83cd06d20924983801f142a03cc5f04a15869600f450a827301ba1e64b5f813d03ad2f860df8f0c959700f408f805c9463338c374c9410421194613f8b7e883b1884311879c80cf019cc34841d20e5172608382ed2b6508466788c41001a083c1088635007a0da402e8651180217245fd93a331c607dc5da98990a3e4c7c3d687850f6e09ccab5826f1806071c11d824717420cbcbbd951b15c51726006820f1882) (ReplayFast.packedGroup 6 0xda41b582b68037022c0a9801b062a0af428f895d002e16ac2a482b12746541c4ad896712c207ac23087a50b0a231c3fc822312a24c9c02b81bf12660c0cb4a4057823e0d9c1b4970100ae50144b289570c120f5a158c3930ae2147cc5e810703c6047c1a082bd12ba005c2d5836906d60db49d193dd28920d5c17087830f021e141118edb19ce09cc27a8099056215b43e885851186221c3ea84fd131a5c0451444fd850a25f44c08983132652b427e8de887270e4c21b894d050a24d22a4c5490f72005c2d5877506b115263dc85af06b10c5600d808b062a25741b4836d0a923a9417c8d1d1012258c4c68a19317a50a4028810914524ed43cf82f514461f44a6c4809850a4f744a845af83e215c64a8828512c515264a981f112de0a14a8289b0862b022c00d831512a624dc21bc30327b90c56045801b062a0e4e61f8932862b2334045414b85a6088a00dc08b02a6147c00d8393029654844ae836906da4e8c18a8a03138626cc513809f067e053c7528d1d08c2286c51587af27f90c564ae83151356347421b4315862a4e8c2a489af1a3a261c1428a228a930cc439381dd08c22074a7993810c6a231411d938904c202242a44315aa42269468e8971050a27020a5c3932a42077428f895d002e16ac1b5836d057a0d0408393a30ae216bc4dc89bf0ae6027c23094f311861f540a58151137a14743c0878d06b2088c18a45af820e0d040ee851f12ba053c19885af13fa1e9499a80b72b9916be198814f020e0d0415e81dd002e16ac2b9809f14ea1f540dc89210ffa20f42a48321011208ec1308635044657dc9c687a30f4a288a2b8c1dd1406270c5138573013e053c2308a75119e4eb4b5c8a2b128628b21c9c95d0726027c61f893e872725742b8952103ba147c1c98c3f129e24dc49c87270662053c9d18d1d05f20d544a5894d0f065ff49d6439392ba15c4a908393029e30fc49c457186d20db42b88573127e10d44fd439392ba0e4c4678c3f127e253c9d18aaf12950e4e1a082bd2a4207742d880170b5e16ac1b4836d107e2024082810b04460e4c61f8939128e0c8427a823b0ee71e4c1374393929e13e450d401b81161ee4abf8359037e006c99382f9281d006e0b5801b012e022c0a987b906b206ecb4995212746147c4ae836706d20dac1b6892d0ee60244836907d1c7a41bc84090890c6a1d8c3ad90930a3a1a5c2588393086f27fc142897c872702440ee809f07be10dc50f8a1d137a25243d7930b2d42053c9fe8392925b077400e801700360da41b689ef13c227a44db893d0f5e117c2b9809f275a0cfc0a793fd119e279453a8ea51351243e0dd835a919b07c454e4775837e63420d0c36706da4b3496184ab24e5054e04581a102a50d5e1ab8a250f5e28a21abc7a90f56288a158c987144a288c4a58a170bee63520d0c1a106ce0db408084d8855307c41ab41a1a8921efc9d8816b03424e8ca8382b112ba0d9c1b5836d0ef2243c3ba877305524ae4931888988164a620a9c08b0036025c0a9480d8b62250436a47d188c211dc4ff45cb8f020d620c5c7a90bee59e20a9c15312ba0d9c1b585cb0fa220349d1877303160244840948b211920361b5836d1df11f463ba87c30cce54841a585b1002e16bc2d59505156a06ec0df81c32ad24c9c39e98d68ee711b422b89fc8b97054c31a895d13c225642e589f72a424e8c4db89e90e4e0cc4230881c8b9725644bc801d002e006c1b3836d2d26501449e80511f6e6084081415392ba0d9c1b5892713c2256436b89ef08c654842e589b713ee054cab089e882a714fc0a946d78f861c822e5d57f056a1db21c3c4612701062e1b5895b12b22584aea895e82a70cc4919408b8116199c4d640a7848e0982047d4ad11122332045c95d13920dac1b689c70116274404789b5299a273c1ef80a702a602444aa81f302b6091ca2982ad0645029e4ae89c9135a022c4e8808f136a029c4e3836d06d653344e783df08ae006c1b48097298e1564c0981cd13961e2c27a89cd08fa4a520a9c36b2105029e4e3836d06d653344e783df08ae029c840801b29d2025a053c089012225540f993de811f022c4e8895d1392023c0a989da811f023c04589d112ba27244e389ad00360dac39394e912aa025c0ee80910a8e0cc427f90850ffa0f7c41b8f132ad2273a047c08b13a225744e489c7135a054c4ed808f03c6029a0a9c9c708ae275a047c51f067e25744e4809f0ae60da41b5836d0e4e023c4aa814f066213fc3fe883711621f54a6a8105139e3c4c28e878b09ea273408480a7ae4e24ea047c7270a3e1f044ae89c908ae027c4dd8559139e272c1ef94d5116e22c4441888d122a10ec3b9808f0c6a1c82045c95d1392271c22b85b106ce0da41b5836d03d6281428f808b139e53344da80a702a6276c3d287270b0a23149c488ef031610dc1c389d909fe25542a989cb0daa1adc3a7840b24ad13fe0488548870f029c4ae89c9031610dc4e38457135a005c1b483870c1227144b9806100aa40321c3c9ad014e25744e4818b086e1dec502851f138e115c0f5815313b61e942c288c511de231c454836d06d6022c4e794cd136a0e1c4d3937712890e1e37384fe8317281428f895d1392271c22b81eb02a6276c3d28585118a23bc461836d06d6022c4e794cd136a26b404f85732faa1ab436b818b13b2))) (q (ReplayFast.packedGroup 6 0xabc15c80c7019248ec91491ad019a12cc71f820110ae218441187c90fea0a4c01a80ed057a503ca1140c785720abc15a801100ae006c036840d005216c412d808b04ca1f94430966f06ee12a406387792cba06848c0897884cb006c45084e921b6040e49a940481172ad4326808b13ee0ccc19789590ada26da02bc5bf0b3200441b6825b00ae4b1c8cd9245024a47041568393020504960688063861e0a5498693be80af006c014840d00da015c03180110b620ae408184a9018e1de432686d48207006c014840d00da015c2cb808906d20dac1ba885710c2218c3f283e90efa13a465840638b72166c2cb835d06d20db444d92c3251a0ae4157911d237a12cc1c540579142005c1d780608023006c036840d00520d741b3836906da00442cb859b0b7e16f496b928f258a0ae41578483237e0e2c1d892b48023006c20683690206004494792b5076210cc59289e110ae25743e5967f2876459a008c01b081a24bc036802906ba0da41b5836d00ae4a140318eb913c221f4431991f10ae2794b37837708fe0e24008406386d2015c942861900361034450801706ce16ac1b68125075e5c741c2806313ca22fc3084125881a24bc036802906ee215c43183eb0902279427c940480af006c206805708ba2c9442d88e708c64d5202bc40d1d722784431805710ae27bc23a8b24803b0ec4219801d1649040e014836906da4a2496292ab076210cc9d5801d90ea3ae200dc36706d20dac1b6826504be096400d929f251249ac96292ab003a464a00dc2650766097c1b3836906d6006c92d928324564a9495392970b7a12c43a486970762105c9a28372803709941d9825904be0d9c1b4801b24ee4a4495b92d7233600762de8125086619fc9a9931121b9006e00b88a104ca0ecc12f836706da0f8400e801b11fe23ec42f88e7020604941b983af00c6278c07f84dc82070f8493a926107da2a5200ec01d06ce0db425484ad096250cc938921f05660664081893523c5006e1b3826504be0f8434b801b04b216ac1b498370d761bd43088779075e19d41f6812506e6215c42d886311ce4d5494792b5051e46621f6d2750e92487a1f0c5bf0b7649d200dc3b304ca097c00d836706d60db493992a325864b4c564889b25aa3984258983911d10ece132825900360dac1b682b9055e0ecc95192c32482465c88e91bd019a0c3c9df869d2c2d0ece15782b50572096412f83670b560db41f08779156a022c1f695230f6a1b4c34783b30f262264bb684f504ee0b8c4cb43ed856a0f843bc8ab50116015c157836906d60fb44ca897d0efa0cbc199897112a215b60ad832287db0ad41f08779156a022c02b82af0ada1e0c3c083250eea09dc1f64775a71a5214a0781cd05b50fb61b4836b07d915b655a808b00ae0da41b587210d1e1e34192827707db267c4d18999065e1df21d9c5b107da28444bf8721076650ec41089a087c30ae436786d10e1e203404580c712fe30d439082771341031e15a836706da226406383e1096620fc91d43e186ce24e2063c2b5107e031a132c01b2136099415a905920ce20fc82c836b21060da483f8779156a422c02b8433140109961b5908306d241fc00d909b0ada099437a83e10ef2422c02b843312f915b61b483671572422a1f0c36720e60db4121836b21060da483f86f50ef20ecc845805720b210cc4fc82b309b90ece17082f1156a022a132c36720e6427c2df836d048642542b6836b21061aecc1493c311ee23fc81f8005112a217c156848706e6419c82883e120da0a3412d904e80370d9c1b4836d0bce099400d98dd20fe42541d990590eea1c7484f86ff046a264a3bac5c70b720ae4157903f20a212cc066819d1512215c42c88230f9a3a9cc7982928adb1a5c34e909f055e41421d9c8a10b560ad41598943072650649ff8c5112fd006e132825f04b21dd400d82b505660e4ca0c897f0726506449885b906d20dac1b6822b22ae459c8aa916122d242b430c840b0cfa171c1d986971c2660a200dc5e70d1a251c4c6867d2f5e15b400d896c928f08d4c2b477584b2097c1b5940f2876098c00d89430eea15b44a39177069e45f22b6c56d2415251e2dc867d128b23f4205931718f5250e2f388a1002e0d9c1b482fb07a2018a132c5e706ba0d9c1b4836b06da494c92d926b20e6171c12f825924ea460c90f982d0cfa0994a1d8263003651cc1a7869723c60ad493b426586ce460c8a6822b04ca26349c6896c927f48a41d99240927b50644f1493bae3a0ec41de928c874b0d9c1b4836d074a0ecc96184b125a90bde1a0833d05ed24e641f921e926f048cc31925b080e41ca451c8a323c5108ec36842324b610448394935869e578c045438b81a20dd442b8863112a1f241f4838b2c0d24ce34b86bd112a218c411820101a2399414a9607090239b486e9572925b10cc93044238812108c84149218f4a5732450c8a1302e25d4140827900362672450c36706d2403a41fc34f011620763df835490130a5c16c82d70f1622823e8c5bd2d691dd68f8834f245516be1b3836b06da496c258929e8ae34f7404b456d869e490a2a4c78b0f021c6a27ec7b32ecd13d61708ab52409084e2e8821287270d9c1b68357a86649dc89084b3258d0c563c5876685631574369876c82a714fc0f087a5290e54aca36408b8036266c13c897280af) (q (ReplayFast.packedGroup 6 0xcbc9b9438d85f2243cbc482db0f020e3253ac0130102017409e9864947703fcb954a318a765272516c6c50b6528ae3da864d145326e43474a27868a1f0c3534a2584f60a045bf4a238d3216ec3a4861b0d7a23dc510d31710462d0a50fc0ad016203d2242c0cd09661212485c5bf096e10843a3934512152876372871a9437174443544ff83ba151c27f4a19932a0502022c04524a9285e30385b294271ebca464a1182ce1cecbaf4a0f8f725ef2504c1ef2816066a049c7b30125281e058801e940b223c0d24a0385f6526a500c2e72f890cae12785b284d30cac0eb826928c924f62a9815d127926ce04a874e8017577cc5386cd0e2a26cc7a340018002002c075486b90d60e42243c0cd090d27fe2ec85d70092007a4fec80d0e6605a24fdc72f0ecd10fe6748c1f18ba10fc67d46bb95d62bd4588843f1629119e2df86bb305223fc2338e2693f31e4c3c2871893ef131c9f949ef8a9616440de95848e1f17643879331318a18bc2d945db8bb6625a008c011184127a600895be8f9f00443e749e5802232d2360c0110d811626008858893c70044ab549e180225eca44ec011113906de00881b693b70044c7e448980221222399c0110e652246008889093b30044a93460b8022182a0d5c0110355275e00892d893a30044a8c49cf802262a24e6c011317d272e0088eec93930044c4949c7802253424e2c011310d270e00898e093830044c7249bf80225f824dec011306126ee00896da93730044bf149b780223daa4dac011294126ce00893d093630044af949af8022553a4d6c0112b8126ae00894de81eb004407a49a980224f5a4d3c0112b2d2696008953c93470044a2149a1802250824cfc01126d5267600893e88edf00443b7499b80224eda4ccc011274d05260088148932f00449c24115802204524cac011260d1d3e0089308803f004400f45b3802216ca132c52f0cae18e43d1872504ca247c3a74993a636205c92f8f2e931b1aac28384a6930f236499993b89307104c212914892671eec499498186be2c94014949092ff032c34c880e92fb073407d814292f31e3434840578392015a1f0c7a707c1258e0f089629243078449047fb85da1fea063c52f018d00762de801c86db1b6c1b64975845a3b524b9c72f300925c69288d1692df0a14c4a46c38aea1b0a4b6c6e1313d01360268f648adf0044a1e40338ade00ca4b3c3412d7925960f5930a92c71e94a9b49618b525e124afc7a72e45257617996ca847b07fc11e495b8682560a4acc6eb26e9255e2a1984292ab076c9ca495385da54524a8c1572f95253e3d696f4929b520c691494b829e57d24a4c7b729f9251e3e09368928705742a994a6927b07bc07e819e92731e942c349298a5a24a2047c3df011d24d628f94e8926718249d749318e5e1da22e5c3230376172c192492f895251ac44c490f8f161e0c4878326925b0044c084385870a221c452843d0ef65ac246fc7ab2d4d22863389292913700ac2df9612911f0044366878b31523cca43ec19910d121d62ce8e36907f353c59385331a8520ae37185e4901b004439a873931c11de6832923302f643823bac1e10a7a11b4048930a85130a24c4c465f97c62b745d6884917d117be46d88de8b6317bc1408cc88b5f32dc63b45ab8b7e0de22cbd4c7038e24aa054c65f015115b63dd963287131b7c1c444fb8f1a1da227cc7a528d913d623e84e3035a51ea240c731282911fe36d82e70e0d0fb697d905a87c328c4a3a943683db1c9c0f68ce28767041c17695552a290e963d682f32da10e4e04b8260871311f4b824373a22612c4877436d8bf60bacb54436b83ce5aca1b4d4610b050d9e0f3977e86bb197ca67428f85e22122132c88f10e611541ef98752951090e198942a83435f9446241258d3a0492091c1ef0336040e0e28142818f0f7c9cf40938dce1c6a045c6e72bb9015e0e5879c8037090c83940178b7e1a64149882b1202382a008c3670022228400b82b523c6040c90f401786da0d9c008926b06d6496c45092770d2e487c00b825b230604948d882a70206478a00bc01106ce0dac92d836924a6006c93a83e107da24b474b401186d6004491580111142005c1b58057254e0ad48f8893500b9015e1b58011003600a404485af0b7e015c091837a80af16fc00885af06da0dac94f869700360224430885d0fea23647879101056647c470398370d764a8c3a486f5254a1de4156812304b6022a008c01b081a031c00882b306e500460d080110126096c06380570036103401485ab04ca59bc1bb8393075e0ab4045860e84cb0a3c0d0c01104b6031c02b801b06ba0da41b69245247648a48be8697096207fc30f966f10ae4c5c40888fd0ba2098ca1d91448127031c02b801b081a0db4132885d11b2024c0d0837301c64904064923b23a61a5c2588e0686e70e4c49e41a18126006c02b88a1056650140d082fb281d024e00d840d00da00a402b80c704ca21843f2809303ba217446c885706d20db427484fb051e0acc15383932242445487d893321a10a3e00d802910c21f9427d806d081a13a404981dd10ba236442b80c700ae22841b4836d0206480c8f6920d096224cc9ac4265881a00a4b3783a506ed0686036802906ba0da41b6923b2452438c8a28e3f019a07f4a4940c78d66015c00d806d005202241ae836906da) (ReplayFast.packedGroup 6 0x1e843a083e30c32185c30d845f081a3d1410993630686042c36d88d7115a138a22fc7990f0e1a3ca0e440d9d26595474643e390b6239c42b8f67029a0d7c2ba857b0c7e20444bd845f13090e7e1ad88590f9a0d9479f814d0b7e3d9c4328f8286cb05342df8f67005e59dc01e8cb50b821f6c7c1435b829a3d9c01785790af60ebc1d894ab1e7d06760a684b10b720674430885d0fea236417bc14d097a00ac071836f08063dec2ba857708f64ce4c1b84dd2d0d0b1601d94b4829b05347b34177ab3a35742308d80829b05dc12f8f27005e05dcb398f3f0af615dcaa18f51086639140a68f270aea15ec6ac802f2c061e643c384770d22356a0bbcf27005e580c7c18e910f321e1c344967302ee100c2bb857b1dca3e3c79f8f711f123d9c1b086970cf63bc47a896552d020fdc7588e450c2a36fc4728ee0857f16a430742318ba220420bbcce71e4d05362bb857b083e101c7c495431ea104a672285770af6100475440eba7ce0f4a050c5790aee37c202ccf032c8a3afa017c39f00b20284017839f0f0e1e5438d812901d62aba094c39f1c4a02843c381c306b608cc6588a4681d707443c381c30f2a0ab472340a1873e07440e1814680b307540e881c303960612017c39f03aa07440e181cb030a00bc2018f7b1bd60e7c0e881c30f2a0ae4157813f05b63b4c7128e7b1ee22abc0118059075e03ac79384b301420afc53140eb805e51aa02cc39f00b23e0c55784031ef637ac7b88e7b0386074409f802f02520df463d8f2709662a42017ce25073e07540e881c3039606142018f7b1bd63dc402c8f8308063dec2678d2309a632dc1cf84a901d600bc1168e7b155e0334b1f40eb873e100c7bd84d3099e32dc02c8f831a4633ec25480a186ca15dc2bd8e7b155e370c0668a89006203ac2cd85990b2a16f43f58f890f9622543e495430722121c1f18f5080b30e7c2f38de7081a33ec1cf85e71bce10342018f7b00b2588c76f4059838607441cf85e7188604fc6f3840d029a1f942018f7b1bd60164a358f2080b305dc11885e71bce049c40a802300b21f6499984031ef615d42bb80cd01ce02840b585b50ac61d8c7c4414d875e0df479340a1819a0d9409381770462205401181fd1d22100c3c38575038601643eb87d90fba204c3e49333106a238c76094710142039c17b8601058a0b9c0a68701266a0d6c54247e5873e179c6f3840d080633a47bd440d82ee100c7bd8deb1c4a07540e881c3039606147b889752f190e7e1cf8f2719c63e0c2dc8d2504be0acc1cf8e450af615dcaa18cb71bce3c247128f5107821034036837710c21f942744d25856a34b40e182b30396066c6924d2d856a1e3c3c3876708063dec2ba85770abe15941cf82b30af215dc69695e9055e1372696c16b095215dc2bd9391073e338c6f38f831da638947938f891ea2032c1e0840b18410e7e0e881c30566050467184031ef61e643c787870aea072c3ca8577056a0a9c38b8d2d0ece34d412c946b2d0218cc261837f0aca1ac407094170b66007c1cf83d89a6b070c2018f7b0aea072c2bb8aa09a5b0a9c15a82b308063dec3c781d503a21e1c2ba81c303961e542bb857b2a86097ca35825b06b2066c26180870616159435880e105be267410d801e99c70acc2018f7b0f1e07540e885750386072c3ca85770af60ad41538ce31a5a050469a954304be51ac12d819b0986021c2b286b101c227fc4ce4d358f3207443c381c30f2a0d64347830b283a0b7a698ce691ce2102c7444d2d83860acc67182a70f0e0d640e8857903861e542bd814106160b7ca1f8d2b87a65092671c1cb056a0acc0e1830519c6066c69584031ef61e643c781d50aea15dc12d8271051250542b24d2b856a0c141598ce308063dec2bb81c30396066c2ba87870f1e37b2671c79903aa0964138825f0f0e338a692c4031ef61e3c3c385750aee37b2691c3af025231ee63d8f3e9a2f591474f4cfb88063dec2678f2699d3588c70d4ce78806588c7bd4ce38d1e0a2265bccb7005600947044cb79cd2008c70d4cb58af215ec2eb83ac99630d3c7844aaf83aa07440e181cb155d31ee71283b51e4d31deaf48f3898bb17643074c5184b209c261ac5a7296d04a62bc857b025130860159682966704ec0324b278af215dc76495e91e952c962bc85771dae57a47ba4b118bea17e45724a3394662caa57fd33d00563ad2557c1851c4a049c73d45039d923b2c2198ec68807100c28f81c30396140cb1b8aae8a071e3c3c397bc8807140c201851f0386072c57f819e961b0404692452597aa14945e64ac980260182201c4030aea15dc5648d771b0614ac6b24aff8a3e1e3c3c385770af604043b595fb2a8651ac7938f711c563d42564cac90a6e14846be4ac99ad614946b14ab982120daa557c4030aea15dc4ab8d831aee14cc59a495790fe2cec2928b3290ff149c29f8d7c8a07100c2bb85030d3b1a7429c98248d3b2ccc2908b2e88071a742018f508d3b56d434e4815805e00c46e1440388063d9a34ec5770af64e447c484271c89140e2ba85770a062d3459a852916bd140e2ba85772d12255c6b2442b82a20f7c215887f110e22c421d87770a05139636f94dd152a139434e88151e892a76516871a94672bfc586491fa7a628cc1978a34923726a44f144f5923e21cc48d88a909e92a5636f9704921f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc4b67460183ee17f608981428bb7010c01f80588b43071c9c792f90cd211322cdc4c531211656a0f88f5094515ee2df945c8af312f445c88cb0b5515de0c680588aeb15d42bb9119096e43c22bbc4ab095a43e22bad117224915ae36589e48a0702cc9ea44e38f565b8499585c884d3020402c4001800209a2269c001144d01160008044890f0004a9c448580021c3a233c0010bb5117e0008a7480170004005441d800233e2206c0010839100e0008cc687d300043e743e380022ac20d9c00103650e7e00098cc86cb00044e44075800201d21adc0010d4d0d0e00098c485ef0004a4442c7800261e2155c00131d108be000933e84270004b36420980021aa206dc00101b5081e00089a483af0004a8441d580024fe20e8c00127f5072e000876e8387000438a419d800226620b9c00126610536000933a825300049b640d38002034a050c0010f39016600081d68067053c39382aa805f077c1968bd9285900764e6871a80132d8c4ab4001800202fc7b3400180123914254800108063dec2ba85771c6239ea004ce450002053400485bd0b7e007412f8e88803b097c79b4009801200046f34009801200bc162879903aa3142004c57b005e5a940008033003a002473540338002394c004c2b90011007600085d104be096400e803300123a2c7448e591cc6288c05040338002100c7bd8deb057239d200ec2592d02000400e82af057239747388e59024a398a00ec25904be5a04000814d06de0d7c0048d311d12396474593ed1cc500262018f7b03321e3c3c385750aee097c6f64001829a0074259835b000207440668c212d023c240bc8e44800300247c7814d1ece000420b841908023d7412f8e3a80033d440a6801d096600ac1ad837510ae208c3e580010af600bcb528f671e7e59c474d947f057a0a4c75e401d839600267b3814d003a002420b840103a200cc593401d829a16fc1ad802b097a0de442e88d910c21fd435982f6801300240a685bf06b600ac25e837910ae218c3e586b30af600bc00096a501c63d9c2bb801d00662c947639543164e05ccb38819d1d1e189c2ec85b30d2a60a437a8342806705342df835b005612f41bc885d11b221843fa8857104600042f381c3005e012c2ba85790aee1a645a280cb11363a7445c829530521af41a08e6d03b61e84019932f12c6372a00ec8630f9615ec01780012d4a0d6c7b385790aee0a2caf48b251e72550c59381732ce2067474a862728fe176414d85b2801305342df835b005612f41bc885710c615ec01780012d4a15e42bb801d025200240ff861b00b205ccb408e2c82e73d9c2bc8577164e4374281843318ed01660a685bf06b600ac25e837910ba236442b88230002179c0e1835f0d322d140658e9d30521af440887a104124b72004c01d029a16fc1ad802b097a0de442e88d910c21fd442b88230806002434c8b45019622e414a86bd03b6562a004c129029a16fc1ad802b097a0de442e88d910ae218c3e5857b005e0004b528f67033a5954593861900b21af42cf8f3f08660fa4004839080b30164094c14d0b7e0d6c01584bd06f2217446c88610fea215c44a80010bce070c017804b019a1a5c99c9837307a261c242982903b61d0c997401d8252007410382130e8605cc02c4213829a16fc1ad802b097a0de442e88d90d7a16849a740598e920162103c1fd029a16fc1ad802b097a0de442e88d910c21fd442b882303863d9c2b58699168a032c74e88b9058e0a5435e81db0682081c0b6832113023b7441e4173829a16fc1ad802b097a0de443087f510ae225442e80010bce070c017804b019a1a5c99c983d090a60a44c38173265d0076094814d0b7e0d6c01584bd06f2217446c88610fea215c41186b30af600bc00096a51ece0bdc79f801d081a51fc15e9699164e59540cecd171d5504a60a685bf06b600ac25e837910b6239c0e1828526a500060e1814d00563e0c2dc81291e86218442e885b0fea2364473800107ba5954ada819d045e0d9435984bd05ee084a1b2c14d0b723d9c1cf83651d663e721cfcebb056a3a8a0cec0012b6a0f747b3814d00563e0c0948f4310b6239c2dc9881033a3e7475d83658cf64d4a0cecf831ca262046e180012b6a59540a6802b02523d0c42d88e70b72070c0ce8213842617dc7c493531d61084e00095b51ece05340158f8302523d0c42c87cd0b723a441ad85fd08ce19ec34c8b2480033d447b3814d00563e0c0948f4310c21fd442b87cb1d22070c1ad802f0456370c74d8e5108660e44000811f281107460a68f670832105cada96811c99070e0e1835b029a00ac0948375267a12cc0e5c4031ef63e3c6f58f708387070c094c14d1ece106409441c381c607540e887870386072c3ca821306ca1bd47c782b5055e050c723818486cb21643e6835b029a0d947c18e9127b50d965e9835b177618242bd8f670aea114a109c35b1ece15d42bd839f1776084c1b2860908a50d9635980e30f3207543c381c31f12096c13883590686181414443438f1e1834a0a84031ef615d40e181cb0aee097c5504213873e05342df885b11ce0d6c109859d0b82167c31f98290cea1bd43064213829a16fc42d88e71ece084c2d0867f0c7d084e31a814d0b7e1acc43087f510ba23641ad839f05ee21643e683651e7e12f442b88130f9615acc1486bd0dea) (ReplayFast.packedGroup 6 0xe7ca8b4af1af86323a13bc27715e137b689a822b23ad0e7e3cb839e993332646f64dd997322e1c1738ba298c7318c5454d2585de376453b4c119a4a295a13bc27706660cb46084af184ee2ba41978af099333264199832d174937b6573984b15ad37162a185471b8930b614e832295030a7c19249279502249c6168cda9b1b0cbc3d38d8c9bd748ac921840b243d379e3d3964b1221019e03390992562106493849fb8eda27ec2b04a81979e2ffc5708a81176530b613b8c2c95030ccc5404de5801a0eda6f0c5690845377e39986b08a1b14342b24d959b2a5942651c32d1945363e4d08d8e98ab620c6cb4205974e304c1028c5482c3147c00481611bad37760408256991f323c587833119c133e69648cf924da15d26ebc57d2b46375a6edc6cb138126364c684de9baf375c1f84dd9865a28fa6ebc5370a722cea0d0c7a5034216126eac51f2e8600222e4d0a12aea17226e9c28b2bb5028639989a101412ade55b80a08b131eec2c449638662258a6e8c9cd314d1dae3da876a9b9f1a8c0704dcd939a1c5c3ab80a0870b05741c24dcb86665aba6e1c609168e62b239ec0f7003d0e160e4805702b61cf2096c109025a0e143fb4dbf897a12d490e4dbd81e6007a6ddc6a513412a5e2de98710c7d074601681d08c3f187c53c82f1152d021e0e28087022935de291853d15bd123e29d848e9a0327646994cef80323b9a631cbb905d2318a054ccd119de318c68080a918492e465288bb305ca2e4250ac2972e751a7634e8d771aca14b459a469d942a1a72671cce315b614d456e4ce38a725e3a66acbf30a622b8249dc3430da9123e2a38ae0876f5c7449d9253076e49ca1cfc39f31b616ca08bc117091d1bb63768ce297c304244ae465f97c22ea2147cd6b0cbe33545978d69051e35926dccbd314962e34ad08bce9b6f1adc5d64db395ca2b4c1738ad69b63617416e4daf822a26541854dad949a2f7c1798baa9b5316a436a461f85ea0bbc667408d8c3e01c4219808d2ce1369e4ca801f01a6050a5a2d0c522e2461c5a2919e9b4b0fec8364209869216cc61082092ed92b365668a849b472e345e78a4b09c62f4a6d0cda120c523b6368837c823b1bc408e88ed05b9367e6cf924e9b43104c97a4d9fa446439c5a291ae9b3b1374282939c9b3703fc1be4d99972e2ee41738c04969704743788b4a931b263426e4a3f923e28fa6cbc7b50ecd365655694109b2757ac992483f801220fa6c8c209138531ce61082da98db3084a6448e1839a2382634c0531785313eabe932695ef308416f438798da31a46398c4f070e2bda57fc4bd15fd363e31985b2891f123c2774d8bb01615926bec7390e6a285a6bad4252bb135c65cf872717fd35be0e980a0878b13741ab83c4992f054464b4d6d86860d6c26e4d5d8dca13f26aac7930f0a1c6a674c5d731b504a61a380a1025233a26a9c0f9003d35363c58d4c8e2f273438b4d4f8a7e5fa26a6c63318411cf6206873c9a9327342b64d4183a635020dbc661036e5dca623c35b27d525e63c0897895db00245768c2d0a8e311a6a3c233044e3f1a6a2c5db0439350e36d8d9e9a8330840504d3d852e000268bc34b04de09c401f8d169a7700fc11149858026261269bc0f5028134d65d396af177d34c6333834b0f7627340504d2d95b64e045ce4d2585ca2e5a691c00d07a1345e0e8822299f712e42ba4cf98aea12f4964442b8a6210aa674c7350b652ade55b86ed0b6506be0d7877499cf12f484f4ce387361792663c46d196f11846694cb5896612f484b4cb181b64faa63dd037208612c481e4c77af6e441a628d0372082102c81c4c43897a12ec9384c218dde1bac2d94c1b8e66276428d462d8c5a028212ac2550b652f6e31385b2921b127400f43b981c215ba1d8c90d07723fac1d88fe887730ee41df921697b308dc2dc4b7d837e07343b7813e96d7265c4cc43e387c60aea5b1cfe323920ed48e54b2783de066a592d44501d92ac60e98058955f273438c4aa1a1365e0c8394a9186a60d540df950294eb60648e94921829e2482531d31b20d9289e4cc878b16d527163da89c50ecd27f60e381bf1396066a0a5c5e1029526f63da89bd0d15272678a946a934f474c7f8812721c526961a78a4693331b3c4c3c7b30ecd261600a89d69303071c4bdc1bf033d25d60cb819100b1255e1ed83a8921b489c7f683b52435238e4e6819c8b7316e47cb48d7827a04d403a48af827a04d402c489b934e0ca2445c9cd264921c614e801e90cb274402c483581ae007a419c03712191fc64ca87f0902b276428c48138e661452407c7830f261a3a3f2c1b700391f76041807f045d1f6e15397988fb3184c18482888faf09ec5be47cfa9760c042ea86108f3b0054009860313f91e6618086110baa11123a6c61b0e991c2695591b5231a48c409292968e031ccc28d465b84f20a0460d4659868e2034050416382c617c60af801e862311742398bda859704c409b80750e02025c0c681d4819f1b643d6888b0d4e532c173810b0cb6196445788a51066214c48282cb2f8a56c43848699019e0c442f8880e8f2b0d2408880588f1f5144bee47878f5607ac02a88708edf03cc2b74715912256f2387c3ef0e6e6444227438d852e0e32129c25302c653b2380c0751356025a354c7b729ad1a9e2b98341021659f4a654695ad9a)) (q (ReplayFast.packedGroup 6 0x30aa147cab504ae370c5a389c7122619241fd91fb20b2101c8f84209956a01946e180810c924f1412d940900ba517ca97803d07f60f4414786870d0a18141048912851f246412bcc151a0508169a182172e79061644b9275213a106495a40819456020206ec0dd082e320a06ed1f508024802040c68d040a1814407988301ba0ab40c2805b026e04c4079973b003e634c7408d6104c201f4040879b199608ba0c2c68d040a03741598ab5055a1824407805d002600e401b96bb1226095c1479403031a064c0c2428f8202025a12bc68d040a182406e82b3156a0ab4407805d2d76244c0ffce1b23f5037634682050c0a620c12b972700b607fc06e8259051e0a9c09e8135093a358400f8d271ac2025a24ec569012a274400f855f01c2141424e8d8e851f03740ff880f0d1a1b5c1628257088a081461f83cd2a2e016cb9383cf0c0a1824c4184650ad2387404b89db1d02306c250828f062224bc241979b082e31c206ec26103fe203c34686d7058a095c2228205187e0f34a8b805b2e4e0f3c30298830b3204f415a860b0ad20c441ab866118361284630801901ba16b43ed46618c6234044f44599ae4e1a34302860911c24f542328569263641b460d8c710d3a481a232c1ef07f3505c3f841ff901e1a3436b82c504ae111410283cd2a2e016cb9383cf0c0a0ebcc41866104b207fc15a86cb1b1e01ec642437580563ad41ba428fa43e32648f18227229907fe12c828f054e13749ce81ff1b1e12546c5828d812a007a0ffc4dd273a12a408f867513b601ec6ce962916b603141fc861502d610c401ac28d006a16f454481ff082e2a5a0ffd0cd21c242ec5119112806b0d7c6cf8b4503fe119485890d5225643f434c85bf006a286a232ca8901d216642df87eb1442471a146c28d08ca1fbc07490c721f2288c85b47ef8fd61fbc3e588e731de454cb3f925688cb45ec8a090df242e469c91281ff01d20d842e886990b765202146d22321ee4a048c391b30d320a3423246618952203c34686d7058a095c2228205187e016cb9383cf0c0a18241d798830cea198415a86cb04c216cca08861504a241b400f87f118e22d544938161241e2a5c8f24661901e1a3436b82c504ae1114102805b2e4e0f3c302939d09ba09846b1813d0c162d5c00f82511b1616ca12bc68d0dae0814304880f310601740098257054e5aec18587c3289223cca8286610376025cbcc4821a4e249dc25d90f284af1a34102880f079a017400995bd2a5e00e436b82c5079e1814304804b05ba095c12c8ab5122620844b086d50d46226418849618576128c70b48218d1a179cc41828f0d9626846c7868f0f82244c04b93910aa610546d1882116b9105620a8df6851f137415d961f28a257a212bc68d0dae0b1402e8039101e0b7410280132a5e0f3c302988304ae1f04a588f410b261a3c0dd866113420a3c2b383fb30023862147c6cb12c20aea12bc68d0dae0b1402e8039101e0b741028013079e18143048e071c321b543518261156a16b448982572e8a2264b51828e9c3338641304e1b817e416270ccd63156a385e1ab83109c0f1a3436b82c500ba00e440782dd040a0f3c30286090cea12a470386cb04c22ad4a08891321b6478c9058e1723e1381e26e82611ac70aecb0f824f2e791b5e3468205079e0f343028609101e620c3618667130a1b5c28189af00ba006408695171ac651fc44e938d264e16cc11d8259048e02640e381bf11c20a84ad780e105c20ad424a849d07fe41b41c38e071125358e17d89ac9ac35e4c03a8ccb8f121a3a642c7f1012d2cbe3e193e288bf01f422f4893868235946b08b2f1ac6224c6b44beb8ede2382188cbeb062122ae26e84df0aa6129a188c3111759081634680651156081221fd239243612f4870431184f62dea102c0650d1a38341628799187e384cb529603023e203c55e89a10d1e1f04a8b843f190a0814153813b056a32cc1888e1899672dd413d8ba6840b47ec89d831119660812642c065058a1e64b018065187e10fc08f8c85054e04ec15a8ccb1c334ad49309231236a442c93492b715961a64065802b0e9258e2642cccb23f510fe6338c8522b248c4113834f087d32166338c850621332e14082792e4932166428473199522ae3dd830715e110fe18888ab087d304e13c8281182522ae5c48baf11562eaa642cc8505e2563a709c665311938363338e0b930a0182551caa3179d38261408cc09b9f1a946e7464785fa191a700ce651e560a4a687cd0f0f4a3452566c11505b514765668e008a37147428d84c30ad135d66ba86109c0f2aa4a9d4dff9c5218f267dd4250f3112be2578cfb24dd10566ff8415083647a2702cc2105b9293e5f38bad05e6293a6c8c7bb0d0a3642701c217264d343611a923495670bc41778ab2959b2b3417782f51a1938065d98bfd05e629426ffd20123be10848fe4dfd86b613c26fdc40b23e537e689d82291fcd37de90791e5082e47f2692c2ef123e3492578c68f0cc23252554caf116092a8e6968bd494e72a8c5398aa9270228e26fac9a10d1d2a763018a9c992b180c3dd8c94953b1eec407868f0cc22a726f9c7bb0e3537c65e796af175132564e68a9c9923002466a4c8f8f761c62606c64911151aee58e82eb15e90d768eb82371fc502a664880a90d760cc43d281e1181a0d7464a439f8226) (q (ReplayFast.packedGroup 6 0x3232628cc5118ee104c21290ec8a2f137426f85170a0a5962681c5651d6d143e284850e99cb18b41fe4c838a2e13742d683ef094d2d4e9e28b5307f51c663d9871899033554bac4c5999ca294a5accb5909bd2d4e0069593051118b6314862c8a1f143c26c42df96a6320a151c2a305bd2d4e23b84611ab525b64b689a916a5305606b98148b33362c26e44018ff64c8201ec59900ba00ec9e2840132123054130803d1a060a9c665403d880220b401e489985f2226260ac05d00764f14200803d00220a24640882c9233422c94b8411256110062cc837f3212580c6bd801100964f1402e9409123200dc62c8d291e2a305413393b511321002694c0110b3264241bf96031af64f1402e803718b22464a04804b182a0c1417c93a31a4f10041334c598892349c22644018ca2100462c92b29a4f5874bdf89e68b3316640324d1ba5f6414a66dcb9904fa2dc2493c5fb124e3442646c9271769306e44b8cdb0c9d1da63d987688b3300342cc8c8d183600f48368d0386aa0d4c1308785037e113498d459998363234008957f103a227c2cc4d01a46642340bc910c94db0bbc1718a6c99b71b3c3d9801c991b3234153803d278a5024130906d199732044f54c8d98360c1401e801100ba00dc9e2800d068a332a328c4530ca23232665c3d12eb2183444f844d0baa3b9c20184229837306c008803d001a41b414495932636098265bcd1b2b25318684c817922352e3e18582a700222e3a608d3eb06ad25862aa81a29133271c3c183549067304463147fb849622620ffc6e7135900f6419803d103a1fec4199603007a5afc65b403d8ff66424b018833007a00440ff96c1276a012c02e8039007600dc540835518021e0c3c282dd089a114c64641ff8ff6580c419803d00225b040ff887790ee294c4b08bb490ef21e443b48978b4e183a3fdc8330ff61e141aa8011007a20cc3fd8c610ba6225a630c00d00220f446304897aeb23554c278a2c8ff7004441988970b3200349da804b278a5004a04805d13ae20743068039006e175416e87fa98c30edc63049ed855a27b41304cc1ad5632de0088c2e990b49cc88e84bd25a920ce4198011060a16c2641cd5908c635fa510d47f26060f42419c83300c927b6641965093d73b8c51e96509067321415382b5112e0be401e826100220174a0493a32c060034025946b13d6288441989ec93d700dc9d18985048e2a5c3c987850f1a5f44358849128920d640ec96c113d53246885908b02f248c2646cb9317f656845294b8f971e0a22642c2a70566225c17c82b5274600f4130800d075e0044025940900ba32144f689852eb20f424f6ca1b1b4527ae4f689eb1b0e2cdc6bf8ca5279a197427c4c85801a012c4198db90456450c8af914b2262411c64290aa93a31b6c08396d6906700dc4e895931066113477196512a6226da642c1790af1320e51e83fe971f50049e2805d13ae1e4cb5d4a4d8b521832255c4ab258d02a613b80a885cb29345c782e5175531ae1978b9e98c32eec66082831a41312eb35860e98570ccc646403d807a0044615881d0b61246612d891898930a244d48c2fa78a50044eb8288985700f41828c1b8022305612d8b6992320a225a9c7b31b992c4e06f961f049a007a581cb0316a60cbc5894b458382066a588cb1116d217ec5714a81b0d6616201ec897007a0d4c0df83550f0a1e0c9da9401278a0044a0489e3138e003402587fb889a2a02133cb4504cd194667286510ff62d7613f8b6e969b0a145a64b5bacf236d25a6c27918952d1614282791891099e1338c0095db26dc2264a97935209ca01ec25b007927a65e88477179d00f644b82f9278a0044025940900ba0ad415393a328be00dc01e8a81089a20cc3c2878d13d25faa540ca2114365a3a510cdb9143709e41428c2e93d326dcbba89e70a0a1da24e8d58d2d1e17dc6ad84611afd25861798c008c3f187cc244945ab0e26ba493c5f90bea2eda48cd40928bd226610b85b2822b045416b4897802216c23e9c8fd0fa6589a43fc1bd033519663dd865889eb14ac27a469d8f421a721b2c1ef06c906de33181b68f0f11cc3c34579805615e23f7c53d10fd11fe3d6847e880f151c20347db897a626a39ac73515011c3e0f093988cd319a438742538156094a3cdc3cb31151b5e231949883a3080c0e8469d85da5dda330c7a92b8d18862de894489a714b4694449d866255ca203c3312aad0b1e31082c6841332dc66d4081832e0822008c08104be0042104c191090d02364e089a10bc90046040864900ca02343048011139a1b142b6408d84120204324864d00ca0ebc9e2825b2812017415382b3056a517ca97803d07f6101c3e1950727460be4a8281bb0cc2134c5a3897903560f446bd86b10a363b0c0468dd5093a2f3a046d1952516458c958808d2541134e3e183450096179c3428605079e27046b684d306ae0f146b28d6909c631aa330c0810c920824203950503764e8ca8387c3068a4f14032805d2a5e0fec12d940928be0ad415982a70c9a19845a3897903561664358851b1d861a746489099017e4ac234ec49d22c608ac96646618c9a1a1430283cf138235b46f044078616308420345999a46019224ec27915d9101e18593c5281236bc6d8428f9bae37145a64209810201949e282092c06017401b952f00764c9c147440184f2) (ReplayFast.packedGroup 6 0xa3c1f8442f910210ba233c6c70eae119c4ce4d29860e00f2163c2c70c9d349e3c587930f2e2ada312c6251a6533b617d803c895b12b4935478f8f1e587a4f3c4670b6515864f3856108452ace14b8a150f160c92527c9ab27ed0b665598ced05ea0b6220ec1970322107231fca4f0c7d346e1b88256996b09ec5684b9b977e2e6c5e2938115b132ce65982ba98f731ec65a907120f50b8e1718db295f73d54c7a46bb81222b5a171c6bb05e20b8c57d4cf199e2360a67ac9970ecd28a63da8a2899d33084a5d49ff9cfa0c8c0e389fe84d326549fb407d80fa09a264ec1d71939339e1748af499971e84b814cb389462a0a626c6d326c12f661e08bd894df484490a874b241d297e52f82ef05d2313252fca6f05c6297a050c0a11827097c7fd4af199ce40fa53ec0851995293e9a6837692c72f3c5ea8adb12c62e72043c1cd010d269657282ed15a5241697890612446109c910487590ea26942108dfa90eb47a4907840923e916e61bb88750b711c0e48287028dfb1bf4b4748719d0221c419242e784f60b9c5b740a181421a324d2d1e5081e477203ac075012d23064cb94148b17304c65940a18142162c3e08af08b1702843e093b50b265c9c2c581bd0d1e244cb9c89a08b17230405087c126521a3c390858b28d64ed42a5925f04ae436490547d78fae2eba460c0a10f821c8463180a1276a164cb9381bd101e244c16e93211a5518ce67485b3112237f22c4ca4f26fe29fc17a8cf485b32acc53e40a1814218cc16c814501fe51ac2c4489b8cce25122c4c0a1284a0b640a282ad0b12203ca644589ad6e028644d860906fe226c2c482d90142051467b9327165e4eec0798c9501fe03ec2d693eb153a0ae415688c116d632641889245243e12c491d489b85b2051407f946b1136318c16c8b2f101e52ec633947d201d226e6318a9d134a0b640a280fb01c64eec30289c5165e203ca5d8db32c8e36640ee853f0e1e23149c482431bb22ab4195889a953b351c6fc49a5b0b60b6238dc747248518ce2c487bb1dd2203c34793e52eda36ec38d42d9953a18ccc6c8ab518c6187c28e8913284a30846a382d9055a11cc4d24d15948e09ec5204c9381ee072a3dfcbb704f62e0a319cab518c61efc489851d03a6181440798831ff62b1cbb6829b053226842d98aa70c66271c04b81cb08da269691897a9134918ce03d82510c651efe6318d47156a244c302880f158e0884a9782331fe2405c1a782098f7e0822631cfe7161303048fd4ac78cce561c5634af9808e271a563c9ad003226ba53bc66713c529b6365848d09b91f3ea1287ce92b702744ad4a3f83d61a6a37ed7070df9037606e91e930de477a48fc91f147e2a2c1968a76878b2c241e24833802a324a351cc6314da20ca266c173145902863dd814502264e1c3728ac7143a070435180a1099927a657c89e899ef06fca3c4ce1846a409a669c65d0e1d333e7d08fe49987084c2d94cc1aafe21da116cff1045a451213ac67104e932c62368bbe87875eac1e19027077a400a1e1c3c3077e49ca657ccaf149109d60598274995f2e2c1768bc2993b53fc2d9480b8bb2202a649c01302d2176a317cc2105b118ae34b902286eb032c1ba41738c5618bc0b944efaade13ba624c9990f1613f2617c1c704e913be98186453139087e99b930309da13bc2f0864482371c4410e9321043e046cc6d4b69936e111a5adc47717f92d4e6be8324878b0f1464e83311a292d26be385f106450636661818c9607333c2fb8ccc94d732a4670832d167521fe43f8b0319ee0cc46494907865e2e6a0c6c9a90daa192c0c6465194d6241c3284a658d6e379a44cc46f2fdd21fe5818333065a32ba3dfc46d169119465329279083e41d2231c46319a515d625184ae89434ab48c79299024a46da1acc35920ea05f481b43c596122c721acc17f02f243d20c6c75d0eae3502069c7c7081902060e2887e807b0194008c1d30102004401e89410d8a312201ec03d0f7e4f140088a4d18920ad42b84081807a020402e83c5007a020402e94010f7e0f3406981bd313a00441e78cc106b20d5c9f584a10d5616b4b1581f1032e2d4ca574081807a01742ba87bf079a034c01e805d00726274243940100220f3c040962b02ba12841ab98bd0bdd034e01e80d300ba06341e2c1932c55063601e80d300ba50043df8011149a0f3c0c683c527d60d5c1acc3590bdd0f1601e805d0f7e00449e283cd2b7a1e4c617835983e258aa069c03d278a2da41ac80d30aea007a1acc01106b24e8c98f8785185d0d660c68b690f7e004452687c5278a0f341e785e70096500402e803b2eb2113461789d706b21c5444c82670f3e32c43288357078a0a145ad418d807a063402e8575007a01743df83cf1983137c0cb962a831b00f402e848701020634b154081807a1efc1e7805d09be0204b154b69838e121a4c2c1d301a51efe01e805d16d226143df94492c552da601e89851982097c12c8d9316d133064c282b5198133e636884de930b00f49e28cf90ae2348c67c803d00ba6424b15805d006e00ec00893a3009651243c28985089a0be46934cf9807a017401b803b00220a2412c826c991b1e4c6a64c778056516a328c65104cd1bb637689968aeb58ac0c68193090d12be67c8575097612ba547c7bd151d0fb697d83ed1a36102482a4927924e)))) (q (q (ReplayFast.packedGroup 6 0x28240ac8b168ca7194c32a881092632fdc2938bfc91bb2da422482a1140d0e661cc8dcc8ef30d5464483528d5f5484133466d934a28ba06fc0df0d5e2cb2092d17523de473c8fc8125234518963bc8d00894f067c0ab815d094d0f5606080bf1f5d09d68e7905723de47f46fd91f8840b237413a40878f6e1534498401184be021c00880d303e20acc6fb89510336068c0ae862504b60a9c76193a32762599c167866c8023021c00881ef2ed203ec02d825f0c1500460438205020251ac12d82ad00220f544f2808705520a225a4c5a90dd65db25a0c289165b15bc591c9a904e1279604393dd2cce59ac102808701ee0a242b789e492db561c10a8793138d081604382bb04be4f741028cd512c251acbee82890bde25b44898a82840b021c9ee8204963f016c30541cb840600b40e54b1780b6007a043c25f010e30fc0088ffa937700441ed49a390aa0a3a4b6c299053608ba043c08701a6096c144948305be19cc3c7d7ed0bfd19cea0e8a4d133d163e5208b8305e62dca1eac0d7283a2c8c1ea44ed8d6e17fa117c9a91289063e29e852316c1021e9d1818f010e034c102c2bb2fd60b4c14c89450511021e117818f01a60b4c12f825b055a5facb0e808705b61e0c2c881bf04090b4e1698288845f08bc008946f031e227c1eb80d304b60ab43278b23113a0a22117d3a301a6063c117825f04b658744dd422f831e227c06994950f1213b402d81f701fe03cc2c789d9045e15bc144458f8ace1632276c3db2e8251aa0c7c7b7257e1edca4a818e8937035c144418f831e163cbf881bf0737096c102c2710511063e4d1864b01a61edc12d946b031e5f04c5d85ee831f0aec4b68d27040a1e3c1cd821f09da16cc306818f072a126c33942058e22047410293369347034c619864b122630844d182ad2f022b324d1d46b0b12244c4d183570e22081408e49bb9376504a4d1c2bb04be51ac251801118f616224b6ccb30bdd207e01e8ffa8e135e5c6c1439b873613b2336c2df0e11118e2318cdc8bbb336458745339abe2cb42998d56872f342458b8b1e839f0e5c3368446831f1bb40e79621031d174eb0a82711302025a261cae3095b0a1c56b40d381a60bf414482d30c96273426184fb095a207a261cdf701a60bf414482d30696192c4b689cd0806174c1538ec319dd0ee6143983285a7193cb3596671ac222720a5c01901c2124c1fe40d381a60acc6fb825b054e51ac1dc828881a737dca0e8e07040600b406982fb04be0dfc169803b27fe57e409e814b0b4e1774b358cb70b1e100c16f98cf123216c2169d30307b10b469818d2f1681086e39a8b49043616ca167ca07136e4c3a069c0d3283a2934144825b133d0a8e23784571b55034e7038df705660a8c18582890c9e189cb3597eb069209bc13882cf05a60b440e381bf1346034c07084c30b19342629885471a112c86833922b082248fa151cdf7061600f4703828906fe192c12d82a3290627fc1ec4b178a5e2c5a069c0d30c9d1d6e808875a8ef3370c3bc414183ee050219dc33b1642300a703d46b1bed37f664c923e898314dc2604225935e08926fdc17f1d9937e6b33961d16d20b7a6fbc833182634a4bac941d007a0c0c12d8dba9ab31edca4a4833982600f461f8832927f24fc90f4833982600f417d88332cd64ffc6ac82889bcf074c06d4de3987e00f26f0c26f04e609743b94dcd940e11326d9c2491b6520ce6e68833076d375e50389db08913756a4a803c9b9b37346ea96931a4137560328c129b9b0f44419c00d1825119e3ae8466844320cc1104dc5969a2e1413f8c02874f4d9405780b3074d36e605d8fba929b56f425344c5898a589224dc26f1b6625343c9849a91232244a8b4d839b0614c46f143b99b720ee26b1cd6304e5370e0be817f2075168622685a112f5113e0e3844e9b7709bc144499b8956074c4cd4db9933e12546d9c56f04d9368e0f8860a95df0a145774d9f980a2ff429f8ae48eb71d6c23792e89b3b0ea49904b5d96ba2e4a55bc49f06ad1bb63768ab69afb423405d901895df2bbc13c8ae2988b0a1413c8c449af71d8ca064d6981222b9269bc1f71a6d358e3b794bc9ac3088c01f89e498f73ef405d8c7a95832b0455d4d59913a193a699d4a3263d24b649694fa9a4334846994d4da9063b8c6974d2b812a34aa6a3c7570eba1b240ca4c93840600b46494d33974e0a1c5e04d2b83de26ac50c4d21850a0a046664899960e0a1464c43a9a9060ea44cf988f04d90b7e16f846d113133be4ce89970d6133562ae81a2877309b40e381cd07711dce0e381bf03350a8e3b982a299a309b414440d784de267c13687930f1a15bc06b980c985715bc13842a3933e09b40e682a30add28cea288e7d07f91da6519876918560c341988a3296834c8410e9855007e113a4ffd303168250fa0e2c323038a27fa503c0ad140d1d6e80892ed1a4113ee3c284fa8d5735dc66a44f1abb20c2a0e8c49f27d633bcb75419583a226720c7cd2709e101660ca818f00b108463ad86ab042103ae07583da9947084c3064adb9a5648fa376c78d0dd9266e1ad93f290ab21542a2854317a92156573854115b512ae25588548ed3328c66844ad8ed2266c79944ab895612dc25644ab895649da695d245096e487a635cbff18d62eca3f0d4512fba0c9419186ab2db10fc63f090e4851f) (q (ReplayFast.packedGroup 6 0x620c40783032e4e181446084df054e2d5414c82cf073216ca01ac011008a203c17d811f0566137426f82a70cea12a41d7826101d62d6403d962901b64e44ade8817012e145c30a83d3086257e40b580c5006903ae008826108ce0114c41860511820acc26e84df054e363c24a834903de025407543498022620c6c7880f2e4e0a62163d091222205e491b4045856601145ac8011007a0f4c43380db96b2137426f807b2722025c99483950882320c0cb878901b5011623386051182182415984dd09be0a9c008803d31060f4c16382591b1e12541d683fb2a0e02540cb81910616007c1a48044875b203c15993a30f820c2c99483ac87f7181400898831b1e203c14c42c7807a0f4c40782b304c2123c16395070ee663d41fd448f901e4e8c3e0932907f50b1e46082b309ba137c1638b5713420b3c47983fa88cf00443464401aa2207bc58f43fb86160acc1d684010b6636c41288dae875b16b453689ff075a04646d84399873209821f6c55327210e66531824b04ad0b4e8188421205d09de210840b220509d68048ffd08263e92110c40d13cd0746a428d3b04dd06ce00a8398835f07a451a4195835e2a7a0c6c279184505665b2849b1b1103ae00f807f80b62862008c011044251aa008c277002201fc0ac864b0eae1d7407581b3031a06546bd864d0696328cabf87631a8e1b244f09567152e267c37698cf03a20b7c0e3876f04ba5bac555827484ef01fc008864b0eae1d7407581b30c9a0d2c651846707a106ce36089cd0365063601e807f01d60d2c008875d0eae19346518277031a00f4008807f0eae1d7432680eb0696328c13b81592afe244cabf864b0c9a1d8c6a386c913c2559cc0e899f319e0974664946b07d909de075834b00fe004423383d8832b1d743ab864b18da33a4352819484430044369807e81d701fc3268011056a55fc144408d83c6030a03fc08d00fe0044b3489412cce59ac5ed97eb02b20abc53382d2811b004403f825b04be0abc368966b113e023426484cf2ff603ac9d1858d037e15ac14440eb8c9e6464b0e8009094237e41e58220811b348c075407f8022023413b86090d0e1a1403f427780220ae4008808d02b219244458da90daa028401e973500b6088cb12869f27925c9c3508ab508ca15a412d83fb0b321cd40048dfd134a21fc582827704f2196c60e8c2502a62baa046c01109ca00443658159091e21ec26581450f36016c5a3808d0c92096c157859918da0872265c03d00221b2c4e08159091e192444584cf10f62ad412d82af04be5fec28c89130c5e085c10d84ca8a3300f4667448f8022123c272c6051bb5123e0ac8d2301410f563d092f683f7123c1ea8ae682b30ad40084125898a038203fc1d3127500262728009166a2d9c2978b5e8023049403f864d002101fe60981fb04b601fc39a85330c0a270203fcc13007a097c03f815903f6096c2cc8cff2e4e192428d86052c061a1c1e68685073e146407f85690aca2b6c1884565933621fa28cc2bb2e7a14620acc1ef01f60562299c03d00b625e4438451b83f6304c01e825b00fe166467f97270c92049429982ad026203fc639946b0ad257e428d8a7515b626945f3453383f6304c01e825b00fe166412f8cff2e4e192409285651842280c22281bf26424f542998a7502ee473c8328d0d1ad2095a2cccbeb2909159601e8cff2bf214cc53a89a50f7d14ce1e28b052fda11b412b451b9502326228cc35709ba0c4203fc25f04b6304c01e805b03f633fcb938ced027a04ec153860b027201fc3029603318e27049c682c700ce095a163c5990ad104e61918e7d0be101fe609803d00b6097c09d813d0c160a9c09a8ced05c2096c0fd8cff2e4e192403f8667271a5214a4198cf18564c0c0e380e116ae28844bc851b027248fc3be8b210a6504e609c8aa880ff304c01e805b04be04ec09e860b054e33b40fd8cff2e4e57e45a389791a4651ac3cd808d0b521ac414c84950922007c28c807f058d146612b8b2102731f9448c4133827204cc07d80748a2b244c66744cb89961892268cff1046e49021fdc519102a1454041952f07f5132e11a8233050209e47d88aea89372d945b6853d1bdd0f5629e8bfe858f4f54aa142998aca362c6ef422187aa35f20e5c0f1039507ee008812589362abc092864b0f6628243b0412596c2181cb33864f2fd62f6c31182c701a62f6424d8b61058e034cb0286072cce2f6cb0e97eb18f60f246fc812505760b4c14c881c824b0f3c30384cb09a20ab407f810101f21284409812516a607ec615800909ca130c1108b05045931ee5b082c701a6181cb338bdb2fd6126c63d84dd0576037c1444c7b81f220766158288858f0d14163881c97b357743de86e71a2e0a225b0ca090e39126e24d8aaf8c92352224dc49b14132504069449b9412126c12d946b057620742f7828901be0d5a24dca09103a1c746aa860704b60ab4533880b0935299e373976d1e5e2b32504c6490c12273464749e58aa65fea312cc992f9909d613a862505c5238e32588e28fdf299cc2847e588da2c123b0c9cd0e3e181c3f247098c961d8455744e58fde1c220ffc2fd03fd02c605895348423188c108410b821613921c5c36107150d1e1a48d3c80030d1c000486b86c221aa4d2d8451bd92546c1f96468cab00945ec44a1894248ca0acc19b2b5e) (ReplayFast.packedGroup 6 0x84ea24942512760d5c6f0831081531a1c342864906fe403c03281d3029a1e2c3268d6d01520e140f782f681530dfc80780650c921a1c0e986851ada19340a6839f0bba30fc2d985d90f325c9c5648635012e340c39d850f056e084c4b8825b24624e340548b04842724dc4b1414d8d0e053410989cd0c210d6e2268970843f0d2c37483a706b6087a0e1c1c304230acc05041c3a01e0ebc12d85d70c22074c343868507520284389870d03861964206875704220d6c1ab8305062113f625e857a89e3028430944d999da4ffa253c24912b21fea20acbeb04e50f8e2828ee287370f0433e85b50caa167431f4197832e25d409a8486868b2aac01e433791ae4f12158cced04390aa65e289071a690a4e2ed98c683e3582c187881b108a0cda0e0c5bd077a19ec63c41998e5a534a066c2a903e20ac4024873f02d6289c0cc83450aba15540e082bb019a2a9c4898589057a4d0c2cd839b243e49ac8d88293104a210c1a783388737120c20b92ab0966442a066c19903820aec1a28555056205ac1cd82bd2686166c4979203234a436c8f180cd052600aca33439b809207c4154839b137a16c21cdc19903820aec1a281f10eb21d7c15482b1009226f41cd905f1f2609821cdc2590512278468b41c1868a15542ae97dd07360abc0cc82b10e7e05ac0e0439b868a15542ae97dd033201240f88a2705520ac42c482af06ad0d160f88049137a06640d1809503e2543c0248a2705520ac41a28015135a244c20a85b0868b06640d181f10eda1b241548259168106660f8819905721db20ccc1f10332156c02482b10552289cc60803d07b60f0c3ad8185151a47ea12ed06d0b6107c601e825f0c9a0ac4024883303e2068c15c839a83e300442ad864d0eb60ac402488330552132c8fd83c30c3d03c60789588839f074c413404994560ac402481cf0ba2097400882a92e9e31746dd41cf839e0ae41f141cf87c61b3c51582b100920f8c1a287c50c262934bac860d283a209c2ea85d70ab60fdc0e782df03e10fde2d0938283e30254ade970f03e2129c26c41f1837e07c41398288868b0d141a58288862b1e0c18a43e3afa228ac1f193b1051209bc44f867287c70964024c0490aba5fea024c2b1145613f40d189610ee60724024840311165f441fb87b3113e266443f878b0e6201942ee98b9088a0f8a1fbd87b0f8a183452685d5102a2bb41fb906d17920a146b3404989fa02042218a2b0092175c307888f0c1907260e48b44809313f40408961056228ac39f816b09e20abcbee82a7055201243e2941d1c0a244c0e0d20d23c6480c35890da809302043b981a31456227c024860b03823124201c0110805227e2ec8c5d111f00445b544f1856228ac278941d0bb21b3c5b585d1057513c60d180810ee625841588a2b0092368c30581c111160aec2e8888f09e21832447c2bb0e1a266439588150bdd222e3af87590d9e328a27eca2b056613f44458c490c25222e15c8a2b056613f4be882a901ee21fca0e888993c60a2243fc9cf133113f61598a2b0022183c30986e309f90e6e154876d25e613ec1cd42b1856221fca3542b184be0ac4a35487f8aba335426a856b0ed9209e3af87590686330a40ec24b1a2d2056b798ab690274df413047e58c9a180c5b547af88e6359213bd12304ee43d420790ec8f13432c20590c68ebb3f7c7eb87491fc11d5e4e198848e6b12a49f584aa8d6300ac2df94ea822f0e5408b8a068d4b1a9435846ed9a42559c37689710e13456411490168ddb1f049d1931f30ee162a374d5670081161e4e686e884730f7c36b404f82121bb43d281e70b0e231c45495e512121fe46f486d90d7e5a7c34d8ab91dea4d2402785b704720334bfa46ed80a20bd4b8946c18d32032c59246bf821255ea358c3951ae6549422641b18db21c9423e95cb114e22a445988d5036251ea352c3950f0a34ca350c6a10f5e5bf2350cbfb0f522ff21b4c1e706d204aa22cd14b08b24542327c9cf130d091630d824489b31364bcd463b8da625ca0b9c1d302e518969339259081e498a311c421111116962dd8825104e208c47385a511ee18ec2f8c5e90d7116462a5848b13de16443c596f88adb0d2c1a2856d0b15177600a80608ba319346fb40b5806e02d22e3c9532aea5bb228dc51b2f3e4a32227ca33089e0c8a2ccc3712bcd15b668d83108733071c1cc4397872e1772108c4df042213722b5c01106fd0f4e1e992d28acb1e0c645417b82f656dc630417ba1c6419c0bd923e8a670dfc6fb451b8b8e17448b24517896e4432201c613112e61cc62589cd0805144e0868b3e89cb0ae44e695dc84eb5b7413a43fd92622b9202bc08307fa015a265c7630e11005e7f780171fd113268d38fd7076a46a2250d1d123b612c48e44047808e007a1fec51307f9126e45e849b24fe16ec93e449b8b6a16dc940449587865824807448f801a5f22217c88f130d109e6d0906a882316fc9a24401a83e30d463943ff884e104495243fb924e2c0a1e9d19725aa288c8de418f8afa063a1d6c42f1189063e0c786be81d7078c0754399839a03845034349974209fc5b842cf8aa6068a022c609008903ae0f481eb1509036e6a797a2818b07740f58b34808b57ac2b6403588ce181415984dd006a01145ac9411010a0ffc24a952f003d01161598045006a0964200801108ce))) (q (ReplayFast.packedGroup 6 0x1db42b284af0fc215dc87a90b7061e32a429a85430a5232ec585838f197115de25b911a8acb1d245118d6b0843430421090b68aab12a428a82b50566448412c85611446155433f90ba8ac30acc15390d08aab12a43a485bb0d32288c35e852311ee23ec30a889511ce4df432084f71cca42f428290c1083642ea291c5bb1bfe1af2118c3610461146640885c10c1d145615990e28a1f1af4a2689228a1b06b446293893035141e5c097011815088e2d49735044513b62f784ed067513ee06586992c71018e065869900c513e695184052565139608980748993105c31141e78a6e079a263c7c1265103c608680f0856300ec158415f82be30b225fc2230b522c8c10e41938326074c2bb410b8216573a252c5b50b710b9e17882e689430d3469240d581aa28ca244c665089a06fc2c944238d9a6292206c69107f3002434743a7811225921cfc1f72ec5079e0f384f881fb03f43f8439b8cca00444b8438b8012539a147cb0508e61da20b0c28f02c233c21c2c4a918210d0e614827917810b96ab385e32b250b0e9bd84888087010c2c542c1858200446f1858a8583378c0088043b1da1774021421b9bc61a34144404394ee3482016c203005a58ac01f804312e9084e234814c8423096c3bc4199839a0b6c69d411982320b5a064c61b0b9d00963358198802f096415982ad002e072c01282110192084c19d40c984b20acc15680170192072c01282b90422086c3738acd2f020a24b0a878513f219ac3b0974e84371cfc12c82b3055a005c07b80c9004a084444c821105660ab400b811504b2009415c8a750bfd0456a0e87c50c5d03de06a821b1011032604a8c93022900961c283530b4e06f46394017855a0acc0e582b90422096412f801727ba4e8c4a0957f0b961de41a9835503761e043c280891b8a00941a1887d2f6a383a012c267004a032417a82eb050a29a2064c66d06620d22012c03d004a0764405822c804b19b41a489211881005e15682b3039600f415c821104b2097c071839b01ee084c144930329060c8c44c833b004a032400b871b1fe6491c11996c70c7216c200bca4301c6147ca3797b5002e1d748d391ab099212c43154017948616bc0f180172d8e0b9414387a30ae6195c04f8b8917322b5c1a082c105861c9c9ec83170939005e11982e9002d00968d091730686476430d82011fc6472ca37887d2f6a2d8c8e497f7239a4744250802500e20e2a1cdc1cb0422324c07b438586aa1de415687832ed90dee012839a83970acc15695e30572084412c81cb01e60a246408c2a83970ae438e81ca864704e4057820683970b2caf182b90422096412f93bb19ee0c8c14485ff04da09c453a81cb2fa22262108c21105660b2c050435d807a0282108c03d04210b2e0e982ca868729bc8ed91d50e8e476215bc17d09720aa601580ed11960dea0cfc1ef033e068c9e0807702ae2c5a14cc1ef01f60c1c1fc429383de505c4ca425d84ba2ffc2978bce84bb148c29242218b7e1af210fc9d90949086614d8b4881f3129424f94070bba57ba07bc21305120ab415982b901c6227406b862f0476091c10c8221122635544f180f701f2087a110c2890572035c12c82b30a31087e35185af007a078c44c822d13465b1c1438ad7093a2e6210cc2890572035c12c82b3055a2274317803d09ca1452109c289055a0acc15c80cd04260a4c10f821904b60964ab3931b28d6097210fc29304b20acc15c8289055a084c10c9781320e00f4be0821f04420c544d698c7144e1452149c2b305720a24156821304325e04c83803d2f82087c1c9822185120ae4008825b06fa267469080d7075217641dd421f8e5625642b2876704b6345a10cc2ad01f2278c61589af04b6092c10c876d19ea16cc2638564842726a427d983b2ee9081ea8f891683b30d7411a82331fe9070e0088176829b05342d841778d9e193c513414d829a29aca918256829b05345808b0e829b0ccc25f40a9892e141c1104067876e5a741e140098022002202bc17704120bc437e400983a61a1c3428649029a002402b85d718ea270410f83430a920c142c5405780121934343868500ae070c2c5806729624c7c0df9541298e1da4be640678c9a002402b80670386162cac9897103b2074c324814d0d0a1a1c4e183430a9202a410382132a823fea109c1c7037e0bf414942078d0a4c9c4e58de083b3162ca12861f0dda4e345d382470551070e02b800903a6192434386850bce4e8ca828ab503b206f40df82e10c6611344b88941284a1c245df8bbd0d362f0a033ccff00ce5c9c02b80090b16564c4b880fb00125c9c0e98649029a193434280a90b1650946b140a98f161a1c3428603101a270c6c887330ed20d0c14c883f2465019e02b8009028a52f467f858b264e0c1ca12405780ca33fc3428009159217744eb858a8013074c324814d0f1619341bf86870d0a0024033900f0bba01945648b3305965c9c0988137040e2cbc4eb81c700ae095c21180590a19019e1bf806680130dfc0048067801a070a004c1d30c920534326837f0d0e1a1480785dd00ca2b24b93839f0152311c10980970ad2002455e893b0e6a019c14787af256100262b480970f16074c34386850c06270c399834319ca15840048357056e34643d792868427074c324814d0c9a0dfc34386850426270c1a18d290a91) (q (ReplayFast.packedGroup 6 0x65ec4583a9081a1e0434387c1064a0a3cbd6858a80cf1a1433186650736199c9d180670b1502a66fb864900221dcca839485038202043b980ef015235d457b869126421f041ad40a983461dcc1858b271eaa63d454d8970800f0a9c15a82b30ad6001c12f825b1bee1744324877303460204a838011032e367457b80a9038203bc206830b0f822c9c57d897083831e14a58839a815302a433281c0815300440e481a303821e4c3c289b513425e9c054848d2962157a0e0c0110ee6521420686870b16012c05d96fa81df0024077419780960044a838773290a403c2c54007802215ac0038df70012065a0afc15f0389065e02583c2800f096c12f856b00960a9c2e88197000e5f320cbc5cb0646162a003c769060628dc003833115322f12014c4110b55001e0088a70800b16dc00340038566000c002911e800f1d2c25b850e800b097c00382b3000a3e7c060903a800f00a42b580068053000c159911f005220cc12d8de3002263b4c4583b7271a162a014c0070052052e00480110c2500a60038009056a2822003c0030566447a002c0bf1b71000e15a82b3224216ec28a87490006001c002836f032e1094014890b017a052c32088eb11d2217c46c83770d720ebc37a82310c222af40e04231856a0acc89085bb000a065c21280290a2a1d240a5864111d6217c1bb8007017a0dbc64283bd2215052e15986352e9219d415a82b32242001428a8749000e065c05e8029121610941b780030b76052c1bb885d11b21ae437a8a4d0c1a07062ea85d709524484a19911b0a0a20520a5c3af3172183c03285d72e9902f62dd86bd289a2492002c0bd0566001481b82b5224214541539035016a052c81940bd856602f48799603000e000c15a82b3224214543a485bb054e51ac25486bd11f6239c02381c10462288c3f183f4846342ec33d90c2838318f4320861b083e42ea05ec2b3017a3efa0a5c047000502f615981c121e60ad415991210a2a02d400180bd083e42ec023c631008d02f615a82b32242145405a800700061d242dd946b09521af447d88e70c86185402380bd2175011ea35837f054e0acc042931b1dc627ac53e82e50ce206ccac989d9008e1a4c0a541c185660a9c05e90cc800f0ad41599121054e001a001c2b5056644841538003000f1a648684003856618d4002800718a20ad489085150e9216ec00186bd11fe23ec42f88e70c86186481c892521d9000e15982b5224218d428a8749000a001c62880030a3e12dc0d1876d06b22cea001c2b322020acc31a8005000e314415a91210a2a1d242dd82a706c6186432188e5000640dc863820101764d5c7dc85c1001a136487582312151000e15a82b3224216ec28a87490c6a00140038c510c32190c47488d90d721bd4472886307ca239c1b182a705c2065c014934f075e0704868800318b5070615382b30c2250942e088d103fa080485241978566001481f4007800a0ad415991210a2a1d242b08699000e065c30c91210b760704a3584a90d7a23ec4738643082640ea0e0d03f017a3efa0cbc2b3220102d6b178a22800f580c3cd82b5056644842b080050a2a1d2488080070826101481d40078c320d8c34c82010b764d5c2e084d90a35001615a82b3224214543a482a7038209dc0028ec328d6096425483730882432c86786190d2e148a002c1c1056a0acc89085150e9216ec153800504b2001c05a90cb218e42d473088e511d64c5c42f88fd1c5e098c85282b126423ed486483b5120502d625790be800f1e24003861b144612a418786990e9216ec210884111ca23dc19a98ef0d720d3433a86f50ce618342e0823d10da43fc14187e119b5001e85c840b216d00160e082b50566448428a82a7000a13e43c482590d321d242dd800721da42dc8bf830f084208f447288f70be263ba003c40b2172186c21088e50cfa63ba002c2770a3e070415a82b3224214543a485bb054e0964244800507ea12bc47288eb1cb6431c98b886310be59047da90cb11fa437419b82630862025c05a8191032d001672b90b5217242dc001c35f0d3208043a485bb0c3239842d2935711ca23a42e185c510c6236435e86b909621bec2f685e90bd612940018005000e0fac3f6834106265d6cb9844af8e9216ec30d83f511ca108698b882308411226869910521860c3c3a644218d322d0a13bc2b503820acc8908515054e09dca3584a904b21082220c7490d32288c2918619217110868688a23217d0dce33f90bb1446433213bc6350eda44843a4827704b22f5414291210e9218d413b876d17aa0dcc86390b5219609e43104373a2421d2432088e911b216ec34c86bd095214a20e0c2b50566448428a87490c6a01ec2aa946b04b215840e0876d0aca12bc3f084210cfe0dcc04b88211302105ca42950704ad108628b90ee86e7361c65e830f084107062aa81c110d20ad415991210a2a1d2431a807b0a0a205cb1485ad2cb61d3c9c886290a1251ac1b984410a6a157c2448dc48a6b365c9d8828886e711344ba83950ada3c8a0e0c2a704b201ec28483250ac21554a3582b50566448428a87490382186c511830f0c6a0dcc88490f1082e19fc6548d9719490dce89085bb06e63c0433f961b10490706a3591210e9218d485b90bb217a105c2588d6b0382365c4cc8767218619cc3dc96608a5351ac89087490c6a) (ReplayFast.packedGroup 6 0xf8c8cd807110ae02969d592b680e3186c1879317104601be120829104c60af49f280c922d101ae001823d019616f454482b3056a00ac02280230fa2215c43093170fea01c4073919b02f20964578406986de01a462d804300d64a9c205837a80d70dbc1ab84a907c6466c3f0830f06de0f6c95b8417193d01a62de8023019631dc1bc817910ae216496a909f10461f3412c919b061e08c414a4045a4620304015c003047a00d400382b505c201141bf815f00de3fe470a8e1102c23fa4035823b005609647d1402b897a00ac1af86990196109405e892515fe0aa43a1874110ae21740ed816d10462364b4c969b2c02041c19086db107620f441c882f03721dfc16680690c2e0832035c035008a0dfc0378fe902be0ad47fc8003005608f434c890b097a0d7c00381611c223854065820105c23f2430d80e9267a2bfc154885710ba216c0ed93171046204446c88e72d325a6c35e9601020e0c6418b874302fa061c03593532d1a0294329896682fb1b7440087fd105e234c2e682cc81d3057c0378035008a0dfc7f484171fd901be01a82b5000608f4022815f01d240ac1bf86990e9201bc25e8a23044223fc42f933d082e3f32037c7490d32032c7e5830f00c63cd40378ffd1f4a05ac43440e982be01141bf8003047a032c01a8007054e0ad4159817d0eda09d42dd874904ee1f6c07490050346071213bc2591f6d09d6805902f05a616f415b417d806a0ad4815815f008a0dfc11e803500061a642dd874902fa23dc35e84bd200505f60af804506fe08f401a80070006225412c817d1f4a3b14160900082fb1d2434c84bd044202f447d88e71cc23e9c77183e309ee0e8c7d5415f808a0dfc11e8035000e000c15a90311fee40240af8fd502fa1f6c45c874b0fd64ccc816889510ba4cf412c82751dc60f8c27b83a32041057e15a8007006a40c4001804506fe402425e823d1fee0c3c0af969b1f6620a43f988b902d6018c434901482fb05e412c8fb2808b001c01a9029006a3fc41d7823d006a001c00182b5056609dc14786990b761d24014804502fa3e940bc802703e212ec7e5900505830f8c13a806d1ff905f63a485bb28d63b0c254876d1f6e068c0138b3b1f5e106c7d4404580060ebc147823d0d321d240148277006a01140b5817d04b20b04a358ec30952288c7e84029805612f401442c184b23f2c03188691ff901161478749075e08f401a80030af2011412c8fcb05630c3c03740e9847a00d400190050976288c12c8fca808b0a3c3a485bb047a1a6413b800700060ad4a358ec309521db435e88f711fe240441187f3108e5a640748339057a047c1a6830b008a0cea147c035056a40aa141c4a928d63ef213bc23d006a000c15a902b203e12d47628a231f5a09647e74027804e05e4360423d806a0a9c7ee82a7018246d2118c59f1eb101be037969a8437208cb4d406d8c3201b49ad950d09d101c618780710489071625d81c50e8e1b045958fd900aa2b9a109c3d32481071601381c483ab4adc8c691b5256a288c918413d827a419a0e4cff120561d2481440b5a36a4ad495b80b523190716011802b1f4907066df90e8832f311413c82850a0d05862dd85bf244504f684f8749213904d614083b881e309e46118c0706da307a042cc2504f22ee203ac07516322b5c58e836d15e901d61408cb4808f17bc53b83108087208462184b925a100d602180352c06001c6f182610d1a011c41685b0808700d41bf9603000e0a9c159803d026a04f402d804300ea0d2c10d4043a82e067c00f8ec301e100d600382a7056a0acc021808510d201ec6f18161006a06440ae84df102e0c4201ac869007a07bc6948ced068a00d407889db022f074c0ea4035807a21a40f7807b2d1614142d385ad2722205c0cb8117006a622c2ee894c806b00d414441178f2e1bcc17b8117115d065e28280f92cb6553435283150abd058603d886909520d5c0068161068a5a2c28285ad102e2054407828882c3055c2888ac325f102160218085000e0982042c2a7007a3b8c98d808513d6594c09a813d114202cc78f89d682bf05e401380cb0d320c3c7cd80ec815346c493b925b00c6460a021cced05660ad40038d290086288401e805b027a04d46f182a7001a0f440af906d04c2182c05482570b6208ec1248099038e15bc05982470496548cc419727006a03840b08b57197e0e1c0a6871507e2224a0afc2b3056a001c6948043001a0f446768a21007a016c09e81351bc609640af938d0ce5057e1448a2b31065c9c01a86050622363c1ab815f03a601d20afc19f282e24342af4043807a378c030988b15921774c768037015241b412c8097008609b46f298d9157a22441c288ab062102a612b93270b61019e1d7988b127d001e2b5825f04b6001c00182a7056a0acc6fb8067015205ac0cb800902bd065e7ed8fff203a3fb47e6830f11724ea4b4d40a985660a9c003825f04b6019c6fb800301521e343428667064a057c7ed8fed1f523f34187817915d209e456a40a985660a9c003825f04b6019c2e88df7002203bc054800912f20c940af901b1fda1da464c85fb0789057e6f282c081530e2c6fb40679bee0044054806702be1f0c206415f9bee03bc32485d10022065c0e087c11baa1a44308942502be09bc2c58213076107064b8988d2b26113c2c5828f0761))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed400080c90cce031437a932704de559c44e81cd015e08ec12380031c0a31c4067806f17522f3c5ce8bd52d1e0cbc696950107d2292a067c7830bce033c00680a0819f032499381cd2ace000406284f3019e2f3c5e5968f147d033e0008d070192559c8fd8281198d02d639080c8800303243e08001008300443904001818a1bd4064800131565094ab3400186fe03249d180011c121f0433380b500821a4205ace0d01910106020900e80931f04345942504dd000606493a30cce031437a8bbb178e01245ce824704de0ea4101800118e22e340e886db0bc2009c14585c70592292c4189517115a532c5e540018192199ca6381cd037e071c123826f0f82085c000878b0251000610b86c305aa0002024cbc7177603249d18ba90cce031437a80b5179a012406798d901f22f5419780e681f31f043978d4081cf033c06493a3175207a40628bd50e4e1bd455e98d90c2250946108e03133e313c0e6823b05160b7418e82e1106e212a067c0c90f8251a2024c45d013e03249d18ba903d225dc3e080c50dea31c45c6804928ae18d43268bd50e4e0cbc53280cf179216445e54049861a2ea40f485e72fb20cbc0a6804917a902d61868bc7013e15cc06493a3175207a419e8bbb0f82199c06286f509ee1ca40aa80e718e22e3435380b51796292c0fb858d0a3e04b43458abd008210d423d80f92e624da445d814d10a65f12096c1e90c6a19346c68bd481cf03243e086670d2203245e380c50dea010467d8bbb08ba027c9d18ba903d2292c5538053025a55bc5e540c5819205642d880e7018a1eec0b0c0090e41057e157819882b3250406241218dca5612062cbd3018a0a0466f80ed800655fa062cbd31b12032414282811b0a337c9d187c32a42541c6c08159194e2ce406287a501da02fcbf9872081db2ce46538d8913e627c4a7b40e78192039c5e982850502361457e8cde81cf039c06480e98f7651a2073c9410b61032612b80c90197000c55a40c98192286c5e840c984fe0a145bb40bd8f820e7a05ac1e3076502a632487bb00121c5a052c6650819028e34682de811f03fca09407381f61192038cb0708de0532037c003150101b6142834280d7132494e8409257101a600182ba80c716b464a8abc808b0afc54b8288806b000c3f84031896e4482015c0910a7a0eb42c040298a62023a013c2470645008eab793211695008637f9120801f07740f181ae800f1b6caf64005940e1122001c02b0006001c06092b48007001411e80210d32011410080030b761d240138675006223dc47f885f0046003c1af8029267a0ebc31b8518804701140138007054e0ad401182590cfe02d2011c003047a00842dd80450e9200ac011946b09521b0401382b30cfe3242007c003047a01140078020806308f402280210b761d2434c86bd095251ac0108003097a08f4022800f800a009c33a80350e9216ec34c830f0c365a6c210882511ee206435c82450dea003c30685c112fd009e0108045047a009c30d842100d5009e001823d005600842dd80450e921a64011802700c612f4014805309f5009e001823d005600842dd80450e92001434c8023019608041bf946b07920ebc254804d004e1b0427d86bd0a4605d40b7812111ee16742d1861910465a641a0803120fe09648c440318f9600c41c887c9014601ca031c003047a00840228035856a0acc8c182590b7601b4839400580d2000c0158021047a1a6402280630e9200d40378005054e0ad4038816b04b20ac48c1407184b221a4054403580d2011401080630e92001411e8699006a000c03884bd0052288c12c8fd280e301a4022802100c6001411e800300e25a6c41288e7108620643a485bb04b20cd48c2861b0c7a09f4120407180d20014022823d061e09648c24069808a00840318005047a1a640158007054e0ad41bf946b04b212a410987490b7651ac25486bd11f21f341d7867d1eb216742914063800a011411e800704b2018c187919880c701a4a3584a9000a096411e8021008a000c01580230196001cb4d88290fe603b40b5919900c621a49524069804200ac11e8007000601a425e80712d3620a442f84fd12460efc95d4071800a08f40108699008a00ac0038003061e09648ce83c100de0cc42bc4069800e49d2002c00700e2000c11e802b008a008403482b5093649d40028179019612f463b82a9078208fa002c6990046032c8519079097a0f040028c7706f201bc0ba88570e8a530c10d4071800e0ad4034849b047a008434c8045006a000c159874900da2a84014907280db1d240bc802703e201b43ed804306ae496c1f1918280df0f04014406d882601b2035c8e531dd01a6001823d004201a42dd946b095200ac02287490d321af447d88e711f21f34013837f075e426c33e8f590b3a63ba034c02b000e02ec84e402180d20ad4010927704b251ac254802b000e0a9c06081d480d30ad401580bb213d008600382b525ae00ac15a8021077e4ada010c2e105660ad40018035047a00ac02280690b7a008c065802118ee0de40bc8857213e4c5c411825923360c3c30d806e804301ac17082b3056a000c01a823d00560114034836f0046032c100804306ae029442b8071233609641f1909f00424a9a035c2e105660ad40018035047a00ac02280690b7a0dbc01180cb1512010c1ab806b254e) (ReplayFast.packedGroup 6 0x7f4060831505be30ccacf801110d2025c03c807706820ce4001834286730b7cacf809700ee01e44348c3300220c541e4834500e20ce43be8463050e356a1a2caad29fe5f1c50b89128687474c8f691f1241a101421984788683490c0388aad29fe5f1c50b830b1226482a060c1fd06fe0cdc1e780090682030481443418002101420d83410182404a1a0c86927220c442a98003240d0ce69218405083648ac91f83ed10d107f60fe8311000647ea0fec37f07924a141b092b7246212a419b80010ad64ad43a485bb0672507430687c522b217049c181fd252e186420792b11d864aac34b93bd306d0ce6303894116d60cea19bc37f0792564c1e78003002e01a446e838110d201ec2b8959f066e0ce43048288867305143e28311000209f423691fa866f4df42a9972d136e0fda172c07d18550806001815e82c30a84034415f8cce05840af841517d60b94a3f416182be051400b8ffa82bf058433380e90f061f0c40f961502be47ec01e80c11fcd074619b91fa82bf244cac389ac81d3000c074860303a21b9c6f98201290a057c9c641d181d2180c33381d1040215241258d30866f107c0004335882e0002191d73d18e50c761538f1886330be4abf422b8d3608acae743179b4a000218ad3a305bd0c4e36589a0824b04944bd4311807a0b84050430f85c24f74489430d8fde2e42182c1092ded0bfe3ac875f1add0bde2a58f4081df19940778932837703fc4c641038376040a172c003058a00ec253827085bb07d408882fe85ab41b400042d380262be2166c53b17e502a60548d9285970a7c03442c9842a07fa160c00301410496092806883270b2c0c9962c80d701ac31242bd83ee1e520d8c009145106363df82810319013602681b0856f013435642b3809a5602158c04d2a950aa602687de837301340dc42a7809a1f5214ac6c9136d033601a8003019900d60f780fb282e00d202fc8351599010ea418992807300e402f40319042010c018911a8357057458640a98012303405487bb0e261b140d541938326017a0e2c5910f061e040e24193807200dc0c94291884a0002147c7bd143909f65128bb304f2307a0e7d8d9157a1b54c1a81ce84ef221c458843d0eee140210dc21b08b109d6165846484d7016c4d587f084c7247c2508ce680ff004c03f42558ade092412a4059800601620c8c1910395043e3e0868a80b307bc4be826b00b209140f7826302860434a0b801e80b3004c08780590fe109ae0f7858c84c704c40624255932a2ac2122c0fb0886043c9e081ef1a56066a052c0a512820c4211fc3052afd07e615f86e11be502961228c19047e029467f8a5a814b02940288b7a814b08fc1228c1903f230e43e1825508c202946184255848a306411f8c3d2b4234746044245869a0c42120d73506562aca11fcc3b050a2dea11ec5e700dd08c63d195c88443053c18f421b84361064212915c8437412c20b904683a7074c272421383a61f72108c1d3083901f60e9807c841b074c201413383a604ca104c1d311c501660e980588407074c4ba420183a613320f8c1d30c59076e0e98da683b3074c6a241d783a6121a0eac1d308bd002e0e9800a8397074c17b419d83a606720e2d5850916617a0d7c1d304d612120ccc28b0d66061e071806882fb1bdc0d04031897200c2091c0fb024503de12c8003052e03da0bac6a30662297c64c416f87f6249c5d3416d8cce075c3028255193905660e98337012d04a60ed96e481f35bb423f80e785161acc03440cf85e65f12064c6c90b6503160e981ef10c902d600c8db28003000405a8c3f0b6102d600180c9019e1de401e80c9019e000cabf952127ba02d40948001018a1bd411d80e703b203e416f941d2acd03e600081290006033c9ee80c92a4255fc11d80e7016a031453982f5239d039e4f48aa2819f00042d840b5800216c4094800300020314064957f27ba548405a89e905be1d6c07380cf31460cc45988b37031628e205ac0c900061de410882590252000c00080c904c208ec12482470b620d54abf8a9127ba1e0c551820301f202d410a89ac8253000400193b50b6103e600080c5050a2a946bf80510b91039e1428ca4819f0a146c340b5850a31ba000c0cb0006033c07380b50002031437a80c917522f3c5dd81eb0f5a11ccae888cf10a603e409495012f8a292c17087cf28d104a607c80c90cce28ac5d480c917aa0cbc5ce82970b2d03e60008bcf018a039c05a8bbb17521eb4ae888c712121bd40648c71171a237c2f3946881cf000406480c50dea04a40ac80e718e203e20acc6f5154e03e2073c78305f6039a096cdbd028904a600180ce81f32f3c0f587b517aa2ea43c0865f30262e7419781ed121e37c4be28bc90a3e1494b47884f2ac6565428188a908f62f2c1c184e081cf2b1c06440b5802202d2067c0011a0e031437a80c9050203e46388c5706da38240088129001a140c10480e7019d04a600880c50dea31c47f380cf0182039a07cc281018a1bd407c803d154e29ec0288fe681f30324333958701f204a467b8145298e072c0a697cc8253032444d80c90cce561c00c85dd002202d43c189ac81f304441f440e7840602d43da87830002031498180e71a0e0a0462b970114f6545c66b95cf2b865c32073cbcf17aa2e340f595c51496545c5e58fc11be21d2490540cf816a)) (q (ReplayFast.packedGroup 6 0x1260018049170609fc6008ab5031901260978c050f4a06b45729521048e2edc9658333290652145ef81bf039a02bc05584611b960b840b6810f14aa012407a813f17a6012c0ca412f825e058c35785fe834f5e2ca1386ef0dd60caa0b1cbd3035a2b940b18be70a722e8c0a7812f180207841d588c5271235a4c0d8ef714aa5a4c5db416397462f4c2be812f1802058c5db8b5b035a2b9413f853d1706284c461957f11620be41b28bf72b2253541ee8bdf05a2559a0b1c1ad15ca053c196857d025e1a840d6836d15c904be0d68ae5025e33fc5db87b1034e058c3698480839f054454f4163800604bc67f8bb7035a2b943d889b909d6058c0d3cba3065a0dca0b1d7470c9a1204398876b039e045ca9f81632775063e3778240825f1ed40d68ae514aa069c5db818f17ce50d45d18731137204ac4899427049e3502095c7b114c2039429c81e1025e02ec0954373829e0db654f8bd2831f069c5db87b10c9a1ed40d68ae503c20dcc31d86d3031e2fdc24085850ffe2e8a0d3c7b50c9a0dcc0d6857d034e0ff455a82e114aa2b940f0858106da231c3fc837707420be43698b95138a54545e14377afa21b1c4d0437388c24ca45ef436d94aa06b45728be701ca5c6468e8b94834f2ad41708a550c9a06b457281e10e5e4ecc2a88bd317ce11b46b481a686cb1cbc2a88a0e835b06b41ad85fe835b06b40668c050006541c5db8bd3031a0d8c518807306210d8e6628361804e53bc14e80af051a27f20d6c46d17a5060e3d298068257231c46287f9271204ac0d68182834f14e4a31850d0b0101265f381a715ca0d845e180b317be117404c800106e235a42158bf70cce19d44c8898f2c322e8ca7b840717fa08ec0244361834e2b945e180b317be11740e38be70c6a19341be800110aa30141b88d6906c25ba467f888511062edc403891d0f4e0ccc27f875517461c8cc2943619786295401e95e6834f2f9c5e181a700b200041be8a55007a16620d3d507176e033460287a7178602cc5ef845d015e02645f38bfd0a6e069c044806112ca34ac6348a54834f069c52a803d062231a40018fe6834f02bc0e681c706ca2c9a087c10f0bfd05b62ff866729f60234087c011048e52140e3985329e205b4c44408da59606343338c05176e2b9419981df0f4e2f0c6348363000211a40488361011a179c5d1810f2c3218d40d38bf686c7047c965818d0cea30145db8ae5066626444c78bfd1b3e11cca4e94f712262e8c14b802686c331a45e1811f007a199c1998469011a2e8c1238027298e3fd49c682973191023604884ff0e4e1ff440188370fce536c046435f94a6014c5e0435b80064f720adc15b052e24aa192c7b3085e27ea180d6032f5108c631c82308577000c00241f983d2078c5434173801e17bc19d81690986151424e416997320a1c5d0414d98ba267a098c63105a9048e25f826c822f18142d9406380ca006c62e8309008a019200dc065060e006c032810300121774c768c9500c654fc18082a5057605cc130401b80ca2b242ee96030f762ccc09b813100c2622c0048117313a00ec0918549003a07e4afe80fb27d60c240d882ad03e205a433482612636011c00d982b31760c9464c814d044e260a192c427000107c61278324824701840328137022e002459986030f761c2c64a85ad02e607c46c781230f39084e1098dbc807304c401c4083940e007c987808315610d66c298247185d0d2e5fd8bb5308e4dca1a2c7a12dce1d4a1a1c57f0c7219821a0d32130aa113219bc0b10b150a8e001946b2c063c54151433581fe0172151c3372c060a8c918946b14ea133c19a82df0673638c01e4335ac060cd2151c3372c0615ac3468681054648c219bc00328d60dfc1e583cf13920cdc0e381bf04ea075a19bd59327aa2bb43658a7504cd0cd62b5868c85470a8c6c2407d807a016c09b813100fa36f218bd6bf105509d650f88e084c7084c07a416380b6058a0e8c4dd2bd201a20b0c215094d05260e3856f1b9e0582058c0110162052433385328293004470540b18022382c008837f002261cc333866f113a02c40a489f88163199c01e80110f0a4f8c690987300de1e4ca5d8635001a559c02585ff016260bc1438bab08b65c82058c667007a00443c293e31a4261cc2474005800a2c247f381d12416004412d837f31da2ad49c691e30162162a0e8c63504c61a3207ec275007902c68fd82632681001600080050162478ca35837f23f6567c008920b083e101482c886923e102c6058920b04be1be2058c36f0c6a228a002d1fb0eb60b7c008800511460002002cb091fce51ac1e581d101fa02c42248005015a0c5c70e40fd96123f9c434807b01fa00f218bc0fd161201747f3426396123f9c131960323c5098e5848fe704c6482c00491fb007a003400887d92b26184cc3f92e684c70cd48fd41d183a215ac90541d183a241620bac17504c632620f9cdc108da359a0cdd38f03e60e3c9c8819a838b152c0e243158f6625ca166cc93139609ca12ec25d179a0b345fc420f841e2ffc2a08be284df11a465841fd83fa1eec13780090d8a37d2137c1fd0f76000c6aa83f8808b5d3c00187d9008a382c5be41fdae9e225c1bf89410512559c05a826f04b6096418b407986fe0f3c03c946b01fe000c0a2407980f251aa060c2c9101501e61bf83370792) (q (ReplayFast.packedGroup 6 0x2044c589890e1e2124c1782890cba2e841238ab2833b2b8c0d28a5303de03ec06981ab282e24f44f4825d033a0b843f8419d833a2ed40698c0303562feca4e832f05122e8401394ef28a60a74057828c834b2b8c0ce8081023e07c40408041033a2ed40d58bfb01a6300c0d28ba1036f056c14441a5865e27a4a80419d810201040d58bfb01a6300c21b8a5302022f441b388c7105e24240a388cd1725051e36d96ed05da039caf6408181a6300c0d58bfb03d62f444f4800b030623149c4808115c613fc5d08941036e02f60da8bf481030a64c5e8bb504f62e0452980bd020206745fa8147010226cc632989d073a0a320cec6d1020201a42a9961913ca33e426d80791956587a05ec1ab13d2077a040c4f703562fec0f580d318062f444f481831186221c08082990102294c0a38d39313a2f741c180bc828f1b440d58bfb03d6034c6018bd113d2060c463882f17de0744084819d06023c52069c1ab17f607145da87b101a6051c0d2872f0e6203345fa984717a2073c57141c597a2002c0d589e901a6051c502830900ca0d7c80c40d383562fec0a386cd0aba27a4571855117ea05440698309038a0c940efc06506be405a0e2c20d0c963742069cae317a22ed43d88a9f308e1cc44c3820d01a6132a0dcca9f17a1051e5e881ab17f606e4529800b2d262ed40668ae3028e09ecc23892d170106e60018005023e33020d5c1810356567c57141ab986606aa09ac16b125a04d20d5d3a3036e2fd42a58c03274606dc5fa81ab17a202445da8c03066641a20dbcbd1176a300c199816b02a20a24afa87fd106e22c40638bdd016619c4a4194c7047656aa0d5cbd127462ed40d58ba1036b586414441ab81220ccc3d381dd09fe00cc3fe86b3106e005c168419f819a2b8a0cec2e105fa1b445c980690dbe53d20c0c00b17a1051e3d8857d03be0d344f4858505122314496938917a2252c5d041218dc216a438c819d16d6070cc39410ba85a4e2ca1b4105802608544e3406b80d60002077c149040503465588de7043d033e0fb86a8817b0f7c04f843881730bb409440a9a9ba2a54068810a8133077404882308017002c066800b0a3e026410780a901721504a74833a817302a404c800b041e147ca7485ee81530264b69820e8133147c04c95610016026428f81ab04b9026605e853b0016147c067825d028e026405c80a9020a03bc13e410594a204145d987a703010416082810902422fb20c0c7bb1766060430481b70d2102a618380a883032efc5288053291d03beb0c8c6a81730b8418880a98da2250c9ce8079015102660058101019e02f429d80990a3a25440f78a02813302f429d80cf01de2efc05c800b04ba147c0c0893d013a2dfc0da8099177e01045d98a5100a62574a778c6a83032ecc3d397fb011224f4528827d00a6586463587e881df02f429d80cf0a3e002c5d9825d028e07a423381710a3a01040ae972d1766179c08b86050e6e0b0c380959526362fb4acc86d918d6593a05cc51f001602f429d80cf04ba051c37e826f083603bca97817114a22ecc3d380b918d628f4a2895e10e765d8458941718202067a0a3c32b1765033e05e852f0016033c0a381431761051e0808287071e2fd20a1c101071d033e49a800a817b002c05e957917720a1c4a38c02817b002c28f825d02ba2c345dc820b18065fec13d8b850cce040412c85d281730104067884f109a22a447782092bc235c43a886b30202136a005c143001607ec28f80b915ce14bc05e8ade8173050c00585470a6202e45fc41438016215456e854717d102e600581fb0a3e02e405ed56115ae0a1c17b8ae28173002c0fd93a30016151c04881fb017202f419d40b9977213dc0e2851f14ae050c05c8147029e2e9450881708173295c5dc81710172093c02040b981722f820b8c6a3320a07820a3c109067a07740dc82a7055221443fe88a9019e060402080e30da2093c26d8b9708f62a520a1c1dd193205c4b0c8a3d14222e141458b970d46256a005c51f0016050c2a181470d562f8c1318bb306160cae1438bfa862b00443b6430b8e5e193462642638286002c0a386ab0a860d945f1420988f6122cae58bec828f147cc85414380162b8428f95611e82130a005cce31aee14f428f846d0016050c1048011028e2b62104c64d0287147c6bb8ce30e5e313428f8d770a7a338c104814315b1082629e851f1aee338c236800b075e051e58886132565050e39780110da61d949b087b9098504fe0a3814300b6098a005c72f0d9a108c005856b09ad002e248872f027e002c3c986e3041107165fc81c517e10af69dd8cf705790b466e98068849f1b9c36882fd2bb9090662e81772839081604c83a70ee507c648981e1861600120c8d5650322514a0d6cc27000906563d88d0e831f063c50a416d85da2742098c6270261058e3268e0682c31ce40f8401b8c12006a09fc6cd0629033e0f280ce804b192c012404d8a560132097c00302c1043e088840081eb37941e140ab875e1252046c29705ad0126ac99303040901060248bfd274617fc0c6804917fa0234572855b00b229545e98363007a01045e18c69128e2f9c1be83711fd101063e08040811b01245fe87c102d602ac3df80f514aa010404640f580925c9c5fe40abaa460632024c1ad15ca01245d1814f025e301419887a506d9) (ReplayFast.packedGroup 6 0xf62073c0fb0a150386a1293e50f7608644d082aa81a3000c0678cff0d1a0044050837f01ea0342069d8ed00dd0346c768336819f000c1ae408b821a038201fc21d007e0d02031c2df00d500be0fb81da803f018c017803d00b607dc045801f016f000c289408b805e00f4a4a878503ee4e8c00c8889003200f42ec82c5157e0b92031c065005e018c045819303ee040c0e5408b80ca01640ac406380c6184a017c02f04be00bc04580012c0602dc04b80b9806a00f205bc07b2f9d023643497ce805f023400896031bee00ba046d603030a0002045c03d00061d6c02d83cd05be01cc04580050eb627a416f83cd2b260b1400096030022089c10d408b9c3a375a043c27515d902060e381bf11c2075a017cc1b0c25009e043808d14a602045f2802715c602e40458b93016e010435b86db005e0bb45fa81810e4a0d1205bc08d011602e40138ae3317a2ed4b638087011a294c0408be503c62444428937103ce31fc5fd408b8172021c046808117ca022c5fd8537016e2ed49b982e110ee02045f2808701162fec29b802715c662f43738bb50512056c0828ba107c218d405f8261049207fa05fc09503fd022e05c802715c6021c0468a5303c634fc5da87a7017e2e84393818101160b8443b86e72bba1acc3628753122a20dc14489a929b60ac40aa8bf52a660b341c7408b810e1c9c69f8bb50f4e023452981e301022f94488884d11de1d4c4af86b300820bf404540bf9a7e009c0db8ae28173021c05c8bb5065e2e840138ae306c20a2205ec6f503e102e60138ae3010e023452981e301022f94c5e8041016e2e4c17696c327462fea05bc027119a2b8a017c087011a294c0f1808117ca1a7417696c301c60e3c5fd4027810e0234529808117ca009c1998331176a2e841c68b932ef225040204027810e02045f2808d14a603940b5898b1312438cc839781004e4e8c5fd81e719a623145d093891dfe2fd441a8a3c804f0234529808117ca0394871816b005e2e84144981f004d00be043808d14a602045f28bb52efa01043d3816b2f02641c2a280e5005e07fcb634087816e2ed460180cd15c60234529808117ca021c5fd943502562e8417081a72d8d021e60180b90d9e02340408be5010e2fd405e828f17de11f40e1812106be019424f901e817b300c0668ae301022f9405c80b7176a023452980e505c20bf45c981070512039c09a82b3174102e605c808d14a602045f280b7176a300c0668ae310ee01040958bfb051204d40b183a5129214b45fa40b9811a02dc43b8004816f300c3dc823f00820d541708c03019a2b8c0408be527462fec29c808d14a603941b4810705f22e4a046c08117ca0234571805917f602dc5fa852103d607bc07d80b9176a02f460180bf0082160c0f686b7118e2e84484945308fe03dc5c940bf811a0a6457140bd811a067a05cc08d086e2b8a05bc08d15c602dc21b8bb4816f0234571805917f603ec0f780cd180605744f487a501022f9429b827b17025864a0b8ba1132a0cbc558949d040a02bc170804b149d02364c5898902d602f40468ba1029e02dc5fd86a119a6300cb499847037102de0468ba1016e2fbc05e80410db202045f2816b2746611c05c82e1305e044405f8bf50352038ca0940bf817e02f49d18041176a1eb40b5808d308e2e840ee808117ca033c6018545033a00ca05fc0bd008202045f286b71806033c05e804101022f949d180b9305e05ac046984703ee2e8405b8bef0db22fd40d480e3140502e605e804127462ed43d6816b011a611c5d080b717de1b640408be503ba0d447198851180621cc067892917e9023605b8bef017a010436c808117ca077405f8c03011a2fec0a9934917ea0b8405c408d817e300c05b8bef017a010436c808117ca07dc9d18bb51c660ccc170982f09a6044450a808d17ea1e2c2f08167068d02feb4980e6817b02dc5f7808117ca61fc5fd8539017e0c243c88bb5172650dc46388a9071202f205fcba1029e02045f2987f17f614e40b5898b13120c1c6698c030d9e5a4c5da98470f62042c0b280bf01c6070c1be843e816f02dcc3f80b7274607dc08980810082034c170982f0c0255bcb9a86f10e224cdc169876f01a1034e0c780b727462ed40698c0301022f942a283332aee21444028189033b02445e8418f816e4e8c5da80d3180602045f280e30c020bec6a18b9281a702dc0fb8bd1012205ac0e993a320ce039cc2340b781a6300cb49808117ca2fec29c816b0006357405b982f01ce0d2a05bc0d31806000c5fd9693176a02045f28539286e23149c488c3110e20dc3d8816b031e4d0c5d098470516053c77b827b04420c6c9b78289153e02dc05f877704761f4ca41843b17b9039e496828881a72fec38788cf10a6034c17083032aee2ed2069cbfb131207744c58cd3174202045f2970b1726034c23d88bf00825b0caf1982e81a71c3c46188b1301e2fd405cd5e30369020604082e1034a02e4af18a528103069405c8a5303ea06ac5fd80d31806067438788c7121220bc04080411316262466980ff06062e842fe838d17de2e4c77a80e729b902e60d58bfb01a6300c0ce870f118e24243fc81a5010201043d2898b1312334c5d0838d17261b6c68f82ed0172066438341a5833a02040698c0303562fec5da81a510ee21220d2c19d01a6300c5da81ab17f6)))) (q (q (ReplayFast.packedGroup 6 0xcec9ff81c9017604f203cc077049601e450b81fc80f301dc12d8259048e092411d894100c216a415f86c516d6355413981cd015e27f40a48dbd1aa62264071807d1fe205cc114822d226901de030809d0022020c13080b700ee26a4b0a80c080ef018404180b7013a004413081770c0e028ca4189410b5a1b14165806900f2037cb9582a105361dc4615864509de1e143b085ef00ee2a0c0aa80ef02e902de136899f016307340a4409d857e0532041c2b9002e035c130801118b901de2ba85ee80eb0a041428cfc80cf0cec013816913461274256406584f22962030c06b00121a34304801508d2000202fc04b0c7203dc341404780162ea2022c06b003d008601090da80730b0406780d1079a4f543328dcd037e02da01bc985010500d64d7801900bd00c616c8dac8037019400d98ed0096000c08188e12bc600c43cc81cb006a07dc01b861303624c9c13e8015032a001403a818d05ce03c45b9809d0eea000201bd8ed03f900c600195e300361194c45801500620054030988b31da01bc001802f2f920d3c56b96f102f258acc6e4031854624fa00dc01b145602c200dc0ff0572005409d95e3026e03ec00b803931da0df415682d701e6622c02380611592072c01b8067008a002403b801b14ee0984c6c8abd1bba1c540b385630061019e037871d00ce5f24c6e8c9900820b8c6cc817f02ce081c35b927b0ac601dc144408d85f601cc1ae4077ae4e00f2035c009101e0b040ad803d01a2000c12c80a3058a1114046816300d23154c4180e101ba03e41b7962b012e21a4438807700d65c9cb0f8e0e811b0344004815901ba03e41b780e1011a0002070c0d1022e000c07e80a081bb03440b180010196002406e800302b205840af8131007a1194081886904b205946f540dd8006056c06e8009310605b407082592b3103860ad80d102c603740b680950012203cc41818100d203840fe89c701422af42ee82a48303034406e80090cce3ba470584f082db58ac03080a081bb034410080d10c0a1824004988302c600040658a2b0006045c12c816d00d206046f580dd1b1e0a6c14f82a112263264146805b2ed1060600180d1022e058c065807b012e04c43f8803c82db034403c811682c30344b01816300062ad40b041658012620c1948a2b1931058e00b815a82c3057c098415b81a2045e001811682630514bd48d14822f0284100802f00120b540b0815b04c204c4b28829f022e2684c46931a82c300f4004821313da016c709415b80d2056600480033106057c15c8261058200bc01e82af05aa040c1939650828f0f5c00a412d97d609c2004c00901a104a61db83d10029048618380e986fe03a40a283cf139103a61bf8121079e28eca35406d8032278a00ac00300da2ad4001806d0b1603a40948147003200542ee812c828f162c03680e9028e319c0024147913601b6690806d02b209fc5ba9521028e4e8c238831905f24f743bc823b1735051e4a08c3f00da056402087a9171629249d18caf020e2efc238836b3142038c463882f1212051a0acc28500db05644ee89df199a2f0403695211942056ca4180ed1aa2000c9da93dd1a964b9ca7b8b2882b705646668bc100da5484650823b0006277c4ee93b52afe4f746a58d5116520cc477e4159869a34820aac1c121c504e690a91eb081647da09ac23319c104ae2fa85f9008104a630f8004824321ec38e410d8cfa009a085d7a9028a16ba07cd261005e000c6318233005e405a05cc2db18e6191ca878c52814700f4051876f007a2384051c26d16465cd4a3f40878dae55c49d6403b83ca041cbfc80f8805f00f4b01800300761c74a35802f06fe0f2c008805b0d1a378c3c783350102334411184bf010e0444a0980a2805f00f41bf807d0006238408195e30076580c38e825b0d1a0f2c02d878f005e51ac0519593021a042a017c05b0006238408180732bc60a8cb018d59282600bc0fb8111049209340ec80b8807700eca35410d9af2365205cc06f193100ee05c8de30f361b2c15780032c0604843c5878d021a39f40b08acd0b66179401d95f9048e04e2090c4d500060484081803c82430f9c086c6d30546580c08686d1024222642b583130d110486b0180d10f8d043626783388217111c2248b6911ba02b4365979481635a4c085806100762b242ee828913ae02c4be8410b80c200ec2ee86cf0d925a4c309806f12366262084c0dd00f65d1206cc39915d9024e2ec8997282a4f940018093283900c639a84ab01b200c204dc09b026a2aea04dc09b004e04ac9d18cf28137009c0958cf300a2047c04d810d1b92042c6e38121169e370409486b302d9026e0868dc90216371c0138121169e282c63e8135157604ac67982f9071a32b4198814f0e4e026c6da934305160c7c41e937112aa4ed46e0409b829e0cfc17a80510f42077436c8109296659e457992f7063a1fdc2fd85ed0be61ad404d809f106e0adc435861d064104d661f85ee821b0434b4985ee821b042c0138abb025633cc0868c7d026a009c0958cf31b8e5c049d18dc0821b0be4086412182aa048455d415586b633cc09580268243048421b8cf282532aec6e38a0b141a37046698955195a231c1c687f918fa347c17681290516061a09ad3a303e504ae17782ba821b0434090c34d0bdd0436abf8cf2821725042f740f78bce) (q (ReplayFast.packedGroup 6 0x19cc3bc806f0676051453a81ad00021d2431c887724190116016804504b200640168021002e037c26e4045802e01a2016c02d00421b2c12c8e1d165a0062016c0210d961b441578259002e00645968b2302ae0734092402184b2097c00b8021008a033404a946b055e000400c800d056a520c05b8da918a61b549c1869f01622b3425f93ff005a013c1878874808b008412c825f012e21a40228053004200644f0961480a70214a3582af1cfa014c9d1856900da018a029c08511310116434800128d6097c6f54031810a21da010c085001a0064022803104b2005c00186730ef202842d7806f006a0394010911c808b0214018825904be005c0068019000630fc03480b70ce604b4bf3866f13520b2c14d889927fe027201ac035010a0a141408b1a806b02142614031810a005c018838f274651ac2f783572fba01a2018c085006a10dca358031002e2b2c2f74035810a51ac12c803528d600c400b8053008a000c0428acb2f522b02029d46b137500c6042825904be005c00c800d2906028c05280a900a601c402c946b0002066c0018031027101c612f825901460064054808528d6000404b886904a601c46f540a984b2097c06697d11c3a30aa052c08504b20064a4182de8147006400187788143021404d80190ef2236a00fc085003d024e6cc93811bb102360a78c96801300240a2403188ae00c202ec11900b9021600180d102be0062036d4830031004e0098011026641b4036909d2106103ca37909880db41b41ff806d28de4b3a036c41328de4a82009c0030013006c07f81f7137e61fc02c8013057a03cc6cd95ff274652546ac80ab0f0a319c0008109001208940fb801b137e01b400c4037a92a1e140d981f71a6e05040568036809b1e8436c8305009a13d4c6188a50cee1c0a041c3071e2900a604f80288027004cc8381f7137d007636787b3010a1f94041801c810b000c549401d912e000c00e402b88da00aa03ec07d0035020e008887e80d701ac1444079802625b203bc0fb164d01be00685fe80130024b35406585d608aa030c46b068500ce198803280570774015402988aa00a2029c00d09d901363d0804c809f03ec134403f8c722a1a01dc4a313ee01a201cc00d002200540a5856b01e900d600c9483001a005430983a908a10066001801904f209fc01380090d1a006413d827904fe009c55a800d007600e401a8baa8077006c278402385ea001200cc0230196000c00c803b0502008c01f801b0142008a01fc03900de305a01dc02300121a3400c828100764e8c011804f00a6179c990803f00320a0401d93a3001a063417a8061010a1e84b3c956f0cb5018604982b50009014e00c828100764e8c011805314563092029c03b27460064140805300ca08f401f800d031a1e84b3c811d0cb5014e01d9727004500fe00c828100764e8c011803f009f5c9c52c403f803200340c68281180e0bac08f81e08077008c065827c8047006414493a3188a0a249d1800d04ce0064011828514ba014401d8197181611842718c37007e08f201dc019051200ec011803d00320a1452e80511fe20a2417c838d27ba303c1988aee80770c645a64023987e0a2200cc06116fe003402080190196009c23b8c3f18b25ae44618837000e2d7417c8319071a0d549ee83531b8a0d243c18ad1037a1c9c0a783312a920c7a003d6b9118e242441787ab05da041cb76800703320daa00cc06116fe0a2401184730031008e03b8bd716e625bc0308b7f03d60034020807904ae002c0c188c70ff220bc48480531482163c027803b121e1f5c0118b6e80a701dc5eb8b7300c22dfc006804103d6014c12b8183119e214c144803900f22b440f780fb011a2dbc1738a012d860cbc0528b7102e2514c149807f0421014e03c8ad100ee2f5c144800916e601845bf81eb001a010400a95d3118e233c454882f10a6020cc44805303de03ec0468b6f05ce2804b61832f014a2dc4054819129f21f5a029cb73008229042c780532e2a54045b7832f2ec22dc2041c07717ae2dcc0308b7f001a0104ae988c712121fe403c8ad10512179c4a78b6f011a29042c795010d7e0cbc3eb802380462dc203cc07717ae2dcc4b7806116fe25ac4b4800d008253dc6e58b7105c2163c1738a15052e1e2c193810f277501de515828880df11840354061a7460a2400484c716f200d6035845700010066230801500722de2006c061001a2504144400d8006018400c86e700f21b144d48105006a028c03b82ab128200342d78a93007a53c44d38899017e3fea00cc0a300f21b144d486d1128201dc5498019001a00f435980612606035c05a956700de267c54b83590f3e1ef4229823b015e020c39e810a80330304006803d00ee02ec1b78019019d035eb5f871f1a2e092c4e64019802201dcb5f80a300321ef4547881d0b0d0066006894101d601e436880610bde01dc549833b0b5e5afc01e86b3000a04d401387a32dbe049c26080190619033e03b800d007a02ec4768078818301e403b889d062e28b205dc3bb028d028e03b93ce813b4904268810d2485003600694832ace01e465b824b042e28b2041c8990676009c0b489a3260212b2006c0772d7e020c0068cf70242255c139408380ee03a4094407980ee1c7200cc2c90032251203bc061128201dc12c825b00f217640d78241025e) (ReplayFast.packedGroup 6 0x4e2378000801f01bc00a8009001e00a414280a0801f02c40148787070611cc02a970d118e21bc1e3836f076d002600780130096005c0018008802f004c0078029002e014453c401780aa00a2009c00d001e004c05880d30051004e00780b101c2409a007c00f0001004601f80a301d2026c35b8042801f003c02c800d004600c415d400f801a003c01080290022008c0098397015200fc0568071014602440ee87a1013e031c0a883df116a22dc45d89090fce220c4468807018610b421d95f5046608dc3bd87490e090046006800f0d4a005c008802d003207dc024844b022200dc676813e805b00a4016846f2116024458a8b1d031628d2016c029009e02a40288091007a3eb2008c0170042003c008856728d61942009c46f014d003e009800f00de02f499b8497093208bc00c4013801e004c016850531c500b69e487832929004e0078113003605040099440801f003c011c2850051003e00780230a96638a011c021007e008c05485470122077404d806f0f421adc019809d2c320062007c00d00460084007854b0059010e0148031009e00fc022805107a900b60378029005a00c402780a9007e01442a38005171e4092016c02900ea062c065400f80de00a4142800f013600c402780a9007e332c022402380de050c2a78059004200440148003004629fc545802d0a824b3a014c02700ba010c5d980211772011c014804d17622ea431c854f00224b3a026c001004e010c5d98021177218e4014804700ba00440268bad0ab24b3a026c043176600a402c8a4700422ee402e806f004e1adc0268265175e1a945d5402980862ecc0108bb9004e2b5c5d48099312a2e64123961917621c940148bab0896012414b80d48087011c0338ad7019a000402f806b004e09fc039804316e5017e0138bb900be01a2035c06b1762009c9d688c3110e2ea411c827f1756112c5b9406b977201ac00080739772019c56b802708ee07ac037863904fe2dccb0c8b990e4e04046db81a080d7017c013806980722ea431c911e80bf019c56b8027275a232447888c3110e11dc02e806f0f5201a45238073070601ac5d5809f0cae021c1ee807b1772000411c8bb102ba017c1d3807680f7009cb878ba904722ec2039c027275a230c4438f61175601ae071806715ae01a452381ef282e009c02e827f16e602cc4ca807f018901a60378073177201a401393ad118e22a401c805d175201ac31c95e5175e0e54947407380ce033456b406b87062ea403480e300ce2b5c01393ad118a220423b8bb90c7209fc5b98d2f07ba10b4214808906de35340d18039059e14142418bac80d3019c56b8027275a230c443847703d601bc3d48bab0cae021c1ee8ba9047201ac5d896192e1e2e645dc82b70e4e18e40be96a080cf00040b5802708ee1aec00b908a80bb01bc37a80e1004e2e9c23a80b12565015e37a8056805f53cc46288ef2712230c41b853f0e4e0cc4aed824303324f2a00dc02f0035015e2fd8084804300e4000990b0aae008402b946b00b9015e3db87670e5a139c77188128043642c273802100ae017600b906c80af642c2ab946a805f019c15a8005002e019c15a802f00220ebc04186f5011e0ae4040805701ca4d0c02e811f00e6040c16e810f283e1e5408894c918da24ac10b812f03ee323403e8b17011601ec05c950f0952124c0558b0521c6241403440ab81560bc406d817b259a17dc05440ab804e05ec256407b80f6131202ed40900b9015e03382b500ae00f2047c2af00cd020e6f1806e80db01b417480aa80fb0fcc7504069a35a0dd490f406780fa01a40178003010200f404183570032015cb9a80670b29020e0348de301ad01f603e80b480d302d403e8069007a00bc60a84dd09be02d402d8b1716260754128824905ba044438889f5011e06ec04181d11a82154405740b5802e004413040a788ae02b2033c7fb164500d6170814501e6038cba093bb002230fc12280170572024c11d801900de00d420a80a704aa02ec0ee97d103ee0a140334093802e098202bcc3f00de00645f58011001a016c05a812304d626546de823b048e00d4a0980d9082a559c00280bb12a2015c142809313c25f4206cc05b187e631c002806f00225b0405d40b5816a092425f40c9804e11dc57040839476007c04140858256009a03dc0cd10d21b2401080cd0a0a154427b807b0ec61b3c15c82af010a037414a83ef05fe03242ef80d8810b51ac930908b055e000c0429111058e4abc8dd9201096638045a882eb15b90216a35829124c1008603d802080873b8c021407b810a1534771855b0ec601ec1c940858a9a1d8c4334075810a01d2033c08500cd026e042809a804f021401340e9810a07e2072c08502290386042816e81bf0214beb40dd810a0b7a06bc0850bdd034604289e8819f021443c406f810a01ba065c0850b5d030604287c4817f0214bd040bb810a1a5205bc085283902c60428612815f02143e340ad810a33aa055c085159d02a60428b1a814b021462f40a3810a3442050c0851a1502760428c9a812b02145344071810a3412036c085190d018e04289d280a702144ea404f810a2a1a022c08519f900fe0428d1280430334c114017802e033470e8019002e008412c8c2b13625f9a016c085007e2a2a00bc08504b2097c00b802d00320034022802f0006))) (q (ReplayFast.packedGroup 4 0x7ac23b80cb003200945179521148a00bc0768a56804b0d6c0654023aa420062010d3a30195005e3d2872702fa0ada009c02700da0bd4175809480230a04007c287004d00260068023014600240508013001e0114008801700520084b8688c7105e07ac012402180365d02007c00f0022005c00480a3017e028400981130006001459e80bb01521bc4bef9545142a02b4046809f2a8a55bc99b8071070611ec562852704ee230a00bc0a3006200a2008c009014602fc0508013001e00a404d801701520044010803f005a00c606782ba805b14dc07d80e70226012c02d82050189008600b80cd0151004600b80a9019a028c02286d9002e02a404d8009014207ac01f8011269203ec0f782e1293602ea00bc09b0012028c05f805300c6028400980290042005c022802d017600c401f94f702a602745088070806300a400780130012028405180bf0136008400b802d017600c4b9a82e1008a1b6429c81eb0072006411a809300f23f0c12486b31b7a0c5401d801b050500c6119802d808a026c010970d118e20bc0f58005004b0bec03280a48043033caa9804e802f003c00980090142028cb8688c3110e014c031942f02260aec17080bb11ea5c2c08d97df2ade4cdc04e80ad070653dc04f8439007e0f7401283228027002400980df0141) (q (ReplayFast.packedGroup 3 0x5e097801880231de400c400f95220062005c0110011001e02b806e8003003c00080390032024c17c812f15210006006802b00420104011801d000200a40f18027004a0c3c068800712722e1c5c688c3001618e40308679002d00ae014800f00020d6c570401d803a00aa000c01d000200ae0148bff0072003c010802708ee00644a08093000601045488007025e2e5a011c023001d000600080270c72003c01480d100320264048800b02d600e4a908b9f29e62314015888106de10b404983dd0492025c8364029a746003e0078008803b03b40048021003a010417982ba804b2b84064800715a50086013802114a2) (ReplayFast.packedGroup 2 0x160054001800d000e30fc00780110002005c0098004800f003400580b10012001c920834f0009002e005801f003200040058003001a02dc54e40198006002c00680b7018233a401a80048017000c0058c3f0002006c00c4013850a004a00cc1350009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37000 : (runProg 6 (evenMask 217) (s37000,get4 s37000 0) p37000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h44 h72 h82 h86 h88 h90 h94 h102 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z6842,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4644,(R Z7671 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1925,(R Z5310 u84 84),Z1925,Z1925⟩,⟨Z2671,Z5939,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z3672,(R Z7009 u104 104),(R u65 Z237 65)⟩,⟨(R u24 (R u8 Z1199 8) 24),Z5006,Z7768,(R u24 (R u8 Z1199 8) 24)⟩,⟨Z2096,Z5639,Z2096,Z2096⟩,⟨(R u24 Z2878 24),Z6156,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u90 Z504 90),Z3849,(R (R Z7147 u44 44) u108 108),(R u90 Z504 90)⟩,⟨Z1430,(R Z5129 u102 102),Z1430,Z1430⟩,⟨Z2318,Z5742,Z2318,Z2318⟩,⟨Z3089,(R (R Z6508 u94 94) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z692,(R Z4232 u84 84),(R Z7446 u104 104),Z692⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z5219 u84 84),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R Z2476 u44 44),(R Z5812 u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3248 127),(R (R Z6679 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,Z6872,(R u1 Z36 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z4708,(R Z7693 u94 94),(R (R Z966 u81 81) u84 84)⟩,⟨Z1941,Z5461,Z1941,Z1941⟩,⟨(R u113 Z2727 113),(R (R Z6010 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3708,Z7032,(R u15 Z314 15)⟩,⟨(R u90 Z1271 90),(R Z5024 u102 102),(R (R Z7808 u44 44) u108 108),(R u90 Z1271 90)⟩,⟨Z2131,Z5669,Z2131,Z2131⟩,⟨(R u113 Z2943 113),Z6302,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z567,Z3879,(R (R Z7166 u44 44) u108 108),Z567⟩,⟨Z1471,Z5149,Z1471,Z1471⟩,⟨Z2349,(R Z5758 u102 102),Z2349,Z2349⟩,⟨(R Z3123 u108 108),Z6548,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z721 u94 94),Z4344,(R Z7567 u94 94),(R Z721 u94 94)⟩,⟨Z1808,(R Z5255 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2518 49),Z5830,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z6719,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,Z6899,(R u65 Z127 65)⟩,⟨(R Z1045 u22 22),(R Z4922 u84 84),(R (R (R Z7724 u44 44) u94 94) u108 108),(R Z1045 u22 22)⟩,⟨Z2016,Z5499,Z2016,Z2016⟩,⟨(R Z2777 u22 22),(R (R Z6082 u44 44) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3756,Z7078,(R u24 (R u8 Z372 8) 24)⟩,⟨Z1344,Z5042,(R (R Z7833 u44 44) u108 108),Z1344⟩,⟨(R Z2162 u44 44),(R Z5708 u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2992,Z6410,Z2992,Z2992⟩⟩,⟨⟨(R Z613 u108 108),Z4093,(R Z7343 u94 94),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5168,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2365,Z5778,Z2365,Z2365⟩,⟨Z3182,Z6590,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z745 79),Z4504,(R (R Z7626 u44 44) u108 108),(R u79 Z745 79)⟩,⟨Z1834,(R Z5274 u84 84),Z1834,Z1834⟩,⟨Z2594,Z5847,Z2594,Z2594⟩,⟨(R u127 Z3298 127),Z6744,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),Z3641,(R Z6982 u94 94),(R (R (R Z190 u66 66) u72 72) u84 84)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),Z4980,(R (R (R Z7749 u44 44) u104 104) u108 108),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R u8 Z2039 8),Z5606,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u127 Z2834 127),(R Z6126 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3799,(R (R Z7121 u94 94) u104 104),Z455⟩,⟨Z1394,(R Z5069 u84 84),Z1394,Z1394⟩,⟨(R Z2210 u44 44),(R Z5724 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3045 127),Z6458,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4176,(R (R Z7383 u44 44) u108 108),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5185,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2396 u102 102),(R Z5796 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3217,(R Z6632 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z762 15),(R Z4592 u102 102),Z7646,(R u15 Z762 15)⟩,⟨Z1879,(R Z5293 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2635 113),Z5864,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,Z6817,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z6846,(R u1 Z8 1)⟩,⟨Z926,Z4660,(R (R Z7679 u44 44) u108 108),Z926⟩,⟨Z1929,Z5436,Z1929,Z1929⟩,⟨Z2690,Z5960,Z2690,Z2690⟩⟩,⟨⟨Z247,Z3682,(R Z7016 u104 104),Z247⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5010,(R (R Z7782 u44 44) u108 108),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2109,Z5651,Z2109,Z2109⟩,⟨(R Z2906 u104 104),Z6164,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3860,(R Z7152 u104 104),(R u15 Z519 15)⟩,⟨Z1439,Z5136,Z1439,Z1439⟩,⟨Z2329,Z5746,Z2329,Z2329⟩,⟨(R Z3096 u44 44),(R (R (R Z6516 u44 44) u94 94) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z696,(R Z4241 u84 84),(R (R Z7456 u44 44) u108 108),Z696⟩,⟨Z1774,(R Z5236 u84 84),Z1774,Z1774⟩,⟨Z2496,(R Z5816 u102 102),Z2496,Z2496⟩,⟨(R u127 Z3252 127),(R (R Z6684 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R (R Z6876 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u24 Z976 24),Z4724,(R (R (R Z7700 u44 44) u94 94) u108 108),(R u24 Z976 24)⟩,⟨Z1945,Z5470,Z1945,Z1945⟩,⟨(R u113 Z2738 113),Z6026,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3719,Z7058,(R u15 Z320 15)⟩,⟨(R u90 Z1317 90),(R Z5028 u102 102),Z7816,(R u90 Z1317 90)⟩,⟨Z2136,(R Z5679 u102 102),Z2136,Z2136⟩,⟨(R u113 Z2953 113),Z6320,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z586,Z3883,Z7171,Z586⟩,⟨(R Z1497 u94 94),Z5154,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2353,Z5763,Z2353,Z2353⟩,⟨(R u63 Z3140 63),Z6555,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4436 u102 102),(R Z7579 u94 94),(R u15 Z727 15)⟩,⟨Z1814,(R (R Z5259 u84 84) u102 102),Z1814,Z1814⟩,⟨(R u113 Z2531 113),Z5834,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R Z6724 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z139,Z3613,(R (R Z6927 u44 44) u108 108),Z139⟩,⟨(R u86 Z1052 86),(R Z4927 u84 84),(R Z7729 u94 94),(R u86 Z1052 86)⟩,⟨(R Z2025 u104 104),Z5506,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u86 Z2783 86),Z6091,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u1 Z411 1),Z3761,Z7098,(R u1 Z411 1)⟩,⟨Z1363,Z5047,Z7839,Z1363⟩,⟨Z2170,Z5712,Z2170,Z2170⟩,⟨(R u90 Z2998 90),Z6420,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z617 u108 108),Z4104,Z7354,(R Z617 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5172,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2369,Z5782,Z2369,Z2369⟩,⟨Z3195,Z6607,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z749 79),Z4524,(R Z7633 u94 94),(R u79 Z749 79)⟩,⟨Z1847,(R (R Z5278 u84 84) u102 102),Z1847,Z1847⟩,⟨(R u49 Z2598 49),Z5851,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,(R Z6782 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3647,(R Z6988 u94 94),(R u1 Z195 1)⟩,⟨Z1167,Z4988,(R Z7753 u104 104),Z1167⟩,⟨(R u8 Z2043 8),(R Z5617 u102 102),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u127 Z2846 127),Z6132,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3814,(R Z7127 u94 94),(R Z482 u26 26)⟩,⟨Z1402,Z5090,Z1402,Z1402⟩,⟨Z2230,Z5728,Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R (R Z6474 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,(R Z4193 u84 84),(R (R Z7391 u44 44) u108 108),Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5190,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2400 u102 102),(R Z5800 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3226 u94 94),(R Z6640 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R Z4608 u102 102),Z7650,(R u15 (R u8 Z766 8) 15)⟩,⟨Z1894,(R Z5297 u84 84),Z1894,Z1894⟩,⟨Z2652,Z5868,Z2652,Z2652⟩,⟨Z3397,(R Z6829 u94 94),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z6853,(R u1 Z18 1)⟩,⟨Z940,Z4668,Z7684,Z940⟩,⟨Z1933,Z5453,Z1933,Z1933⟩,⟨(R (R Z2697 u84 84) u114 114),(R Z5985 u94 94),(R (R Z2697 u84 84) u114 114),(R (R Z2697 u84 84) u114 114)⟩⟩,⟨⟨(R u8 Z262 8),Z3689,(R Z7020 u104 104),(R u8 Z262 8)⟩,⟨(R Z1256 u26 26),Z5014,(R (R Z7790 u44 44) u108 108),(R Z1256 u26 26)⟩,⟨Z2115,Z5655,Z2115,Z2115⟩,⟨(R (R Z2910 u88 88) u104 104),Z6256,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z544 79),Z3866,(R Z7156 u104 104),(R u79 Z544 79)⟩,⟨Z1453,Z5140,Z1453,Z1453⟩,⟨Z2339,Z5750,Z2339,Z2339⟩,⟨Z3110,(R Z6527 u94 94),Z3110,Z3110⟩⟩,⟨⟨Z706,(R Z4247 u84 84),(R Z7471 u104 104),Z706⟩,⟨Z1788,(R Z5243 u84 84),Z1788,Z1788⟩,⟨(R Z2504 u104 104),Z5820,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3256 127),Z6695,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z6883,(R u1 Z92 1)⟩,⟨Z980,Z4908,(R (R (R (R Z7713 u44 44) u94 94) u104 104) u108 108),Z980⟩,⟨Z1977,Z5481,Z1977,Z1977⟩,⟨(R u113 Z2745 113),(R Z6060 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3733,Z7066,(R u79 Z344 79)⟩,⟨(R u90 Z1324 90),Z5032,(R (R (R Z7823 u44 44) u104 104) u108 108),(R u90 Z1324 90)⟩,⟨Z2144,Z5693,Z2144,Z2144⟩,⟨Z2961,(R (R Z6332 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z593,Z3946,(R Z7325 u104 104),Z593⟩,⟨Z1510,(R Z5159 u102 102),Z1510,Z1510⟩,⟨Z2357,Z5768,Z2357,Z2357⟩,⟨(R u127 Z3154 127),Z6563,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4460,(R (R Z7592 u44 44) u108 108),(R u15 Z733 15)⟩,⟨Z1819,(R Z5263 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2537 113),Z5838,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),Z6728,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3618,(R (R Z6966 u44 44) u108 108),(R u8 Z158 8)⟩,⟨(R u86 Z1059 86),(R Z4933 u84 84),(R Z7734 u104 104),(R u86 Z1059 86)⟩,⟨Z2031,Z5595,Z2031,Z2031⟩,⟨Z2806,Z6100,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3765,(R (R Z7102 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1375,(R Z5058 u84 84),(R (R Z7845 u44 44) u108 108),Z1375⟩,⟨Z2180,Z5716,Z2180,Z2180⟩,⟨(R u90 Z3007 90),(R (R Z6431 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4124 u84 84),Z7360,(R u15 Z622 15)⟩,⟨Z1629,Z5176,Z1629,Z1629⟩,⟨Z2380,Z5787,Z2380,Z2380⟩,⟨Z3199,(R (R Z6612 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z753 79),Z4540,(R Z7637 u94 94),(R u79 Z753 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5282 u84 84) u102 102),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2610 49),Z5856,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,Z6789,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3656,Z6995,(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),Z4992,(R (R Z7759 u44 44) u108 108),(R Z1179 u88 88)⟩,⟨Z2047,(R Z5623 u102 102),Z2047,Z2047⟩,⟨(R u127 Z2852 127),Z6140,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z486,Z3829,Z7131,Z486⟩,⟨Z1412,Z5101,Z1412,Z1412⟩,⟨(R Z2238 u108 108),Z5732,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),Z6482,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z681,(R Z4208 u84 84),Z7421,Z681⟩,⟨Z1723,(R Z5210 u84 84),Z1723,Z1723⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5804 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z6656 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4613 u102 102),(R (R Z7662 u44 44) u108 108),(R u79 Z787 79)⟩,⟨Z1912,(R Z5302 u84 84),Z1912,Z1912⟩,⟨Z2661,Z5872,Z2661,Z2661⟩,⟨Z3417,(R (R (R Z6834 u44 44) u94 94) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,(R Z6865 u104 104),(R u65 Z28 65)⟩,⟨Z962,Z4684,(R Z7689 u94 94),Z962⟩,⟨Z1937,Z5457,Z1937,Z1937⟩,⟨(R u49 Z2706 49),Z5991,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3701,(R (R Z7027 u44 44) u108 108),Z300⟩,⟨(R u90 Z1264 90),Z5020,(R Z7799 u104 104),(R u90 Z1264 90)⟩,⟨Z2122,Z5659,Z2122,Z2122⟩,⟨(R u49 Z2921 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3875,Z7162,(R u79 Z555 79)⟩,⟨Z1465,Z5144,Z1465,Z1465⟩,⟨Z2344,(R Z5754 u102 102),Z2344,Z2344⟩,⟨Z3119,Z6536,Z3119,Z3119⟩⟩,⟨⟨Z715,Z4324,(R (R Z7481 u44 44) u108 108),Z715⟩,⟨Z1798,(R Z5247 u84 84),Z1798,Z1798⟩,⟨(R u49 Z2511 49),Z5826,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z6703,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,Z6893,(R u65 Z116 65)⟩,⟨Z990,(R Z4912 u102 102),(R (R Z7717 u94 94) u104 104),Z990⟩,⟨Z1999,Z5490,Z1999,Z1999⟩,⟨Z2767,Z6071,Z2767,Z2767⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3739,Z7074,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5038,(R Z7828 u104 104),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2154,Z5701,Z2154,Z2154⟩,⟨(R Z2987 u26 26),Z6346,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z603,Z4076,(R Z7336 u104 104),Z603⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5163 u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2361,Z5773,Z2361,Z2361⟩,⟨(R u127 Z3165 127),Z6580,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4484,(R Z7615 u104 104),(R u15 Z741 15)⟩,⟨Z1825,(R Z5267 u84 84),Z1825,Z1825⟩,⟨(R u49 Z2544 49),Z5842,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3294 127),Z6738,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z165,Z3633,(R (R Z6977 u44 44) u108 108),Z165⟩,⟨(R u86 (R u82 Z1108 82) 86),Z4955,(R Z7741 u104 104),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2035,Z5601,Z2035,Z2035⟩,⟨(R u63 Z2820 63),Z6112,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,Z7112,(R u65 Z441 65)⟩,⟨Z1389,(R Z5063 u84 84),Z7850,Z1389⟩,⟨(R Z2184 u108 108),(R Z5720 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3024 63),Z6446,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4156 u102 102),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u79 Z646 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5180,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2387,(R Z5792 u102 102),Z2387,Z2387⟩,⟨Z3209,Z6622,Z3209,Z3209⟩⟩,⟨⟨Z758,Z4548,(R Z7641 u94 94),Z758⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5287 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2624 113),Z5860,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3355,Z6808,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3665,Z6999,(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1188 8) 24),Z5002,Z7764,(R u24 (R u8 Z1188 8) 24)⟩,⟨Z2051,Z5628,Z2051,Z2051⟩,⟨(R u24 Z2866 24),(R (R Z6151 u44 44) u108 108),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u90 Z495 90),Z3843,Z7136,(R u90 Z495 90)⟩,⟨(R u90 Z1421 90),Z5124,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2300,Z5738,Z2300,Z2300⟩,⟨Z3075,(R Z6494 u94 94),Z3075,Z3075⟩⟩,⟨⟨Z688,(R (R Z4220 u84 84) u102 102),Z7431,Z688⟩,⟨Z1736,(R Z5214 u84 84),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5808 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z6675 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4624,(R Z7667 u104 104),(R u79 Z794 79)⟩,⟨(R Z1919 u102 102),(R Z5306 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2666,(R Z5911 u94 94),Z2666,Z2666⟩,⟨Z3434,(R Z6838 u94 94),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R (R Z6843 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z917,Z4648,(R (R Z7673 u44 44) u108 108),Z917⟩,⟨Z1926,(R Z5311 u84 84),Z1926,Z1926⟩,⟨Z2678,Z5943,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3675,(R (R Z7011 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u24 Z1200 24),Z5007,(R (R Z7771 u44 44) u108 108),(R u24 Z1200 24)⟩,⟨Z2104,Z5643,Z2104,Z2104⟩,⟨Z2880,Z6158,Z2880,Z2880⟩⟩,⟨⟨(R Z507 u66 66),Z3854,Z7148,(R Z507 u66 66)⟩,⟨(R u90 Z1432 90),Z5131,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2319,Z5743,Z2319,Z2319⟩,⟨(R Z3092 u44 44),(R Z6512 u94 94),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z693,(R Z4236 u84 84),(R (R Z7448 u44 44) u108 108),Z693⟩,⟨Z1765,(R Z5220 u84 84),Z1765,Z1765⟩,⟨(R Z2477 u44 44),(R Z5813 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),(R (R Z6680 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,Z6873,(R u1 Z37 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z4712,(R Z7695 u94 94),(R (R Z967 u81 81) u84 84)⟩,⟨Z1942,Z5462,Z1942,Z1942⟩,⟨(R u113 Z2731 113),(R (R Z6011 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3710,Z7034,(R u15 Z315 15)⟩,⟨Z1277,(R Z5025 u102 102),(R (R Z7809 u44 44) u108 108),Z1277⟩,⟨Z2133,Z5671,Z2133,Z2133⟩,⟨(R u113 Z2946 113),Z6304,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z568,Z3880,Z7168,Z568⟩,⟨(R Z1494 u94 94),Z5150,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2350,(R Z5759 u102 102),Z2350,Z2350⟩,⟨Z3124,(R (R Z6550 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z722 u94 94),Z4368,(R Z7571 u104 104),(R Z722 u94 94)⟩,⟨Z1809,(R Z5256 u84 84),Z1809,Z1809⟩,⟨(R u49 Z2519 49),Z5831,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3266 63),(R Z6720 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3601,Z6900,(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),(R Z4924 u84 84),(R (R (R Z7725 u44 44) u94 94) u108 108),(R Z1046 u22 22)⟩,⟨Z2019,Z5502,Z2019,Z2019⟩,⟨(R Z2778 u22 22),(R (R Z6083 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u8 Z375 8),Z3758,Z7079,(R u8 Z375 8)⟩,⟨Z1345,Z5043,(R (R Z7834 u44 44) u108 108),Z1345⟩,⟨Z2167,Z5709,Z2167,Z2167⟩,⟨Z2994,Z6412,Z2994,Z2994⟩⟩,⟨⟨(R Z614 u108 108),Z4095,(R (R Z7346 u94 94) u104 104),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5169,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2366,Z5779,Z2366,Z2366⟩,⟨Z3188,Z6596,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z746 79),Z4512,Z7630,(R u79 Z746 79)⟩,⟨Z1837,(R Z5275 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2595 49),Z5848,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3299 127),Z6745,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3642,(R Z6984 u94 94),(R (R Z191 u66 66) u84 84)⟩,⟨Z1129,Z4984,(R Z7750 u104 104),Z1129⟩,⟨(R u8 Z2040 8),Z5607,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u127 Z2837 127),(R Z6128 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3800,(R (R (R Z7123 u44 44) u94 94) u108 108),Z459⟩,⟨Z1399,(R Z5070 u84 84),Z1399,Z1399⟩,⟨(R Z2212 u44 44),Z5725,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),Z6462,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4180,(R (R Z7388 u44 44) u108 108),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5186,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2397,(R Z5797 u102 102),Z2397,Z2397⟩,⟨Z3220,(R (R (R Z6634 u44 44) u104 104) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 (R u8 Z763 8) 15),(R Z4596 u102 102),(R (R Z7647 u44 44) u108 108),(R u15 (R u8 Z763 8) 15)⟩,⟨Z1886,(R Z5294 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2636 113),Z5865,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R Z6818 u94 94),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,Z6847,(R u1 Z9 1)⟩,⟨Z934,Z4661,(R (R Z7680 u44 44) u108 108),Z934⟩,⟨Z1930,Z5440,Z1930,Z1930⟩,⟨(R Z2694 u114 114),Z5970,(R Z2694 u114 114),(R Z2694 u114 114)⟩⟩,⟨⟨(R u8 Z251 8),Z3683,(R (R (R Z7017 u44 44) u104 104) u108 108),(R u8 Z251 8)⟩,⟨Z1235,Z5011,(R (R Z7787 u44 44) u108 108),Z1235⟩,⟨Z2110,Z5652,Z2110,Z2110⟩,⟨(R Z2907 u88 88),Z6168,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,(R (R (R Z7153 u44 44) u104 104) u108 108),(R u15 Z531 15)⟩,⟨(R Z1445 u84 84),Z5137,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2330,Z5747,Z2330,Z2330⟩,⟨Z3099,(R Z6519 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z697,(R Z4243 u84 84),(R (R Z7463 u44 44) u108 108),Z697⟩,⟨Z1783,(R Z5237 u84 84),Z1783,Z1783⟩,⟨(R (R Z2501 u104 104) u108 108),Z5817,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3253 127),(R (R Z6686 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R (R Z6877 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u24 Z977 24),Z4728,(R (R (R Z7707 u44 44) u94 94) u108 108),(R u24 Z977 24)⟩,⟨Z1946,(R Z5473 u102 102),Z1946,Z1946⟩,⟨(R u113 Z2739 113),Z6032,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3721,(R Z7061 u104 104),(R u79 Z340 79)⟩,⟨(R u90 Z1318 90),Z5029,(R (R (R Z7818 u44 44) u104 104) u108 108),(R u90 Z1318 90)⟩,⟨Z2141,Z5683,Z2141,Z2141⟩,⟨(R u113 Z2955 113),Z6328,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3885,Z7172,(R Z588 u44 44)⟩,⟨Z1499,Z5156,Z1499,Z1499⟩,⟨Z2354,Z5764,Z2354,Z2354⟩,⟨(R u127 Z3151 127),Z6558,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4440,(R Z7582 u94 94),(R u15 Z730 15)⟩,⟨Z1815,(R Z5260 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2532 113),Z5835,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),Z6725,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z141,Z3614,Z6930,Z141⟩,⟨(R u86 Z1053 86),(R (R Z4928 u84 84) u102 102),(R Z7730 u94 94),(R u86 Z1053 86)⟩,⟨(R Z2027 u104 104),Z5507,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u86 Z2788 86),Z6095,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3762,Z7099,(R u1 Z414 1)⟩,⟨Z1364,Z5049,Z7841,Z1364⟩,⟨Z2171,Z5713,Z2171,Z2171⟩,⟨(R u90 Z3001 90),(R Z6424 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z618,Z4108,(R Z7355 u104 104),Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5173,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2375,Z5783,Z2375,Z2375⟩,⟨Z3196,Z6608,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z750 79),Z4528,(R Z7634 u94 94),(R u79 Z750 79)⟩,⟨Z1848,(R (R Z5279 u84 84) u102 102),Z1848,Z1848⟩,⟨(R u49 Z2606 49),Z5853,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3318,Z6783,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3649,(R Z6990 u94 94),(R u1 Z200 1)⟩,⟨Z1168,Z4989,(R (R Z7754 u44 44) u108 108),Z1168⟩,⟨Z2044,(R Z5618 u102 102),Z2044,Z2044⟩,⟨(R u127 Z2847 127),Z6136,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3816,Z7128,(R Z483 u26 26)⟩,⟨Z1403,Z5091,Z1403,Z1403⟩,⟨Z2235,Z5729,Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R (R Z6475 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R Z4195 u84 84),Z7395,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5191,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,(R Z5801 u102 102),Z2401,Z2401⟩,⟨(R Z3227 u94 94),(R Z6652 u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),(R Z4609 u102 102),Z7651,(R u15 (R u8 Z767 8) 15)⟩,⟨Z1896,(R Z5298 u84 84),Z1896,Z1896⟩,⟨Z2655,Z5869,Z2655,Z2655⟩,⟨Z3412,(R Z6830 u94 94),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R (R Z6858 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z941,Z4672,Z7685,Z941⟩,⟨Z1934,Z5454,Z1934,Z1934⟩,⟨(R (R Z2699 u84 84) u114 114),(R Z5986 u94 94),(R (R Z2699 u84 84) u114 114),(R (R Z2699 u84 84) u114 114)⟩⟩,⟨⟨(R Z272 u22 22),Z3690,(R Z7021 u104 104),(R Z272 u22 22)⟩,⟨(R Z1259 u26 26),Z5015,Z7793,(R Z1259 u26 26)⟩,⟨Z2116,Z5656,Z2116,Z2116⟩,⟨(R (R Z2911 u88 88) u104 104),Z6264,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z545 79),Z3868,(R Z7157 u104 104),(R u79 Z545 79)⟩,⟨Z1454,Z5141,Z1454,Z1454⟩,⟨Z2341,Z5751,Z2341,Z2341⟩,⟨Z3112,(R Z6528 u94 94),Z3112,Z3112⟩⟩,⟨⟨Z708,(R Z4248 u84 84),(R (R Z7474 u44 44) u108 108),Z708⟩,⟨Z1789,(R Z5244 u84 84),Z1789,Z1789⟩,⟨(R (R Z2505 u104 104) u108 108),Z5823,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3257 127),Z6696,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,Z6886,(R u1 Z100 1)⟩,⟨(R u24 Z987 24),Z4909,(R (R Z7714 u94 94) u104 104),(R u24 Z987 24)⟩,⟨Z1978,Z5483,Z1978,Z1978⟩,⟨Z2750,Z6062,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z346 79),Z3735,Z7067,(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5034,(R (R (R Z7824 u44 44) u104 104) u108 108),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2145,Z5694,Z2145,Z2145⟩,⟨Z2965,Z6336,Z2965,Z2965⟩⟩,⟨⟨Z594,Z4052,(R (R Z7327 u44 44) u108 108),Z594⟩,⟨Z1516,(R Z5160 u102 102),Z1516,Z1516⟩,⟨Z2358,Z5769,Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z6564,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4468,Z7595,(R u15 Z734 15)⟩,⟨Z1821,(R Z5264 u84 84),Z1821,Z1821⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z5839,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u127 Z3291 127),Z6729,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3619,Z6972,(R u8 Z159 8)⟩,⟨Z1063,(R Z4934 u84 84),(R (R Z7736 u44 44) u108 108),Z1063⟩,⟨Z2032,Z5597,Z2032,Z2032⟩,⟨(R u63 Z2808 63),Z6108,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3769,Z7104,(R u65 Z434 65)⟩,⟨Z1376,(R Z5060 u84 84),(R (R Z7846 u44 44) u108 108),Z1376⟩,⟨Z2181,(R Z5717 u102 102),Z2181,Z2181⟩,⟨(R u90 Z3010 90),(R (R Z6432 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z631 15),Z4140,Z7361,(R u15 Z631 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5177,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2381,(R Z5789 u102 102),Z2381,Z2381⟩,⟨Z3200,Z6615,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z754 79),Z4541,(R (R (R Z7638 u44 44) u94 94) u108 108),(R u79 Z754 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5283 u84 84) u102 102),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2621 113),Z5857,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3326,Z6790,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z218,Z3658,(R (R Z6996 u44 44) u108 108),Z218⟩,⟨(R Z1180 u88 88),(R Z4993 u102 102),(R (R Z7760 u44 44) u108 108),(R Z1180 u88 88)⟩,⟨(R u8 Z2048 8),(R Z5624 u102 102),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2855,Z6146,Z2855,Z2855⟩⟩,⟨⟨(R u90 Z488 90),Z3830,(R (R Z7132 u44 44) u108 108),(R u90 Z488 90)⟩,⟨Z1413,Z5115,Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z5735,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,Z6487,Z3068,Z3068⟩⟩,⟨⟨Z682,(R Z4212 u84 84),(R Z7423 u94 94),Z682⟩,⟨Z1733,(R Z5211 u84 84),Z1733,Z1733⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5805 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),Z6663,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4615 u102 102),Z7663,(R u79 Z788 79)⟩,⟨Z1913,(R Z5303 u84 84),Z1913,Z1913⟩,⟨Z2662,Z5883,Z2662,Z2662⟩,⟨Z3418,(R Z6835 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3522,(R Z6866 u104 104),(R u65 Z30 65)⟩,⟨Z963,Z4692,(R (R Z7690 u94 94) u104 104),Z963⟩,⟨Z1938,Z5458,Z1938,Z1938⟩,⟨(R u49 Z2707 49),Z5992,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3703,(R (R Z7028 u44 44) u108 108),(R u15 (R u8 Z305 8) 15)⟩,⟨(R u90 Z1265 90),(R Z5021 u102 102),(R Z7800 u104 104),(R u90 Z1265 90)⟩,⟨Z2125,Z5660,Z2125,Z2125⟩,⟨(R u49 Z2930 49),(R (R Z6276 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3876,(R (R Z7163 u44 44) u108 108),(R u79 Z556 79)⟩,⟨Z1468,Z5145,Z1468,Z1468⟩,⟨Z2345,(R Z5755 u102 102),Z2345,Z2345⟩,⟨(R Z3120 u108 108),Z6538,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z718 u94 94),Z4328,(R (R Z7482 u44 44) u108 108),(R Z718 u94 94)⟩,⟨Z1799,(R Z5248 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2513 49),Z5827,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3261 127),Z6706,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R Z6894 u104 104),(R u65 Z117 65)⟩,⟨Z1023,Z4914,(R (R (R Z7718 u44 44) u94 94) u108 108),Z1023⟩,⟨Z2001,Z5491,Z2001,Z2001⟩,⟨Z2774,Z6072,Z2774,Z2774⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3741,(R Z7075 u104 104),(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5039,(R Z7830 u104 104),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2155,Z5704,Z2155,Z2155⟩,⟨(R Z2989 u26 26),Z6348,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z605,Z4080,(R (R Z7338 u44 44) u108 108),Z605⟩,⟨Z1553,(R Z5164 u102 102),Z1553,Z1553⟩,⟨Z2362,Z5774,Z2362,Z2362⟩,⟨(R u127 Z3166 127),(R (R Z6582 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4488,(R Z7616 u104 104),(R u79 Z742 79)⟩,⟨Z1828,(R (R Z5268 u84 84) u102 102),Z1828,Z1828⟩,⟨(R u49 Z2546 49),Z5843,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),(R Z6741 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z176,Z3635,Z6978,Z176⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4959,(R (R Z7743 u44 44) u108 108),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2036,Z5603,Z2036,Z2036⟩,⟨(R u63 Z2823 63),Z6118,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3793,(R (R Z7113 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z5064 u84 84) u102 102),Z7852,Z1390⟩,⟨(R Z2185 u108 108),(R Z5721 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6450 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4160,(R Z7380 u104 104),(R u79 Z647 79)⟩,⟨(R Z1657 u88 88),Z5181,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2390,(R Z5793 u102 102),Z2390,Z2390⟩,⟨Z3211,Z6623,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z759 15),Z4552,(R Z7642 u94 94),(R u15 Z759 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5288 u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2632 113),Z5861,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,(R Z6811 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3668,Z7000,(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1190 8) 24),(R Z5003 u102 102),Z7765,(R u24 (R u8 Z1190 8) 24)⟩,⟨Z2083,Z5630,Z2083,Z2083⟩,⟨Z2871,(R (R Z6152 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u90 Z497 90),Z3845,(R (R Z7140 u44 44) u108 108),(R u90 Z497 90)⟩,⟨(R u90 Z1423 90),Z5125,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2312,Z5739,Z2312,Z2312⟩,⟨Z3082,(R Z6495 u94 94),Z3082,Z3082⟩⟩,⟨⟨Z689,(R Z4221 u84 84),(R Z7434 u94 94),Z689⟩,⟨Z1737,(R Z5215 u84 84),Z1737,Z1737⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5809 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z6676 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z810 u72 72),Z4628,(R (R (R Z7668 u44 44) u104 104) u108 108),(R Z810 u72 72)⟩,⟨(R Z1920 u102 102),(R Z5307 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2667,Z5915,Z2667,Z2667⟩,⟨Z3437,Z6839,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z6844,(R u1 Z5 1)⟩,⟨Z922,Z4652,Z7677,Z922⟩,⟨Z1927,(R Z5312 u84 84),Z1927,Z1927⟩,⟨Z2679,Z5947,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z239 65),Z3679,Z7012,(R u65 Z239 65)⟩,⟨(R u24 (R u8 Z1201 8) 24),Z5008,(R (R (R Z7777 u44 44) u104 104) u108 108),(R u24 (R u8 Z1201 8) 24)⟩,⟨Z2107,Z5648,Z2107,Z2107⟩,⟨Z2886,Z6159,Z2886,Z2886⟩⟩,⟨⟨Z512,Z3858,Z7149,Z512⟩,⟨(R u90 Z1433 90),Z5134,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2326,Z5744,Z2326,Z2326⟩,⟨Z3093,(R (R (R Z6514 u44 44) u94 94) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z694,(R Z4237 u84 84),Z7450,Z694⟩,⟨Z1770,(R Z5221 u84 84),Z1770,Z1770⟩,⟨Z2478,(R Z5814 u102 102),Z2478,Z2478⟩,⟨(R u127 Z3250 127),(R (R Z6682 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R (R Z6874 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z969 u81 81),Z4716,(R Z7696 u94 94),(R Z969 u81 81)⟩,⟨Z1943,Z5463,Z1943,Z1943⟩,⟨(R u113 Z2732 113),(R (R Z6012 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3716,Z7055,(R u15 Z317 15)⟩,⟨(R Z1287 u81 81),(R Z5026 u102 102),(R (R Z7810 u44 44) u108 108),(R Z1287 u81 81)⟩,⟨Z2134,(R Z5677 u102 102),Z2134,Z2134⟩,⟨(R u113 Z2947 113),Z6310,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z577,Z3881,Z7169,Z577⟩,⟨(R Z1495 u94 94),Z5151,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2351,Z5761,Z2351,Z2351⟩,⟨(R u63 Z3127 63),(R (R Z6551 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4424,(R (R Z7573 u44 44) u108 108),(R Z723 u94 94)⟩,⟨Z1812,(R Z5257 u84 84),Z1812,Z1812⟩,⟨(R u49 Z2524 49),Z5832,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),Z6721,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,Z6922,(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),(R Z4925 u84 84),(R (R (R Z7726 u44 44) u94 94) u108 108),(R Z1048 u22 22)⟩,⟨Z2022,Z5503,Z2022,Z2022⟩,⟨(R Z2779 u22 22),(R (R Z6084 u44 44) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z406,Z3759,Z7080,Z406⟩,⟨Z1349,Z5044,(R (R Z7835 u44 44) u108 108),Z1349⟩,⟨Z2168,Z5710,Z2168,Z2168⟩,⟨(R u90 Z2995 90),Z6414,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z615 u108 108),Z4096,(R (R (R Z7348 u44 44) u94 94) u108 108),(R Z615 u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5170,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2367,Z5780,Z2367,Z2367⟩,⟨Z3190,Z6598,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z747 79),Z4516,Z7631,(R u79 Z747 79)⟩,⟨(R Z1843 u44 44),(R Z5276 u84 84),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2596 49),Z5849,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3300 127),Z6747,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),Z3644,(R (R Z6985 u94 94) u104 104),(R (R (R Z193 u66 66) u72 72) u84 84)⟩,⟨(R u24 Z1130 24),Z4986,(R Z7751 u104 104),(R u24 Z1130 24)⟩,⟨Z2041,Z5612,Z2041,Z2041⟩,⟨(R u127 Z2840 127),Z6130,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z472,Z3810,(R Z7124 u94 94),Z472⟩,⟨Z1400,(R Z5071 u84 84),Z1400,Z1400⟩,⟨(R Z2214 u44 44),Z5726,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3050 127),Z6464,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4184,(R (R Z7389 u44 44) u108 108),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5188,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2398 u102 102),(R Z5798 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3224,(R (R (R Z6635 u44 44) u104 104) u108 108),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z764 15),(R Z4600 u102 102),Z7648,(R u15 Z764 15)⟩,⟨Z1892,(R Z5295 u84 84),Z1892,Z1892⟩,⟨Z2645,Z5866,Z2645,Z2645⟩,⟨Z3380,(R Z6822 u104 104),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3464,(R Z6849 u104 104),(R u1 Z12 1)⟩,⟨Z937,Z4663,(R (R Z7681 u44 44) u108 108),Z937⟩,⟨Z1931,Z5443,Z1931,Z1931⟩,⟨(R (R Z2695 u84 84) u114 114),Z5978,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩⟩,⟨⟨Z256,Z3684,(R Z7018 u104 104),Z256⟩,⟨Z1247,(R Z5012 u102 102),(R (R Z7788 u44 44) u108 108),Z1247⟩,⟨Z2112,Z5653,Z2112,Z2112⟩,⟨(R (R Z2908 u88 88) u104 104),Z6236,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z539 79),Z3863,(R Z7154 u104 104),(R u79 Z539 79)⟩,⟨Z1447,Z5138,Z1447,Z1447⟩,⟨Z2331,Z5748,Z2331,Z2331⟩,⟨Z3106,(R Z6520 u94 94),Z3106,Z3106⟩⟩,⟨⟨Z702,(R Z4244 u84 84),(R (R (R Z7469 u44 44) u104 104) u108 108),Z702⟩,⟨Z1786,(R (R Z5238 u84 84) u102 102),Z1786,Z1786⟩,⟨(R (R Z2502 u104 104) u108 108),Z5818,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z6687 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z6879,Z88⟩,⟨Z978,Z4732,(R Z7708 u94 94),Z978⟩,⟨Z1948,(R Z5477 u102 102),Z1948,Z1948⟩,⟨(R u113 Z2743 113),Z6052,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3722,(R (R Z7063 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5030,(R Z7819 u104 104),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2142,Z5690,Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z590 u44 44),Z3930,(R (R Z7302 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1503,(R Z5157 u102 102),Z1503,Z1503⟩,⟨Z2355,Z5766,Z2355,Z2355⟩,⟨(R u127 Z3152 127),Z6559,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4444,(R (R (R Z7583 u44 44) u94 94) u108 108),(R u15 Z731 15)⟩,⟨Z1817,(R Z5261 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2534 113),Z5836,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R (R Z6726 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3615,Z6931,(R u8 Z146 8)⟩,⟨(R u86 Z1057 86),(R Z4929 u84 84),(R Z7731 u94 94),(R u86 Z1057 86)⟩,⟨(R Z2028 u104 104),Z5587,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u86 Z2794 86),Z6096,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z415 1),Z3763,(R Z7100 u104 104),(R u1 Z415 1)⟩,⟨Z1366,Z5052,(R (R Z7843 u44 44) u108 108),Z1366⟩,⟨Z2172,Z5714,Z2172,Z2172⟩,⟨Z3003,Z6428,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z620 15),Z4112,(R (R Z7357 u44 44) u108 108),(R u15 Z620 15)⟩,⟨Z1606,Z5174,Z1606,Z1606⟩,⟨Z2377,Z5784,Z2377,Z2377⟩,⟨Z3197,(R (R Z6610 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z751 79),Z4532,(R Z7635 u94 94),(R u79 Z751 79)⟩,⟨Z1854,(R (R Z5280 u84 84) u102 102),Z1854,Z1854⟩,⟨(R u49 Z2607 49),Z5854,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3320,(R Z6786 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3651,Z6993,(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),Z4990,Z7755,(R Z1176 u88 88)⟩,⟨(R u8 Z2045 8),(R Z5621 u102 102),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u127 Z2849 127),Z6138,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z484 u26 26),Z3817,Z7129,(R Z484 u26 26)⟩,⟨Z1404,Z5098,Z1404,Z1404⟩,⟨(R Z2236 u108 108),Z5730,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6476 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z676,(R Z4196 u84 84),Z7396,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5802 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3228 u94 94),(R (R Z6654 u44 44) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4611 u102 102),(R (R Z7655 u44 44) u108 108),(R u15 Z768 15)⟩,⟨Z1897,(R Z5299 u84 84),Z1897,Z1897⟩,⟨Z2656,Z5870,Z2656,Z2656⟩,⟨Z3413,(R (R Z6832 u94 94) u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z6861,(R u65 Z25 65)⟩,⟨Z960,Z4676,Z7687,Z960⟩,⟨Z1935,(R Z5455 u102 102),Z1935,Z1935⟩,⟨Z2700,(R Z5987 u94 94),Z2700,Z2700⟩⟩,⟨⟨(R u86 Z281 86),Z3697,(R (R Z7022 u44 44) u108 108),(R u86 Z281 86)⟩,⟨(R Z1260 u26 26),Z5016,(R Z7797 u104 104),(R Z1260 u26 26)⟩,⟨Z2119,Z5657,Z2119,Z2119⟩,⟨Z2912,Z6272,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z550 79),Z3873,(R (R Z7158 u44 44) u108 108),(R u79 Z550 79)⟩,⟨Z1456,Z5142,Z1456,Z1456⟩,⟨Z2342,Z5752,Z2342,Z2342⟩,⟨Z3115,(R Z6532 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z710,(R Z4252 u84 84),(R (R Z7479 u44 44) u108 108),Z710⟩,⟨Z1796,(R Z5245 u84 84),Z1796,Z1796⟩,⟨(R u49 Z2509 49),Z5824,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z6700,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,Z6888,(R u1 Z104 1)⟩,⟨(R u24 Z988 24),Z4910,(R (R Z7715 u94 94) u104 104),(R u24 Z988 24)⟩,⟨Z1987,Z5484,Z1987,Z1987⟩,⟨Z2753,Z6063,Z2753,Z2753⟩⟩,⟨⟨(R Z349 u72 72),Z3737,Z7069,(R Z349 u72 72)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5035,(R (R (R Z7825 u44 44) u104 104) u108 108),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2146,Z5697,Z2146,Z2146⟩,⟨Z2966,Z6338,Z2966,Z2966⟩⟩,⟨⟨Z599,(R Z4056 u84 84),(R Z7332 u94 94),Z599⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5161 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2359,Z5770,Z2359,Z2359⟩,⟨(R u127 Z3163 127),Z6566,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4472,(R (R (R Z7613 u44 44) u104 104) u108 108),(R u15 Z735 15)⟩,⟨Z1822,(R Z5265 u84 84),Z1822,Z1822⟩,⟨(R u49 Z2542 49),Z5840,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),Z6735,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3620,Z6974,(R u8 Z160 8)⟩,⟨Z1064,(R Z4935 u84 84),Z7738,Z1064⟩,⟨Z2033,Z5598,Z2033,Z2033⟩,⟨(R u63 Z2811 63),Z6110,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3771,Z7105,(R u65 Z437 65)⟩,⟨Z1382,(R Z5061 u84 84),(R (R Z7847 u44 44) u108 108),Z1382⟩,⟨Z2182,(R Z5718 u102 102),Z2182,Z2182⟩,⟨(R Z3012 u114 114),Z6438,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u15 Z634 15),Z4148,(R (R Z7365 u44 44) u108 108),(R u15 Z634 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5178,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2384,(R Z5790 u102 102),Z2384,Z2384⟩,⟨Z3201,Z6616,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z755 79),Z4543,(R Z7639 u94 94),(R u79 Z755 79)⟩,⟨(R Z1867 u104 104),(R (R Z5284 u84 84) u102 102),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2622 113),Z5858,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3327,Z6791,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3661,Z6997,(R u65 Z221 65)⟩,⟨Z1181,Z4995,(R (R Z7761 u44 44) u108 108),Z1181⟩,⟨(R u8 Z2049 8),Z5626,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2859,Z6148,Z2859,Z2859⟩⟩,⟨⟨Z489,Z3831,Z7133,Z489⟩,⟨Z1414,Z5116,Z1414,Z1414⟩,⟨Z2241,Z5736,Z2241,Z2241⟩,⟨Z3071,Z6488,Z3071,Z3071⟩⟩,⟨⟨Z683,(R Z4216 u84 84),(R Z7427 u104 104),Z683⟩,⟨Z1734,(R Z5212 u84 84),Z1734,Z1734⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5806 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3235 63),Z6668,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z790 79),(R Z4616 u102 102),Z7665,(R u79 Z790 79)⟩,⟨Z1917,(R Z5304 u84 84),Z1917,Z1917⟩,⟨Z2664,Z5903,Z2664,Z2664⟩,⟨Z3420,(R Z6836 u94 94),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R Z6868 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z4696,(R Z7691 u94 94),(R (R Z964 u81 81) u84 84)⟩,⟨Z1939,Z5459,Z1939,Z1939⟩,⟨(R u49 Z2713 49),Z5994,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3704,(R (R Z7029 u44 44) u108 108),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u90 Z1267 90),(R Z5022 u102 102),(R Z7801 u104 104),(R u90 Z1267 90)⟩,⟨Z2128,Z5661,Z2128,Z2128⟩,⟨(R u49 Z2932 49),Z6288,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3877,(R (R Z7164 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1469,Z5146,Z1469,Z1469⟩,⟨Z2347,(R Z5756 u102 102),Z2347,Z2347⟩,⟨(R Z3121 u108 108),Z6539,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z719,Z4332,Z7486,Z719⟩,⟨Z1800,(R (R Z5249 u84 84) u102 102),Z1800,Z1800⟩,⟨(R u49 Z2514 49),Z5828,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z6712,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,Z6895,(R u65 Z118 65)⟩,⟨Z1037,Z4915,(R Z7722 u94 94),Z1037⟩,⟨Z2002,Z5492,Z2002,Z2002⟩,⟨(R Z2775 u22 22),(R Z6073 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u8 Z366 8),Z3743,Z7076,(R u8 Z366 8)⟩,⟨Z1341,Z5040,(R Z7831 u104 104),Z1341⟩,⟨Z2156,Z5706,Z2156,Z2156⟩,⟨(R Z2990 u26 26),Z6404,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z608,(R Z4088 u102 102),Z7341,Z608⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5166,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2363,Z5775,Z2363,Z2363⟩,⟨Z3175,(R (R Z6583 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),Z4496,(R (R Z7624 u44 44) u108 108),(R u79 Z743 79)⟩,⟨Z1830,(R Z5271 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2547 49),Z5844,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z6742,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u84 84),Z3637,Z6979,(R (R (R Z188 u66 66) u72 72) u84 84)⟩,⟨(R u86 Z1112 86),Z4963,Z7745,(R u86 Z1112 86)⟩,⟨(R u8 Z2037 8),Z5604,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u63 Z2824 63),Z6120,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3794,Z7117,(R u65 Z450 65)⟩,⟨Z1392,(R Z5066 u84 84),Z1392,Z1392⟩,⟨(R Z2186 u108 108),(R Z5722 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3036 63),Z6454,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4164,(R Z7381 u104 104),(R u79 Z648 79)⟩,⟨Z1659,Z5182,Z1659,Z1659⟩,⟨Z2393,(R Z5794 u102 102),Z2393,Z2393⟩,⟨Z3214,Z6624,Z3214,Z3214⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z4577,Z7644,(R u15 (R u8 Z760 8) 15)⟩,⟨Z1871,(R Z5289 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z5862,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,(R (R Z6813 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3670,(R Z7002 u104 104),(R u65 Z232 65)⟩,⟨(R u24 Z1191 24),Z5004,Z7766,(R u24 Z1191 24)⟩,⟨Z2084,Z5635,Z2084,Z2084⟩,⟨(R u24 Z2872 24),Z6154,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z498,Z3847,Z7143,Z498⟩,⟨(R u90 Z1424 90),Z5126,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2313,Z5740,Z2313,Z2313⟩,⟨Z3084,(R Z6496 u94 94),Z3084,Z3084⟩⟩,⟨⟨Z690,(R Z4224 u84 84),(R (R (R Z7439 u44 44) u94 94) u108 108),Z690⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5216 u84 84),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2454,(R Z5810 u102 102),Z2454,Z2454⟩,⟨(R u63 Z3242 63),(R (R Z6677 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4636,(R Z7669 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),(R Z5308 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2668,Z5931,Z2668,Z2668⟩,⟨Z3451,Z6840,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,Z6845,(R u1 Z6 1)⟩,⟨Z925,Z4656,(R (R Z7678 u44 44) u108 108),Z925⟩,⟨Z1928,Z5432,Z1928,Z1928⟩,⟨Z2681,Z5958,Z2681,Z2681⟩⟩,⟨⟨Z244,Z3680,Z7014,Z244⟩,⟨(R u24 (R u8 Z1202 8) 24),Z5009,(R Z7778 u104 104),(R u24 (R u8 Z1202 8) 24)⟩,⟨Z2108,Z5650,Z2108,Z2108⟩,⟨Z2896,Z6163,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z518 15),Z3859,Z7150,(R u15 Z518 15)⟩,⟨(R u90 Z1436 90),Z5135,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2327,Z5745,Z2327,Z2327⟩,⟨(R Z3094 u44 44),(R (R (R Z6515 u44 44) u94 94) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z695,(R Z4240 u84 84),Z7451,Z695⟩,⟨Z1772,(R Z5235 u84 84),Z1772,Z1772⟩,⟨(R Z2479 u44 44),(R Z5815 u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3251 127),(R (R Z6683 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,(R (R Z6875 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u24 Z975 24),Z4720,(R (R Z7698 u94 94) u104 104),(R u24 Z975 24)⟩,⟨Z1944,Z5468,Z1944,Z1944⟩,⟨(R u113 Z2733 113),Z6018,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3718,Z7056,(R u15 Z318 15)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5027 u102 102),(R (R Z7811 u44 44) u108 108),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2135,(R Z5678 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6312,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z579,Z3882,Z7170,Z579⟩,⟨(R Z1496 u94 94),Z5153,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2352,Z5762,Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R (R Z6552 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4428,(R Z7578 u94 94),(R u15 Z726 15)⟩,⟨Z1813,(R Z5258 u84 84),Z1813,Z1813⟩,⟨(R u113 Z2530 113),Z5833,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z6723,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3604,(R Z6925 u104 104),(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),(R Z4926 u84 84),(R Z7728 u94 94),(R u86 Z1051 86)⟩,⟨(R Z2024 u104 104),Z5505,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2781,Z6088,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z408 1),Z3760,Z7097,(R u1 Z408 1)⟩,⟨Z1355,Z5045,(R (R Z7836 u44 44) u108 108),Z1355⟩,⟨Z2169,Z5711,Z2169,Z2169⟩,⟨Z2997,Z6416,Z2997,Z2997⟩⟩,⟨⟨(R Z616 u108 108),Z4100,(R Z7350 u94 94),(R Z616 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5171,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2368,Z5781,Z2368,Z2368⟩,⟨Z3194,(R Z6604 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z748 79),(R Z4520 u102 102),Z7632,(R u79 Z748 79)⟩,⟨(R Z1844 u44 44),(R (R Z5277 u84 84) u102 102),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2597 49),Z5850,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3316,(R (R Z6774 u44 44) u108 108),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z194,Z3645,(R (R (R Z6987 u44 44) u94 94) u108 108),Z194⟩,⟨(R u24 Z1132 24),Z4987,(R Z7752 u104 104),(R u24 Z1132 24)⟩,⟨Z2042,Z5615,Z2042,Z2042⟩,⟨(R u127 Z2841 127),Z6131,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3813,(R Z7126 u94 94),(R Z480 u26 26)⟩,⟨Z1401,(R Z5072 u84 84),Z1401,Z1401⟩,⟨Z2229,Z5727,Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z6470,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4188,(R (R Z7390 u44 44) u108 108),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5189,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2399 u102 102),(R Z5799 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3225 u94 94),(R (R (R Z6636 u44 44) u104 104) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4604 u102 102),Z7649,(R u15 Z765 15)⟩,⟨Z1893,(R Z5296 u84 84),Z1893,Z1893⟩,⟨Z2647,Z5867,Z2647,Z2647⟩,⟨Z3395,(R (R Z6824 u44 44) u108 108),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3465,(R (R Z6851 u44 44) u108 108),(R u1 Z14 1)⟩,⟨Z939,Z4664,Z7683,Z939⟩,⟨Z1932,Z5451,Z1932,Z1932⟩,⟨(R (R Z2696 u84 84) u114 114),Z5982,(R (R Z2696 u84 84) u114 114),(R (R Z2696 u84 84) u114 114)⟩⟩,⟨⟨(R u8 Z260 8),Z3686,(R Z7019 u104 104),(R u8 Z260 8)⟩,⟨Z1248,Z5013,(R (R Z7789 u44 44) u108 108),Z1248⟩,⟨Z2113,(R Z5654 u102 102),Z2113,Z2113⟩,⟨(R (R Z2909 u88 88) u104 104),Z6244,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z543 79),Z3864,(R Z7155 u104 104),(R u79 Z543 79)⟩,⟨Z1452,(R Z5139 u102 102),Z1452,Z1452⟩,⟨Z2338,Z5749,Z2338,Z2338⟩,⟨Z3108,(R Z6522 u94 94),Z3108,Z3108⟩⟩,⟨⟨Z704,(R Z4245 u84 84),(R Z7470 u104 104),Z704⟩,⟨Z1787,(R Z5239 u84 84),Z1787,Z1787⟩,⟨(R Z2503 u108 108),Z5819,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z6688 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z6880,(R u1 Z91 1)⟩,⟨Z979,(R Z4904 u84 84),(R Z7710 u94 94),Z979⟩,⟨Z1950,(R Z5478 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2744 113),Z6056,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3724,Z7065,(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5031,(R Z7821 u104 104),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2143,Z5692,Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z591 u44 44),(R Z3938 u102 102),Z7306,(R Z591 u44 44)⟩,⟨Z1504,(R Z5158 u102 102),Z1504,Z1504⟩,⟨Z2356,Z5767,Z2356,Z2356⟩,⟨(R u127 Z3153 127),Z6562,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4456,(R Z7586 u94 94),(R u15 Z732 15)⟩,⟨Z1818,(R Z5262 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2535 113),Z5837,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z6727,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3616,(R (R Z6941 u44 44) u108 108),(R u8 Z152 8)⟩,⟨(R u86 Z1058 86),(R Z4930 u84 84),(R Z7732 u94 94),(R u86 Z1058 86)⟩,⟨Z2029,(R Z5589 u102 102),Z2029,Z2029⟩,⟨(R (R Z2800 u102 102) u114 114),Z6098,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R u1 Z423 1),Z3764,Z7101,(R u1 Z423 1)⟩,⟨Z1369,Z5054,(R (R Z7844 u44 44) u108 108),Z1369⟩,⟨Z2179,Z5715,Z2179,Z2179⟩,⟨(R u90 Z3004 90),(R (R Z6430 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4120,Z7359,(R u15 Z621 15)⟩,⟨(R u24 Z1617 24),Z5175,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2378,Z5785,Z2378,Z2378⟩,⟨Z3198,(R (R Z6611 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z752 79),Z4536,(R (R Z7636 u94 94) u104 104),(R u79 Z752 79)⟩,⟨Z1860,(R (R Z5281 u84 84) u102 102),Z1860,Z1860⟩,⟨(R u49 Z2609 49),Z5855,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3324,(R (R Z6788 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3654,(R Z6994 u104 104),(R u1 Z206 1)⟩,⟨(R Z1177 u88 88),Z4991,Z7758,(R Z1177 u88 88)⟩,⟨(R u8 Z2046 8),(R Z5622 u102 102),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u127 Z2850 127),Z6139,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z485 u26 26),Z3823,(R Z7130 u104 104),(R Z485 u26 26)⟩,⟨Z1411,Z5099,Z1411,Z1411⟩,⟨(R Z2237 u108 108),Z5731,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),Z6478,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z677,(R Z4204 u84 84),Z7397,Z677⟩,⟨Z1712,(R Z5209 u84 84),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5803 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3229 u94 94),(R (R Z6655 u44 44) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z785 79),(R Z4612 u102 102),(R Z7660 u104 104),(R u79 Z785 79)⟩,⟨Z1911,(R Z5300 u84 84),Z1911,Z1911⟩,⟨Z2658,Z5871,Z2658,Z2658⟩,⟨Z3415,(R Z6833 u94 94),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R (R (R Z6864 u44 44) u104 104) u108 108),(R u65 Z27 65)⟩,⟨Z961,Z4680,(R Z7688 u94 94),Z961⟩,⟨Z1936,Z5456,Z1936,Z1936⟩,⟨(R u49 Z2701 49),Z5990,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z3699,Z7026,(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨(R u90 Z1262 90),Z5019,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u90 Z1262 90)⟩,⟨Z2121,Z5658,Z2121,Z2121⟩,⟨(R u49 Z2920 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3874,Z7159,(R u79 Z551 79)⟩,⟨Z1464,Z5143,Z1464,Z1464⟩,⟨Z2343,(R Z5753 u102 102),Z2343,Z2343⟩,⟨(R Z3118 u108 108),Z6534,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z712,Z4320,(R (R Z7480 u44 44) u108 108),Z712⟩,⟨Z1797,(R Z5246 u84 84),Z1797,Z1797⟩,⟨(R u49 Z2510 49),Z5825,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z6702,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z6891,(R u65 Z115 65)⟩,⟨(R u24 Z989 24),Z4911,(R (R Z7716 u94 94) u104 104),(R u24 Z989 24)⟩,⟨Z1989,Z5485,Z1989,Z1989⟩,⟨Z2756,Z6064,Z2756,Z2756⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3738,Z7072,(R u24 (R u8 Z356 8) 24)⟩,⟨(R u90 Z1330 90),Z5036,(R (R (R Z7826 u44 44) u104 104) u108 108),(R u90 Z1330 90)⟩,⟨Z2153,Z5698,Z2153,Z2153⟩,⟨Z2977,Z6344,Z2977,Z2977⟩⟩,⟨⟨Z602,Z4072,Z7333,Z602⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5162 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2360,Z5771,Z2360,Z2360⟩,⟨(R u127 Z3164 127),Z6568,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4480 u102 102),(R Z7614 u104 104),(R u15 Z737 15)⟩,⟨Z1824,(R Z5266 u84 84),Z1824,Z1824⟩,⟨(R u49 Z2543 49),Z5841,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),(R Z6737 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z161,Z3632,(R Z6975 u104 104),Z161⟩,⟨(R Z1075 u81 81),(R Z4936 u84 84),Z7740,(R Z1075 u81 81)⟩,⟨(R u8 Z2034 8),(R Z5599 u102 102),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u63 Z2814 63),Z6111,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,Z7108,(R u65 Z440 65)⟩,⟨Z1388,(R Z5062 u84 84),(R (R Z7848 u44 44) u108 108),Z1388⟩,⟨(R Z2183 u108 108),(R Z5719 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3018,Z6444,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),Z4152,(R (R Z7372 u44 44) u108 108),(R u79 Z645 79)⟩,⟨(R Z1655 u94 94),Z5179,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2386,(R Z5791 u102 102),Z2386,Z2386⟩,⟨Z3208,Z6619,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z757 79),Z4544,(R Z7640 u94 94),(R u79 Z757 79)⟩,⟨(R Z1868 u108 108),(R Z5285 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2623 113),Z5859,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,(R Z6807 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3663,Z6998,(R u65 Z225 65)⟩,⟨(R u24 Z1187 24),Z5001,(R (R Z7762 u44 44) u108 108),(R u24 Z1187 24)⟩,⟨(R u8 Z2050 8),Z5627,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2860,(R (R Z6150 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u90 Z491 90),Z3842,Z7135,(R u90 Z491 90)⟩,⟨(R Z1415 u26 26),(R Z5118 u102 102),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2295,Z5737,Z2295,Z2295⟩,⟨Z3073,Z6490,Z3073,Z3073⟩⟩,⟨⟨Z686,(R (R Z4219 u84 84) u102 102),(R (R Z7429 u44 44) u108 108),Z686⟩,⟨Z1735,(R (R Z5213 u84 84) u102 102),Z1735,Z1735⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5807 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z6674 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4620 u102 102),Z7666,(R u79 Z791 79)⟩,⟨(R Z1918 u102 102),(R Z5305 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2665,Z5907,Z2665,Z2665⟩,⟨Z3432,(R Z6837 u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3525,(R (R Z6869 u44 44) u108 108),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R (R Z965 u81 81) u84 84),Z4700,(R (R (R Z7692 u44 44) u94 94) u108 108),(R (R Z965 u81 81) u84 84)⟩,⟨Z1940,Z5460,Z1940,Z1940⟩,⟨(R u49 Z2719 49),Z5999,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3706,(R (R Z7030 u44 44) u108 108),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u90 Z1268 90),(R Z5023 u102 102),(R (R Z7803 u44 44) u108 108),(R u90 Z1268 90)⟩,⟨Z2130,(R Z5663 u102 102),Z2130,Z2130⟩,⟨(R u113 Z2940 113),Z6300,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z565,Z3878,(R (R Z7165 u44 44) u108 108),Z565⟩,⟨Z1470,Z5147,Z1470,Z1470⟩,⟨Z2348,(R Z5757 u102 102),Z2348,Z2348⟩,⟨(R Z3122 u108 108),Z6540,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z720 u94 94),Z4340,Z7488,(R Z720 u94 94)⟩,⟨Z1801,(R Z5254 u84 84),Z1801,Z1801⟩,⟨(R u49 Z2515 49),Z5829,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z6713,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R (R Z6896 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R Z1044 u22 22),Z4920,(R (R (R Z7723 u44 44) u94 94) u108 108),(R Z1044 u22 22)⟩,⟨Z2015,Z5496,Z2015,Z2015⟩,⟨(R Z2776 u22 22),Z6080,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3745,(R (R Z7077 u44 44) u108 108),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1343,Z5041,(R Z7832 u104 104),Z1343⟩,⟨(R Z2158 u44 44),Z5707,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2991 u26 26),(R Z6408 u94 94),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z612,Z4092,Z7342,Z612⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5167,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2364,Z5776,Z2364,Z2364⟩,⟨Z3177,(R (R Z6584 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),Z4500,(R (R Z7625 u44 44) u108 108),(R u79 Z744 79)⟩,⟨Z1831,(R Z5273 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2549 49),Z5845,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),(R (R Z6743 u44 44) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3639,Z6980,(R (R Z189 u66 66) u72 72)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4979,Z7746,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2038,Z5605,Z2038,Z2038⟩,⟨(R u63 Z2826 63),Z6123,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3795,(R Z7118 u94 94),(R u65 Z452 65)⟩,⟨Z1393,(R Z5068 u84 84),Z1393,Z1393⟩,⟨(R Z2188 u108 108),(R Z5723 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3037 63),Z6456,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4172,(R Z7382 u104 104),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5183,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2395 u102 102),(R Z5795 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3215,Z6628,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z761 15),Z4579,(R Z7645 u104 104),(R u15 Z761 15)⟩,⟨Z1873,(R Z5290 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2634 113),Z5863,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3366,Z6816,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3671,(R (R Z7004 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1192 8) 24),Z5005,Z7767,(R u24 (R u8 Z1192 8) 24)⟩,⟨Z2087,Z5638,Z2087,Z2087⟩,⟨(R u24 Z2875 24),Z6155,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u90 Z501 90),Z3848,Z7146,(R u90 Z501 90)⟩,⟨Z1426,Z5128,Z1426,Z1426⟩,⟨Z2316,Z5741,Z2316,Z2316⟩,⟨Z3086,(R Z6504 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z691,(R Z4228 u84 84),Z7445,Z691⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),(R Z5218 u84 84),(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨(R Z2475 u44 44),(R Z5811 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3247 63),(R (R Z6678 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4640,(R Z7670 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,(R Z5309 u84 84),Z1923,Z1923⟩,⟨Z2670,(R (R Z5935 u44 44) u108 108),Z2670,Z2670⟩,⟨Z3452,(R Z6841 u104 104),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37000 ok37000)
