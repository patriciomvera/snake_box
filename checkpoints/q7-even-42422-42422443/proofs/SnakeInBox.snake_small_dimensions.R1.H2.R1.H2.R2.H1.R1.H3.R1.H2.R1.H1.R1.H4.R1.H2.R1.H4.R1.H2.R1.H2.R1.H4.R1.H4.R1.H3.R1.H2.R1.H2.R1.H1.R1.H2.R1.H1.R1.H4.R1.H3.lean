import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s31354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 76970511859724) (lf 57349)) (node (lf 2214797329) (lf 79173159485456) (lf 103358791122992) (lf 2214797329)) (node (lf 96718788228421268288241696) (lf 113257214492724) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258149) (lf 936853737262678058) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 819744752043212816) (lf 801722100888240148) (lf 1138699)) (node (lf 31339370061833) (lf 954868679756480536) (lf 7748569360841078079544) (lf 31339370061833)) (node (lf 1810635) (lf 1117005965339525198) (lf 1810635) (lf 1810635)) (node (lf 66528306044981) (lf 882810542942093372) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7674566190327676371080) (lf 927841589735833654) (lf 1044926379994693668) (lf 7674566190327676371080)) (node (lf 133602945163411) (lf 864776897878818844) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852433491) (lf 860278797688422412) (lf 7852433491) (lf 7852433491)) (node (lf 1007727) (lf 1044949475577888848) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 702640713149677584) (lf 1044926379994775590) (lf 12550643867)) (node (lf 66524279119897) (lf 1116985074618466344) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900407449786155032) (lf 122606686879780) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3490077) (lf 7674611221371986198536) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3244381) (lf 990868890009862156) (lf 1204363)) (node (lf 1400995) (lf 783718697226534936) (lf 127550328717360) (lf 1400995)) (node (lf 1663171) (lf 864791190456238134) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 12818366512) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1206980094170578948) (lf 100066497314840) (lf 8117369114535909539860) (lf 1206980094170578948)) (node (lf 10994736881380318601250) (lf 116556554731544) (lf 8560226102284798001212) (lf 10994736881380318601250)) (node (lf 44535523139599) (lf 1117010363385905238) (lf 44535523139599) (lf 44535523139599)) (node (lf 16712130803) (lf 107758515437636) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 1116998271643877440) (lf 134148203610148) (lf 14161207443)) (node (lf 64324987412501) (lf 981870488995971100) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 909832137485139980) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023615) (lf 1099005865245966440) (lf 2023615) (lf 2023615))) (node (node (lf 85835946946058649289785356) (lf 7084333429808762830864) (lf 8560136018197622521894) (lf 85835946946058649289785356)) (node (lf 1531963) (lf 9150404811357684154414) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 14965850148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 8560090965708674318344) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3375473) (lf 945832893065248780) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 927837185984806936) (lf 7674692309255023198258) (lf 88859811084653856798556166)) (node (lf 663623) (lf 102262098362426) (lf 663623) (lf 663623)) (node (lf 7449731119) (lf 134155384815664) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 756694358065217564) (lf 8117414150532183326740) (lf 3154255887)) (node (lf 61026184060967) (lf 756690502795198492) (lf 945866977925742662) (lf 61026184060967)) (node (lf 53331750412305) (lf 1004379691844468744) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905775456441) (lf 1044957722250641476) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108525670547) (lf 117658683932758) (lf 936852081955274788) (lf 117108525670547)) (node (lf 31339772796967) (lf 927833887449972776) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 1004393986301149204) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249009856) (lf 6789068426640514777096) (lf 17249009856) (lf 17249009856))) (node (node (lf 8117414157133615939724) (lf 7084369458605781860368) (lf 7674647268860702900266) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 954858786031042606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 134155384815652) (lf 14832853205) (lf 14832853205)) (node (lf 3309875) (lf 7674728314962298044424) (lf 3309875) (lf 3309875)))) (node (node (node (lf 747680011046158471) (lf 3391869) (lf 936830091722522644) (lf 747680011046158471)) (node (lf 26940786663461) (lf 7516618776) (lf 8117414170323392626744) (lf 26940786663461)) (node (lf 1663051) (lf 1116998268757999680) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 1099000916571226162) (lf 7718199347) (lf 7718199347))) (node (node (lf 9346855575561) (lf 981877088682983464) (lf 7748569341049868779540) (lf 9346855575561)) (node (lf 62126769446959) (lf 837755296490618908) (lf 9002956978249003581520) (lf 62126769446959)) (node (lf 102158438020456222074355730) (lf 105012487831560) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 936859785985917002) (lf 8255135803) (lf 8255135803))) (node (node (lf 963870385950048390) (lf 819734300642705424) (lf 936859778536783908) (lf 963870385950048390)) (node (lf 1515577) (lf 9150449844055423057960) (lf 1515577) (lf 1515577)) (node (lf 794711) (lf 122605479182356) (lf 794711) (lf 794711)) (node (lf 3293453) (lf 990866690986508296) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 927820695592353808) (lf 828760191729549360) (lf 1826977)) (node (lf 106115557187741) (lf 981884780365135924) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 1004417077253636134) (lf 843877) (lf 843877)) (node (lf 3375425) (lf 666609713080860684) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 6789149493632830849036) (lf 155655)) (node (lf 6509830161) (lf 756690501989793816) (lf 990895278289027120) (lf 6509830161)) (node (lf 141300197728441) (lf 116555749425204) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 1044957720505810986) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 954852740864573456) (lf 81368558469140) (lf 5033517067)) (node (lf 89462576903014139050622984) (lf 105560632983576) (lf 882808885755805756) (lf 89462576903014139050622984)) (node (lf 14027366541) (lf 963886876812034132) (lf 14027366541) (lf 14027366541)) (node (lf 112434676557187077582258228) (lf 909832140706365500) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 936836693155217544) (lf 100066497790006) (lf 909820588183601188) (lf 936836693155217544)) (node (lf 1089971177395601554) (lf 927827291588378652) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995624981) (lf 860285394758287372) (lf 51132995624981) (lf 51132995624981)) (node (lf 115457138689183988937637950) (lf 1098992666073096272) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 756683905725431824) (lf 7231925408891845099558) (lf 12550627467)) (node (lf 66524279021593) (lf 819750793317351470) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398278171) (lf 14965669924) (lf 51133398278171) (lf 51133398278171)) (node (lf 3440927) (lf 846751500763267080) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3375457) (lf 9002812825677532119052) (lf 1089541)) (node (lf 10773348927599102173218) (lf 864783491727163416) (lf 945870276460675120) (lf 10773348927599102173218)) (node (lf 11953940565910645915652) (lf 954863183003811894) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16644907238) (lf 114362027737136) (lf 16644907238) (lf 16644907238))) (node (node (lf 10537246859) (lf 117658683621400) (lf 7231952420594004721684) (lf 10537246859)) (node (lf 11745452171) (lf 1117010363385823256) (lf 9003056046445689634876) (lf 11745452171)) (node (lf 100949364644900102929432590) (lf 1117012562409160794) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880279) (lf 1004413780731969604) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 113262784675918) (lf 97861232902180) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1116978477548830748) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785941) (lf 945860934504169484) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445859000902036996286) (lf 6789032397843495747592) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736230924) (lf 783705507516235792) (lf 9002893904764476096550) (lf 85837127663781805736230924)) (node (lf 67623924883483) (lf 837765196524503086) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725987057755) (lf 114362027737124) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195179) (lf 828737102924939272) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3506545) (lf 7674755338759085572108) (lf 13221666949)) (node (lf 127005338443943) (lf 95663954444312) (lf 7453367409167124955186) (lf 127005338443943)) (node (lf 581641) (lf 927847082797678656) (lf 581641) (lf 581641)) (node (lf 131407076245678) (lf 1004406082942500914) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5301985295) (lf 864780749122306076) (lf 7453367392674450538516) (lf 5301985295)) (node (lf 131403384971431) (lf 8043537106642709839900) (lf 990906273405468742) (lf 131403384971431)) (node (lf 7583965201) (lf 122604673597448) (lf 7583965201) (lf 7583965201)) (node (lf 141303956185273) (lf 122609103093830) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 116558702747794) (lf 10939662432) (lf 107756837699620) (lf 116558702747794)) (node (lf 30239992635415) (lf 92366493351976) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986667603) (lf 122605479002132) (lf 7986667603) (lf 7986667603)) (node (lf 3260675) (lf 7674512142180183867400) (lf 3260675) (lf 3260675))) (node (node (lf 778273) (lf 7084387473004291375120) (lf 9002839863767970807850) (lf 778273)) (node (lf 35738222026805) (lf 963865985285799982) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510666338460) (lf 860285396503117862) (lf 121510666338460) (lf 121510666338460)) (node (lf 3408183) (lf 936823494653034504) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1677860873) (lf 3539325) (lf 1098959680723779604) (lf 1677860873)) (node (lf 31339370061863) (lf 954863182198259736) (lf 7674728341350577111096) (lf 31339370061863)) (node (lf 12175328519691862294538) (lf 7896161339924160348238) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662515) (lf 1004410481391730744) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 95668451147822) (lf 8117513229723985657876) (lf 44531361882121)) (node (lf 62125695639569) (lf 981870486713958428) (lf 9003002015344788996178) (lf 62125695639569)) (node (lf 133605361361107) (lf 936823495659749384) (lf 133605361361107) (lf 133605361361107)) (node (lf 138004951417018) (lf 990902975072010314) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 3825410057) (lf 963849490866044944) (lf 1098992666072973348) (lf 3825410057)) (node (lf 66524279136309) (lf 927833889731887144) (lf 66524279136309) (lf 66524279136309)) (node (lf 712729) (lf 936830092729516052) (lf 712729) (lf 712729)) (node (lf 3490065) (lf 6567788562548890320904) (lf 3490065) (lf 3490065))) (node (node (lf 1826971) (lf 8043735258429244735504) (lf 936846584397054000) (lf 1826971)) (node (lf 532543) (lf 864793387331960884) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1044940128051331110) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 6789068428839538032652) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 6789167508031340363788) (lf 1106053)) (node (lf 12953329809) (lf 864776894657298456) (lf 936856480001851440) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 119853210615860) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040927463) (lf 105015708942384) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 107212048171024) (lf 1044916484390125588) (lf 11476885643)) (node (lf 128104447402121) (lf 113256140750872) (lf 9002893916859104002108) (lf 128104447402121)) (node (lf 1810629) (lf 116555749523540) (lf 1810629) (lf 1810629)) (node (lf 136905641320661) (lf 1004418178241675324) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570224147) (lf 102265520914490) (lf 103358119936036) (lf 5570224147)) (node (lf 31339638579237) (lf 8043735265026314502172) (lf 31339638579237) (lf 31339638579237)) (node (lf 6241820741) (lf 860290892316508172) (lf 6241820741) (lf 6241820741)) (node (lf 2105567) (lf 1044957723190165586) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 7822176171160722800656) (lf 828753595599355942) (lf 1286173)) (node (lf 136901614297257) (lf 981880382318608430) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825607806998102042) (lf 122607894986788) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178789) (lf 990866690986606600) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 7674674273965792755724) (lf 4630585349)) (node (lf 1368103) (lf 92365419511832) (lf 990907372917112880) (lf 1368103)) (node (lf 6912860231) (lf 100063075106870) (lf 6912860231) (lf 6912860231)) (node (lf 16644907176) (lf 122609640030256) (lf 16644907176) (lf 16644907176))) (node (node (lf 10537279629) (lf 13087014936) (lf 7748461254658811691028) (lf 10537279629)) (node (lf 1548459) (lf 119855089664024) (lf 8117477227315245695044) (lf 1548459)) (node (lf 8781650092566125297806) (lf 8322416736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577650871) (lf 945863686705791044) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 116554675683363) (lf 846777889042399268) (lf 46731190542357)) (node (lf 64325524299813) (lf 7822203205952626606120) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206597) (lf 1044940126306500620) (lf 134705007206597) (lf 134705007206597)) (node (lf 8658067553) (lf 7453115184498247565320) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914654638229) (lf 837748699420852240) (lf 8560226090190170095654) (lf 103914654638229)) (node (lf 94905178124558541550600218) (lf 864786793483468846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 122609640030244) (lf 68725718605853) (lf 68725718605853)) (node (lf 3359023) (lf 7231970428395444469768) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 9002947933666353479692) (lf 4764803079)) (node (lf 127005875364007) (lf 100059182432280) (lf 1098976173398474802) (lf 127005875364007)) (node (lf 5436383241) (lf 954868680561950784) (lf 5436383241) (lf 5436383241)) (node (lf 13577312605488242360368) (lf 1004413779524010034) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13892722831) (lf 1116982328255512604) (lf 8560172037099036901396) (lf 13892722831)) (node (lf 1071961176664260774) (lf 783712100559470620) (lf 1098999263142838342) (lf 1071961176664260774)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 1121531563521933496) (lf 115461539381318) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237015) (lf 10939760736) (lf 1044942872669356068) (lf 1237015)) (node (lf 101717107957911) (lf 819747497601056808) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830145746) (lf 1004403881905946644) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326211) (lf 747672307484622856) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 7896071233846752313360) (lf 7674728333653995716650) (lf 188431)) (node (lf 68723570860085) (lf 95665833902126) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 882810541465698342) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 7674755336560062316552) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92918464454791) (lf 3473791) (lf 9002758786880050085908) (lf 92918464454791)) (node (lf 57728185999399) (lf 1116992771199516696) (lf 9002893914660080746552) (lf 57728185999399)) (node (lf 14698504331) (lf 954876379022393422) (lf 14698504331) (lf 14698504331)) (node (lf 16846315699) (lf 1004413779926663224) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429036952849072140) (lf 105564055535668) (lf 9003056024455457079316) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 7084369465202851627036) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056162730178) (lf 1004423672310235144) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 114852675792889672658288700) (lf 1098989372571549770) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378251) (lf 79173158895632) (lf 6936741474914936373286) (lf 1946378251)) (node (lf 31339772715033) (lf 954855488301465640) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510256153) (lf 990896931314827284) (lf 6510256153) (lf 6510256153)) (node (lf 3277077) (lf 7674593206973476683784) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 963849491537641488) (lf 101159767834672) (lf 1564815)) (node (lf 1581247) (lf 954868679756480564) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 860285396771553322) (lf 1990887) (lf 1990887)) (node (lf 3260741) (lf 7453151215494289850380) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 846753699786522636) (lf 1138823)) (node (lf 319523) (lf 85768349646872) (lf 111055641034800) (lf 319523)) (node (lf 581699) (lf 136347495694388) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 103360468844592) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887580933094851559428) (lf 89620666875928) (lf 7231925398996240449556) (lf 9887580933094851559428)) (node (lf 127554691580040) (lf 981901273039798296) (lf 1098981670956613692) (lf 127554691580040)) (node (lf 990906280788394124) (lf 981902372954128470) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16443654356) (lf 1044940129527726140) (lf 16443654356) (lf 16443654356))) (node (node (lf 10403094675) (lf 963875884313002048) (lf 114354578391076) (lf 10403094675)) (node (lf 33538661834773) (lf 963856088607408156) (lf 33538661834773) (lf 33538661834773)) (node (lf 5704818709) (lf 1004410478438940684) (lf 5704818709) (lf 5704818709)) (node (lf 2056415) (lf 1044957723861254236) (lf 2056415) (lf 2056415))) (node (node (lf 33537050976269) (lf 9150341744470226436112) (lf 7231970444888118886438) (lf 33537050976269)) (node (lf 136352328261814) (lf 7084369475098456277038) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 107758515421220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326245) (lf 6936777487219280986120) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 7674728317161321299980) (lf 2483200005)) (node (lf 30239724199943) (lf 95661001654296) (lf 6936804531906789441586) (lf 30239724199943)) (node (lf 5436399685) (lf 864793391358541882) (lf 5436399685) (lf 5436399685)) (node (lf 1957999) (lf 127556167467056) (lf 1957999) (lf 1957999))) (node (node (lf 1155205) (lf 136352529055768) (lf 7231970434992514236436) (lf 1155205)) (node (lf 1433647) (lf 136347495825432) (lf 8117513256112264724548) (lf 1433647)) (node (lf 6510223439) (lf 122608163479612) (lf 6510223439) (lf 6510223439)) (node (lf 8121131065) (lf 990899676537126980) (lf 8121131065) (lf 8121131065))) (node (node (lf 83418980840616371656237074) (lf 117658683703382) (lf 990893079265738788) (lf 83418980840616371656237074)) (node (lf 93091568025198314593337380) (lf 783718702461075496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 105013292859412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8657969249) (lf 9002641686692668473352) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719730829) (lf 963849490866274320) (lf 990885382684278826) (lf 121508719730829)) (node (lf 138001394393243) (lf 7896134300734210031662) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 127556167467044) (lf 68725718556701) (lf 68725718556701)) (node (lf 3162419) (lf 8560136001704948105224) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 828743699055018004) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 116553870114840) (lf 9003056040948131495986) (lf 8486285992611741450374)) (node (lf 860241) (lf 963875880890449984) (lf 860241) (lf 860241)) (node (lf 1990771) (lf 1004423675128807474) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 819747502097350696) (lf 1098959680724058132) (lf 13892706439)) (node (lf 35737416622121) (lf 783712104586002460) (lf 9002947967751213940810) (lf 35737416622121)) (node (lf 102158438020456222141603906) (lf 1004406080123928584) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615731) (lf 127556167467078) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642899) (lf 702640708586242064) (lf 115454224416804) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 837761897184313384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272597) (lf 882810540257738772) (lf 6510272597) (lf 6510272597)) (node (lf 3293449) (lf 846751500763168776) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 864770301614358544) (lf 7674755355251759988778) (lf 1319067)) (node (lf 68723839311901) (lf 837769590141796404) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827023) (lf 122606687141926) (lf 1827023) (lf 1827023)) (node (lf 3522875) (lf 8117504215927661133832) (lf 3522875) (lf 3522875)))) (node (node (node (lf 756683911430455428) (lf 89619861536784) (lf 7453250299084138692628) (lf 756683911430455428)) (node (lf 57727649128485) (lf 981886979388424216) (lf 990893079265853496) (lf 57727649128485)) (node (lf 1712331) (lf 981897974907617358) (lf 1712331) (lf 1712331)) (node (lf 66528306159669) (lf 1044940129259290680) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88520417976457) (lf 10939662388) (lf 882796790993436708) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 837755300919853084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 1099000913752653832) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056887) (lf 945870277333106768) (lf 1056887) (lf 1056887))) (node (node (lf 3959644171) (lf 7084252365015470014480) (lf 882796790993518630) (lf 3959644171)) (node (lf 35737953542169) (lf 981877084186689576) (lf 35737953542169) (lf 35737953542169)) (node (lf 991329) (lf 1044957719029415956) (lf 991329) (lf 991329)) (node (lf 3424537) (lf 765686706665242632) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 981863891120898064) (lf 990893079265738800) (lf 2214830105)) (node (lf 1581121) (lf 105560632983604) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 882810541734133802) (lf 1990819) (lf 1990819)) (node (lf 3227975) (lf 765688905285795852) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3293515) (lf 936825693676011532) (lf 90117)) (node (lf 4362346521) (lf 1116971880479064080) (lf 909830483788398640) (lf 4362346521)) (node (lf 96718788228421268288176160) (lf 963886874261880884) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564549) (lf 936842187357421610) (lf 7852564549) (lf 7852564549))) (node (node (lf 1812045835) (lf 837759150552727568) (lf 828743699055116308) (lf 1812045835)) (node (lf 57728186064937) (lf 963875879145439256) (lf 8117504242315940200504) (lf 57728186064937)) (node (lf 1663117) (lf 8043744303011894837332) (lf 1663117) (lf 1663117)) (node (lf 68727329300533) (lf 882808887433527356) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 936828446616682632) (lf 963870386754863158) (lf 828755793682972708) (lf 936828446616682632)) (node (lf 133603213598867) (lf 864776898684125212) (lf 133603213598867) (lf 133603213598867)) (node (lf 5704933397) (lf 860280996711710732) (lf 5704933397) (lf 5704933397)) (node (lf 1007711) (lf 1044949469739343952) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 9150287701274697891856) (lf 1098969576328527910) (lf 14698127515)) (node (lf 35737953443865) (lf 92367299018792) (lf 35737953443865) (lf 35737953443865)) (node (lf 1794139) (lf 105014769303588) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 8560054936911655288840) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3277149) (lf 1044912086343614476) (lf 1335435)) (node (lf 1466531) (lf 92362466721816) (lf 134148203790384) (lf 1466531)) (node (lf 1728707) (lf 864791191529979958) (lf 1728707) (lf 1728707)) (node (lf 7584161833) (lf 14965850160) (lf 7584161833) (lf 7584161833))) (node (node (lf 1206980094371930116) (lf 105564055535640) (lf 8560090972305744085012) (lf 1206980094371930116)) (node (lf 10994736874783047434250) (lf 981902372551442456) (lf 9002947960054632546364) (lf 10994736874783047434250)) (node (lf 61028331806791) (lf 117656066457686) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712130791) (lf 122608700407876) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 105564056027200) (lf 828760191729549348) (lf 12013756563)) (node (lf 33538930286629) (lf 85769423945756) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 936853735249412108) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958111) (lf 1099005867393450088) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 7822203192758487072784) (lf 9002857875967457067046) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 7822257252446690033710) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 111063492804644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326247) (lf 9002812823478508863496) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 990868890010042380) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 954858784151683096) (lf 8117414167024857743410) (lf 88859811120682653817520134)) (node (lf 7047094343) (lf 1116994970223116346) (lf 7047094343) (lf 7047094343)) (node (lf 16040911055) (lf 860288695843356722) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 89620667072540) (lf 8560136008302017871892) (lf 5301739535)) (node (lf 91277957943850287122169870) (lf 7084306414808068325404) (lf 990902974870536262) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 860268901815189512) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303956283625) (lf 1098986074036666436) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 117108525670533) (lf 119857706958938) (lf 990895278289027108) (lf 117108525670533)) (node (lf 31339772796951) (lf 954855485616848936) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098999269653250196) (lf 860280997248581652) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 6936642379230459625480) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 7822239221555506102288) (lf 8560090984400371990570) (lf 8117414155484147122316)) (node (lf 9224227824150619963546) (lf 9150539919346505515054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733455517) (lf 860280998456541222) (lf 121510733455517) (lf 121510733455517)) (node (lf 3391797) (lf 8560172030501967134728) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3416479) (lf 945837291111481364) (lf 1122313)) (node (lf 31338833174565) (lf 136347495333912) (lf 8560136028093227171896) (lf 31338833174565)) (node (lf 58829979639883) (lf 105561438552128) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577896691) (lf 1004406083345154104) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 92369916264488) (lf 8117504222524730900500) (lf 26939175854093)) (node (lf 62125695688721) (lf 864776894657495068) (lf 8560280156475442823248) (lf 62125695688721)) (node (lf 120410953392339) (lf 122604673875976) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315739) (lf 936859779543466058) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 837748699420622864) (lf 945870276460675108) (lf 31337759285257)) (node (lf 35737953558581) (lf 864783495753891880) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967255) (lf 909808494965243924) (lf 8120967255) (lf 8120967255)) (node (lf 3326221) (lf 1044909887320260616) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 9150512881256066826256) (lf 846774590507466800) (lf 1269911)) (node (lf 12685107357) (lf 100062001020980) (lf 12685107357) (lf 12685107357)) (node (lf 876645) (lf 945860936248999974) (lf 876645) (lf 876645)) (node (lf 3408193) (lf 6124985642184786214924) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3539279) (lf 7231871351402665394188) (lf 155659)) (node (lf 6510092321) (lf 783712100156669976) (lf 1044938474622779440) (lf 6510092321)) (node (lf 141300197728417) (lf 116556554731572) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047274567) (lf 1098983323848310826) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476770955) (lf 963859940119330832) (lf 909808493555744788) (lf 11476770955)) (node (lf 89464347826477860678582280) (lf 1116998268757737496) (lf 7674728343549600366652) (lf 89464347826477860678582280)) (node (lf 1810641) (lf 981901273442500692) (lf 1810641) (lf 1810641)) (node (lf 112434528969722038816768052) (lf 1004413780195098684) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1204243) (lf 100066497888310) (lf 936842186350477348) (lf 1204243)) (node (lf 1089973376418857106) (lf 927827292662120476) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 1004400582834143244) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105595) (lf 1099000918584492112) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 6715371526736136437776) (lf 9002812839971183280166) (lf 14698111115)) (node (lf 94300641436780481642561560) (lf 837765192095268910) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 67626206978123) (lf 105015306240036) (lf 67626206978123) (lf 67626206978123)) (node (lf 3473695) (lf 882780298319101960) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3408225) (lf 6936804511016068513804) (lf 872488965)) (node (lf 10773348921001831055364) (lf 927833887449874456) (lf 990906273405468720) (lf 10773348921001831055364)) (node (lf 14295801989) (lf 963870382258569270) (lf 14295801989) (lf 14295801989)) (node (lf 136355080093864) (lf 114355585286192) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1155211) (lf 117660831105048) (lf 828743699994705940) (lf 1155211)) (node (lf 12550758539) (lf 117656066375704) (lf 936856480001867844) (lf 12550758539)) (node (lf 131405666967695) (lf 119855089713242) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880247) (lf 936856487451033668) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 113260637323342) (lf 936846584397053988) (lf 1220629)) (node (lf 64325255864357) (lf 85770229383196) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 1004418175020449804) (lf 134704470319301) (lf 134704470319301)) (node (lf 2105473) (lf 6936606350433440595976) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 9150368766067990708240) (lf 936839987327451174) (lf 86322065875085)) (node (lf 94902964506261946789871642) (lf 7822284274044454305838) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555816989) (lf 114355585286180) (lf 53332555816989) (lf 53332555816989)) (node (lf 3244331) (lf 7674674271766769500168) (lf 3244331) (lf 3244331)))) (node (node (node (lf 882786900221427845) (lf 3539313) (lf 7748569336651822268428) (lf 882786900221427845)) (node (lf 100616656707719) (lf 95665028186136) (lf 7674728338052042227762) (lf 100616656707719)) (node (lf 7047012361) (lf 927847083871420480) (lf 7047012361) (lf 7047012361)) (node (lf 62129454063665) (lf 882810542271004722) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956875) (lf 981874339434151964) (lf 7674728321559367811092) (lf 9731956875)) (node (lf 131403384971407) (lf 756690505747988508) (lf 1044949469739221062) (lf 131403384971407)) (node (lf 62128917192721) (lf 860278797419986952) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153058410315284712) (lf 114362027737158) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 116558232961156) (lf 13087146080) (lf 936856480001851428) (lf 116558232961156)) (node (lf 65424633258023) (lf 92367298658344) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839151127) (lf 860285395295158292) (lf 5839151127) (lf 5839151127)) (node (lf 3285391) (lf 8117233999950018412552) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 7822257235954015617040) (lf 9002857878166480322602) (lf 221207)) (node (lf 35738222026781) (lf 981880382721572910) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 860288695038050342) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 990866690986786824) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2751602697) (lf 3383707) (lf 6936723450620822208532) (lf 2751602697)) (node (lf 26940786663433) (lf 963870381587218456) (lf 7748515317645549535288) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 8043735292514105196622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 105015709057080) (lf 16577880275) (lf 16577880275))) (node (node (lf 26940249612301) (lf 107214061436974) (lf 9002956945263654748180) (lf 26940249612301)) (node (lf 62126769446929) (lf 85768349843484) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410819158163) (lf 1004417075240370184) (lf 120410819158163) (lf 120410819158163)) (node (lf 70926889558109) (lf 1004423676739420234) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 84626873552489231146975240) (lf 79171279847440) (lf 990907372917112868) (lf 84626873552489231146975240)) (node (lf 35737953558569) (lf 7896161319033439420456) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120885273) (lf 1004417076045676564) (lf 8120885273) (lf 8120885273)) (node (lf 3522833) (lf 6789149491433807593480) (lf 3522833) (lf 3522833))) (node (node (lf 1237135) (lf 954842292282884112) (lf 1098976173398310960) (lf 1237135)) (node (lf 516155) (lf 954865381221548084) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1044957720237375526) (lf 942183) (lf 942183)) (node (lf 3522881) (lf 6936642381429482881036) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 7674611223571009454092) (lf 1138821)) (node (lf 105563922071696) (lf 954848888546885656) (lf 990899676335603760) (lf 105563922071696)) (node (lf 1153027620231151776) (lf 119854284357684) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 101161445556272) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 89619862257680) (lf 1098959680723877908) (lf 13624500363)) (node (lf 128105521160329) (lf 113257214492696) (lf 936852081955356732) (lf 128105521160329)) (node (lf 14832672909) (lf 1117009263874277460) (lf 14832672909) (lf 14832672909)) (node (lf 136355885498580) (lf 990896933999181884) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 5570256915) (lf 102265521045562) (lf 107756703318052) (lf 5570256915)) (node (lf 31339638579221) (lf 954848889352650780) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852499029) (lf 1004406080392364044) (lf 7852499029) (lf 7852499029)) (node (lf 2105535) (lf 1098993770618060882) (lf 2105535) (lf 2105535))) (node (node (lf 51129237069837) (lf 7895963147455695224848) (lf 7674674288259443916838) (lf 51129237069837)) (node (lf 136902151184553) (lf 95663954493486) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733439179) (lf 105015977410596) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227941) (lf 1044909887320358920) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 8117396131735627300876) (lf 1409392645)) (node (lf 30239724216359) (lf 92366493253656) (lf 1044956066809086000) (lf 30239724216359)) (node (lf 5302181895) (lf 1116992771199860790) (lf 5302181895) (lf 5302181895)) (node (lf 8255266891) (lf 120959097602096) (lf 8255266891) (lf 8255266891))) (node (node (lf 1187981) (lf 10939662360) (lf 8117396136133673811988) (lf 1187981)) (node (lf 1400973) (lf 7516979224) (lf 8117504248913009967172) (lf 1400973)) (node (lf 1071978771065200782) (lf 136347764326496) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 2039929) (lf 945863680263340100) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 116559172075604) (lf 882806686598234148) (lf 46732801155093)) (node (lf 64325524299797) (lf 783718700582027304) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510330671253) (lf 1044957718492545036) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658067521) (lf 7674476113383164837896) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386137229) (lf 864770297587728400) (lf 93463186374698) (lf 103914386137229)) (node (lf 103916399648939) (lf 9150449847353957941294) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 120959097602084) (lf 68725987057749) (lf 68725987057749)) (node (lf 3457327) (lf 846751501434454024) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 8560280119092047478796) (lf 4765048839)) (node (lf 127005338427527) (lf 102258474123288) (lf 9002920932959310135346) (lf 127005338427527)) (node (lf 860229) (lf 954868681635692608) (lf 860229) (lf 860229)) (node (lf 13577380161132323012656) (lf 936846585403932722) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11745222795) (lf 89620667662364) (lf 9002893894868871446548) (lf 11745222795)) (node (lf 1071961176664260750) (lf 7084333436405832597532) (lf 1099005860212703302) (lf 1071961176664260750)) (node (lf 50033618231379) (lf 1004400582565707784) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410315186360) (lf 122609640030278) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3691192343) (lf 136350381572208) (lf 1098986069003108388) (lf 3691192343)) (node (lf 100617327796375) (lf 9150404808059149271080) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060220809366) (lf 860290892853379092) (lf 122060220809366) (lf 122060220809366)) (node (lf 3350935) (lf 74770012209160) (lf 3350935) (lf 3350935))) (node (node (lf 778263) (lf 864770299735310352) (lf 8560172049193664806954) (lf 778263)) (node (lf 68723570860061) (lf 1116988373153480750) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 882796792805621798) (lf 778319) (lf 778319)) (node (lf 3391803) (lf 8117477194329896861704) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454789) (lf 3506559) (lf 6789167512429386874900) (lf 92918464454789)) (node (lf 57727112241161) (lf 864793387331960856) (lf 909828284765225016) (lf 57727112241161)) (node (lf 981897982089117834) (lf 963883576398102606) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 936849883938816056) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072136) (lf 117658683621428) (lf 91262686642212) (lf 82209907429036952849072136)) (node (lf 32439150206995) (lf 819740902410338332) (lf 32439150206995) (lf 32439150206995)) (node (lf 8043744303020015894674) (lf 1044940126038065160) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020102025499227422780) (lf 1098989367538212938) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3959660571) (lf 6198808649475800924176) (lf 801731996492890150) (lf 3959660571)) (node (lf 66524279136297) (lf 8043744278822639026216) (lf 66524279136297) (lf 66524279136297)) (node (lf 991317) (lf 990873288258060308) (lf 991317) (lf 991317)) (node (lf 3293461) (lf 8117315064743311228936) (lf 3293461) (lf 3293461))) (node (node (lf 1826959) (lf 963849492611383312) (lf 909828284765110320) (lf 1826959)) (node (lf 1564859) (lf 963875879145439284) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 860288695306485802) (lf 1892547) (lf 1892547)) (node (lf 3293509) (lf 7674512144379207122956) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 882782497342357516) (lf 1204359)) (node (lf 352291) (lf 85769423388696) (lf 114354578571312) (lf 352291)) (node (lf 614467) (lf 8322285620) (lf 614467) (lf 614467)) (node (lf 1108016365787996326) (lf 107764957872176) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9887580933094851559428) (lf 92369915805720) (lf 801722102230433812) (lf 9887580933094851559428)) (node (lf 127555698237576) (lf 116554675683352) (lf 7674755365147364638780) (lf 127555698237576)) (node (lf 1695823) (lf 9150566962934502342742) (lf 1695823) (lf 1695823)) (node (lf 16645005524) (lf 1044957721713770556) (lf 16645005524) (lf 16645005524))) (node (node (lf 12013707411) (lf 981890282822516800) (lf 115454224236580) (lf 12013707411)) (node (lf 64325524299827) (lf 963856089681149980) (lf 64325524299827) (lf 64325524299827)) (node (lf 7852433429) (lf 105012756267020) (lf 7852433429) (lf 7852433429)) (node (lf 2056383) (lf 1098999268176199772) (lf 2056383) (lf 2056383))) (node (node (lf 51129237020685) (lf 756683910557270032) (lf 846767994108870694) (lf 51129237020685)) (node (lf 136351858475176) (lf 7822239238048180518958) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029675210) (lf 122608700391460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162407) (lf 7231925392399170682888) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 8117450174931155845132) (lf 4630683653)) (node (lf 56628540203047) (lf 819750793317302296) (lf 7231952437086679138354) (lf 56628540203047)) (node (lf 581701) (lf 954865382027067450) (lf 581701) (lf 581701)) (node (lf 7584211023) (lf 127558314950704) (lf 7584211023) (lf 7584211023))) (node (node (lf 1286285) (lf 8321785880) (lf 846758098504220692) (lf 1286285)) (node (lf 26941189349415) (lf 8322416664) (lf 9002956971651933814852) (lf 26941189349415)) (node (lf 7583965263) (lf 14965850175) (lf 7583965263) (lf 7583965263)) (node (lf 8121032761) (lf 1004423676336767044) (lf 8121032761) (lf 8121032761))) (node (node (lf 83418980840614172431630340) (lf 117660831187030) (lf 1044936275599491108) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 819747494782468136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 81370236092436) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8657969217) (lf 666607514057605128) (lf 8657969217) (lf 8657969217))) (node (node (lf 6936696433977169445004) (lf 79171280076816) (lf 6789203553321033809962) (lf 6936696433977169445004)) (node (lf 138001260109995) (lf 927837188266770478) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839492374438441861204) (lf 127558314950692) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3195187) (lf 9002857859474782650376) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 846758097832935444) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 117653515960344) (lf 7231970454783723536440) (lf 8486322021408760414342)) (node (lf 663561) (lf 981890278326222912) (lf 663561) (lf 663561)) (node (lf 8255348851) (lf 1044940128856637490) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892968591) (lf 837761900606865448) (lf 7674755343157132083220) (lf 13892968591)) (node (lf 26941189333009) (lf 9150368772665060474908) (lf 8560280153176907939914) (lf 26941189333009)) (node (lf 102157552558725185994768402) (lf 882810539452432392) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615723) (lf 127558314950726) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159239) (lf 756683904919994384) (lf 120952453644324) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 7822284270745919422504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712789) (lf 882786897200971796) (lf 712789) (lf 712789)) (node (lf 3178765) (lf 882780298319003656) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 7896134284241535614992) (lf 8560199070791429079082) (lf 1319063)) (node (lf 68723570810909) (lf 864791188308672564) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 1004413778718703654) (lf 6510321745) (lf 6510321745)) (node (lf 3277117) (lf 8560226073697495678984) (lf 3277117) (lf 3277117)))) (node (node (node (lf 92368171745412) (lf 734172510832263184) (lf 7674611227969055965204) (lf 92368171745412)) (node (lf 31338833158153) (lf 102261024309272) (lf 1044936275599605816) (lf 31338833158153)) (node (lf 14027415693) (lf 113257214640206) (lf 14027415693) (lf 14027415693)) (node (lf 68727597867109) (lf 1044957721445335096) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 114908697043081) (lf 10939760692) (lf 91264163037220) (lf 114908697043081)) (node (lf 92487031319405306755432466) (lf 7822284264148849655836) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 860268902083624972) (lf 1744981) (lf 1744981)) (node (lf 1056879) (lf 990906280049344592) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 7600761199080276983824) (lf 91264163119142) (lf 6107389979)) (node (lf 66524816023605) (lf 981877085260431400) (lf 66524816023605) (lf 66524816023605)) (node (lf 794649) (lf 1098983322371915796) (lf 794649) (lf 794649)) (node (lf 3375389) (lf 7231889363602151653384) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 981863891926204432) (lf 1044936275599491120) (lf 2214830097)) (node (lf 35738222010417) (lf 1116998268757737524) (lf 35738222010417) (lf 35738222010417)) (node (lf 133056343589026) (lf 1004410480452206634) (lf 133056343589026) (lf 133056343589026)) (node (lf 3162443) (lf 76969035464716) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 1044912086343516172) (lf 155653)) (node (lf 6509830169) (lf 79173159616528) (lf 936852081955274800) (lf 6509830169)) (node (lf 96718788228421268019740704) (lf 981901273039798324) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564517) (lf 990885382885965866) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 864780748316999696) (lf 846758097833033748) (lf 2885787659)) (node (lf 57727649128457) (lf 981890277923356696) (lf 8560226100085774745656) (lf 57727649128457)) (node (lf 14832771269) (lf 963886874932985940) (lf 14832771269) (lf 14832771269)) (node (lf 68727329169461) (lf 1004410481660166204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 936836693155233932) (lf 981884785264377910) (lf 846770192460890148) (lf 936836693155233932)) (node (lf 837769598262853778) (lf 7822347314543632957468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995625029) (lf 105012756086796) (lf 51132995625029) (lf 51132995625029)) (node (lf 974943) (lf 1044957723055947856) (lf 974943) (lf 974943))) (node (node (lf 12550627475) (lf 702640715028725776) (lf 6789203551122010554406) (lf 12550627475)) (node (lf 66524816023593) (lf 1116985074618597416) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398278219) (lf 12818186276) (lf 51133398278219) (lf 51133398278219)) (node (lf 3359007) (lf 801715503818473480) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3342685) (lf 6789203536828359393292) (lf 1335443)) (node (lf 29139809902597) (lf 819747494782369816) (lf 936859778536783920) (lf 29139809902597)) (node (lf 1613893) (lf 9150449851752004452406) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 111063492804656) (lf 8121032745) (lf 8121032745))) (node (node (lf 9731940491) (lf 116559171977240) (lf 9002812830075578630164) (lf 9731940491)) (node (lf 10994736881380117200906) (lf 117654187327512) (lf 8560280145480326545468) (lf 10994736881380117200906)) (node (lf 100948774286038799349235726) (lf 117656066588758) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712130775) (lf 909834889686761540) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 981897979403911246) (lf 846774590507466788) (lf 14161240211)) (node (lf 33538930286613) (lf 1116978477548699676) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785989) (lf 936825694683004940) (lf 121510330785989) (lf 121510330785989)) (node (lf 1958079) (lf 5460866824533992112136) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 7895990169053459496976) (lf 7674728331454972461094) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 837765194645454894) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 111057050353700) (lf 1810525) (lf 1810525)) (node (lf 3424553) (lf 6936804508817045258248) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 1044912086343794700) (lf 10000375941)) (node (lf 100617059377319) (lf 963865983540641816) (lf 9002857882564526833714) (lf 100617059377319)) (node (lf 5436399625) (lf 1116994970223247418) (lf 5436399625) (lf 5436399625)) (node (lf 16040911023) (lf 1004403883919212594) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723147) (lf 819744752848519196) (lf 9002857866071852417044) (lf 5301723147)) (node (lf 91277957943850287122137102) (lf 7822176177757792567324) (lf 1098989367538040902) (lf 91277957943850287122137102)) (node (lf 7584096337) (lf 1004384089891045384) (lf 7584096337) (lf 7584096337)) (node (lf 141303956283577) (lf 1098986069003329604) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85771907383428) (lf 119859854442586) (lf 1044938474622779428) (lf 85771907383428)) (node (lf 31339772698647) (lf 981877083783725096) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1004396185324437524) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 7231790284410349322248) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615890572) (lf 819734304535265296) (lf 7231952432688632627242) (lf 8117414157133615890572)) (node (lf 9224227823600260169882) (lf 954858786836348974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 105014500917286) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 9002893888271801679880) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 990873288056274964) (lf 13745036271623)) (node (lf 22542605918217) (lf 8321925144) (lf 9002857885863061717048) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 1116998268758130752) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846332147) (lf 882810542673657912) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854089) (lf 92369916395560) (lf 8560226080294565445652) (lf 26939175854089)) (node (lf 35737416572945) (lf 927827290380206108) (lf 9003002014245277368400) (lf 35737416572945)) (node (lf 133605092925651) (lf 909832137216704520) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315707) (lf 945866978798223434) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677893641) (lf 864770297587499024) (lf 990906273405468708) (lf 1677893641)) (node (lf 31339772813353) (lf 7896134297435675148328) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510272537) (lf 1004413777510744084) (lf 6510272537) (lf 6510272537)) (node (lf 3375377) (lf 1098953083654012936) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 927820696397660176) (lf 882803388063301680) (lf 1269903)) (node (lf 12953559197) (lf 100063074762804) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 990896932522786854) (lf 942181) (lf 942181)) (node (lf 3440961) (lf 6272559594774731063308) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3162451) (lf 765688905688498188) (lf 286739)) (node (lf 10805813393) (lf 85765396856856) (lf 1098981670956531760) (lf 10805813393)) (node (lf 869299194305118368) (lf 117654187327540) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274535) (lf 105015306240048) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 981874338628845584) (lf 936830091722620948) (lf 13624254603)) (node (lf 101716168335497) (lf 105561438289944) (lf 8117450201319434911804) (lf 101716168335497)) (node (lf 14832771213) (lf 981901274516242516) (lf 14832771213) (lf 14832771213)) (node (lf 112434676543674628493180980) (lf 936853738470637628) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 97859890708516) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 927827293467426844) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 860288693293219852) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105591) (lf 990907379560972370) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 6862945479326081286160) (lf 6936804525309719674918) (lf 14698373275)) (node (lf 106115288719529) (lf 864786790262145070) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398212635) (lf 122607492284452) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490079) (lf 74771488702472) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 7231952416195958210572) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 954855485616750616) (lf 1044949469739221040) (lf 88255274414891845003001860)) (node (lf 116561454579844) (lf 963870383332311094) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638249640) (lf 122609505796144) (lf 15638249640) (lf 15638249640))) (node (node (lf 9731940485) (lf 119857706909720) (lf 7453313349478921994260) (lf 9731940485)) (node (lf 837765199679471754) (lf 119853210615832) (lf 1044942872669372484) (lf 837765199679471754)) (node (lf 1071978771065200842) (lf 119855089844314) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16577781975) (lf 936856481008582724) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 113260637421646) (lf 1044932977064558628) (lf 29139004465171)) (node (lf 64325255864341) (lf 783718697629237288) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 990896930777956364) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658067577) (lf 7231754255613330292744) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386186389) (lf 783705508321542160) (lf 1044926379994955814) (lf 103914386186389)) (node (lf 94905178124558541550665770) (lf 7896071250339426730030) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 122609505796132) (lf 68725718605909) (lf 68725718605909)) (node (lf 3309867) (lf 8560117987306438590472) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3178869) (lf 8117504218126684389388) (lf 1105927)) (node (lf 127005875314855) (lf 1116988373152940056) (lf 9002893911361545863218) (lf 127005875314855)) (node (lf 663621) (lf 7896161332227578953792) (lf 663621) (lf 663621)) (node (lf 13577380161132323209296) (lf 1004410480989077554) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956871) (lf 89620667432988) (lf 7748515297854340235284) (lf 9731956871)) (node (lf 131403384938639) (lf 756690506821730332) (lf 1098992666072973382) (lf 131403384938639)) (node (lf 14027448465) (lf 860280996443275272) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812360888) (lf 114355585286214) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954848892909928580) (lf 136350381572192) (lf 945863679390810148) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 7084369471799921393704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986667591) (lf 1004400583371014164) (lf 7986667591) (lf 7986667591)) (node (lf 3293443) (lf 8559955857719852957704) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 9150422809263519252496) (lf 882798990151155754) (lf 221199)) (node (lf 68723839311931) (lf 95665028595758) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 1004403883113906214) (lf 794719) (lf 794719)) (node (lf 3522871) (lf 1044909887320539144) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2751668233) (lf 3408255) (lf 7231871355800711905300) (lf 2751668233)) (node (lf 57727649128487) (lf 100062001020952) (lf 8117450199120411656248) (lf 57727649128487)) (node (lf 14698537163) (lf 954876377143345230) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 122607895101496) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 100066497314868) (lf 8560280123490093989908) (lf 44533509398541)) (node (lf 11215908654132681310224) (lf 85769423585308) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 133604958691475) (lf 945860934235734024) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727329235005) (lf 1044946177043005514) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 79172353589264) (lf 1044956066809085988) (lf 1269787)) (node (lf 35737953558553) (lf 954855486422417448) (lf 35737953558553) (lf 35737953558553)) (node (lf 794709) (lf 945860935041040404) (lf 794709) (lf 794709)) (node (lf 3178773) (lf 6936723444023752441864) (lf 3178773) (lf 3178773))) (node (node (lf 1564823) (lf 954842293356625936) (lf 846777889042399280) (lf 1564823)) (node (lf 516151) (lf 102262098051124) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1098983323579875366) (lf 942187) (lf 942187)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 9002776796880513089548) (lf 1204357)) (node (lf 1335331) (lf 963856087935844376) (lf 1044942872669356080) (lf 1335331)) (node (lf 1153027620231119008) (lf 119855089664052) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257831) (lf 122607894986800) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 1116982327450206224) (lf 6789203541226405904404) (lf 7453250302387237781643)) (node (lf 101166412513416) (lf 113258019799064) (lf 990895278289109052) (lf 101166412513416)) (node (lf 1613965) (lf 116556554829908) (lf 1613965) (lf 1613965)) (node (lf 16645005554) (lf 990895278490615868) (lf 16645005554) (lf 16645005554))) (node (node (lf 5570453523) (lf 1116994973108994106) (lf 4698013732) (lf 5570453523)) (node (lf 64325255864371) (lf 954848890426392604) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241820693) (lf 882810539720867852) (lf 6241820693) (lf 6241820693)) (node (lf 2056439) (lf 1099000918718709842) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 756683908678221840) (lf 8560118003799113007142) (lf 18143888187405)) (node (lf 105565532897448) (lf 95665028235310) (lf 105565532897448) (lf 105565532897448)) (node (lf 138003542139091) (lf 122608163455012) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260709) (lf 1098953083654111240) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 9002839847275296391180) (lf 2483134469)) (node (lf 25841275035655) (lf 1116985074618007576) (lf 1098999263142838320) (lf 25841275035655)) (node (lf 47834057990151) (lf 1116992771199991862) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 120952655151152) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246853) (lf 13087146008) (lf 8560117993903508357140) (lf 10537246853)) (node (lf 1548429) (lf 136347495694360) (lf 8560226106682844512324) (lf 1548429)) (node (lf 1071978770998050958) (lf 136347764326512) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121131113) (lf 1004418178778546244) (lf 8121131113) (lf 8121131113))) (node (node (lf 29139004465157) (lf 116554675683395) (lf 101159767834660) (lf 29139004465157)) (node (lf 64324987297813) (lf 783718701655769128) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 1098955282677751820) (lf 134705007206549) (lf 134705007206549)) (node (lf 8658034801) (lf 7748263089678137262088) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 927820693310439440) (lf 909820588183650346) (lf 121506572181645)) (node (lf 103916399648923) (lf 864786794288775214) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 120952655151140) (lf 53332555767837) (lf 53332555767837)) (node (lf 3506479) (lf 7674692286165279014920) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79187223900077411688054791) (lf 3342709) (lf 81367081975828) (lf 79187223900077411688054791)) (node (lf 6715398561535624495238) (lf 105557411659800) (lf 9002947954557074407474) (lf 6715398561535624495238)) (node (lf 565257) (lf 954868682440998976) (lf 565257) (lf 565257)) (node (lf 111225898279995991730552880) (lf 1004417078058942514) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 13892706443) (lf 783718705078321192) (lf 936830091722801172) (lf 13892706443)) (node (lf 1071961176664227982) (lf 7822203199355556839452) (lf 7748569370736682729546) (lf 1071961176664227982)) (node (lf 63228026216531) (lf 860288693024784392) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153058410180968632) (lf 120959097602118) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838921751) (lf 10939760752) (lf 111055641034788) (lf 5838921751)) (node (lf 135801968418983) (lf 7084387486198430908456) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 846758100181942292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3457287) (lf 801715503818375176) (lf 3457287) (lf 3457287))) (node (node (lf 778255) (lf 864770300809052176) (lf 936842186350706730) (lf 778255)) (node (lf 35738221977629) (lf 95665834033198) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 3440955) (lf 8560199052099731406856) (lf 3440955) (lf 3440955)))) (node (node (node (lf 756683911430455428) (lf 3539327) (lf 6936741465019331723284) (lf 756683911430455428)) (node (lf 31339370061861) (lf 954865381221548056) (lf 936849882932101176) (lf 31339370061861)) (node (lf 14027415749) (lf 963883577471844430) (lf 14027415749) (lf 14027415749)) (node (lf 9224480056519836713138) (lf 1004417078461595704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 119857706909748) (lf 828753594659684388) (lf 79724190736521)) (node (lf 32439284424723) (lf 7084387479601361141788) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929188018558074372242) (lf 1044957718224109576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020102025498824769596) (lf 945870276460675135) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6107144219) (lf 702640710196887568) (lf 828753594659766310) (lf 6107144219)) (node (lf 66524279136281) (lf 963862685677174824) (lf 66524279136281) (lf 66524279136281)) (node (lf 696345) (lf 1004423673115541524) (lf 696345) (lf 696345)) (node (lf 3326229) (lf 8560036922513145774088) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 9150548910053085855760) (lf 936849882931986480) (lf 8191210140627507527822)) (node (lf 1564855) (lf 981890277923356724) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1004403883382341674) (lf 1892515) (lf 1892515)) (node (lf 3342661) (lf 8117234002149041668108) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 76970511958028) (lf 1335431)) (node (lf 417827) (lf 1116978477548142616) (lf 115454224416816) (lf 417827)) (node (lf 680003) (lf 8322416692) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 107758515421232) (lf 1908841) (lf 1908841))) (node (node (lf 1206973497100812292) (lf 95668450738200) (lf 7674647256766074994708) (lf 1206973497100812292)) (node (lf 1400875) (lf 116555749425176) (lf 7748569363040101335100) (lf 1400875)) (node (lf 44535523139655) (lf 981902374833176662) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 1099000917242314812) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 105564055797824) (lf 120952453464100) (lf 14161191059)) (node (lf 29140480991253) (lf 981870487116922908) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045637) (lf 76972189859852) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023663) (lf 1098999263142862940) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 783705503489703952) (lf 7453331373773036159014) (lf 51131384569877)) (node (lf 1116998273120780456) (lf 819750796135940142) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8191345281055680184474) (lf 4698136612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211559) (lf 801715505160667144) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3506539) (lf 8560172032700990390284) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 837765192095219736) (lf 7674674294856513683506) (lf 88858040197222780681601030)) (node (lf 7047012421) (lf 963872581281824826) (lf 7047012421) (lf 7047012421)) (node (lf 7584210991) (lf 134153237332016) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 10939760664) (lf 7453331363877431509012) (lf 1171471)) (node (lf 61026184060971) (lf 136347764326424) (lf 9003002007648207601732) (lf 61026184060971)) (node (lf 5436465169) (lf 122609103093823) (lf 5436465169) (lf 5436465169)) (node (lf 136905775554793) (lf 1044942878508122180) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83418980840616371454885892) (lf 117658683834454) (lf 1098979471933243428) (lf 83418980840616371454885892)) (node (lf 93091568025198314593222676) (lf 837761893560385576) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364884) (lf 122605478903828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8657838145) (lf 666607514862911496) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117288054694580748428) (lf 79172353818640) (lf 6936777505910978658346) (lf 8117288054694580748428)) (node (lf 7010609527555859234970) (lf 7896161322331974303790) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839366271999406669852) (lf 134153237332004) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3227955) (lf 882780298453483528) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 882786895388770324) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 119852807651352) (lf 846777889713520696) (lf 8486322024707295297670)) (node (lf 7047094281) (lf 981890280205271104) (lf 7047094281) (lf 7047094281)) (node (lf 7852679251) (lf 1044957721042681906) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 864783498371137576) (lf 8117477200926966628372) (lf 7600842263877932630150)) (node (lf 62125695688745) (lf 783712105391308828) (lf 8117513262709334491216) (lf 62125695688745)) (node (lf 102158438002440724053245970) (lf 882780300131205128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 134153237332038) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 783705503086870544) (lf 127550328717348) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 864783493874843688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885333) (lf 1004410478975811604) (lf 8120885333) (lf 8120885333)) (node (lf 3244301) (lf 74771488604168) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 8043708236831480463376) (lf 8117504234619358806058) (lf 1319055)) (node (lf 11658900736126696718364) (lf 954863182198259764) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 6510321697) (lf 936853736994242598) (lf 6510321697) (lf 6510321697)) (node (lf 3326269) (lf 8560280116893024223240) (lf 3326269) (lf 3326269)))) (node (node (node (lf 92368641532038) (lf 756694357259911184) (lf 8560054943508725055508) (lf 92368641532038)) (node (lf 57728185999397) (lf 102262098051096) (lf 1098979471933358136) (lf 57728185999397)) (node (lf 1663173) (lf 1117005965339394126) (lf 1663173) (lf 1663173)) (node (lf 68727597867093) (lf 1098983324787834936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114909770817673) (lf 837769597188259894) (lf 936839987327189028) (lf 114909770817673)) (node (lf 102816619585683) (lf 8043645193033766928412) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820755) (lf 105012755988492) (lf 6241820755) (lf 6241820755)) (node (lf 1056863) (lf 990906273606893648) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 7822122127965194256400) (lf 936839987327270950) (lf 10537361555)) (node (lf 31339638497305) (lf 981877086065737768) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120967193) (lf 1099000914557960212) (lf 8120967193) (lf 8120967193)) (node (lf 3391773) (lf 765686708141637640) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 79172354179088) (lf 1098979471933243440) (lf 4362346525)) (node (lf 96716463925156082222497824) (lf 105561438289972) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852597349) (lf 105014769532970) (lf 7852597349) (lf 7852597349)) (node (lf 3195211) (lf 828739301008506892) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 747674507178983436) (lf 90119)) (node (lf 4362346513) (lf 1116971880747565072) (lf 945859281344233520) (lf 4362346513)) (node (lf 106115557171361) (lf 116554675683380) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778560549) (lf 1044940128319766570) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033271307) (lf 927831143100301328) (lf 882786895388868628) (lf 5033271307)) (node (lf 57728185999369) (lf 105559559241752) (lf 9002947957855609290808) (lf 57728185999369)) (node (lf 1712325) (lf 963886876006727764) (lf 1712325) (lf 1712325)) (node (lf 112434676557187077582389332) (lf 122608163536956) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 936836693155233928) (lf 100066497658934) (lf 93463186325540) (lf 936836693155233928)) (node (lf 1089973376620322978) (lf 8043708243428550230044) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327672045651) (lf 122604942131212) (lf 64327672045651) (lf 64327672045651)) (node (lf 909407) (lf 1098992671106433104) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 6420223621556246741008) (lf 6936777503711955402790) (lf 14698111123)) (node (lf 66524816023577) (lf 92367299149864) (lf 66524816023577) (lf 66524816023577)) (node (lf 67626206978131) (lf 6375735332) (lf 67626206978131) (lf 67626206978131)) (node (lf 3408159) (lf 828737101985349640) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7231925394598193938444) (lf 7158066364012550996100)) (node (lf 10773132748219717271556) (lf 837761893560287256) (lf 990902974870536240) (lf 10773132748219717271556)) (node (lf 6778691653) (lf 7896161326730020814902) (lf 6778691653) (lf 6778691653)) (node (lf 136904835915945) (lf 111057050353712) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731940491) (lf 116561319460888) (lf 6936804515414115024916) (lf 9731940491)) (node (lf 12550791339) (lf 117655261069336) (lf 9003002003250161090620) (lf 12550791339)) (node (lf 100949364644900102929465358) (lf 119854284406874) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130743) (lf 909834883244310596) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 113260637192270) (lf 882803388063301668) (lf 14161436819)) (node (lf 64325524332597) (lf 85770229252124) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206611) (lf 1004417075508805644) (lf 134705007206611) (lf 134705007206611)) (node (lf 1827007) (lf 630578717038575624) (lf 1827007) (lf 1827007))) (node (node (lf 85837127663780156267462668) (lf 783705506442493968) (lf 8560172046994641551398) (lf 85837127663780156267462668)) (node (lf 67623924949035) (lf 9150422825756193669166) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555817045) (lf 122609103093796) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162411) (lf 7231952413996934955016) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 1098955282677547020) (lf 13221601413)) (node (lf 96218610196615) (lf 981880382318559256) (lf 882803388197666866) (lf 96218610196615)) (node (lf 860231) (lf 102262903799866) (lf 860231) (lf 860231)) (node (lf 16040714415) (lf 860290894866645042) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723143) (lf 837759151358033948) (lf 882786895523250196) (lf 5301723143)) (node (lf 96218744414351) (lf 7895963154052764991516) (lf 945870276460675142) (lf 96218744414351)) (node (lf 6510223377) (lf 105012487553032) (lf 6510223377) (lf 6510223377)) (node (lf 136905641238713) (lf 1099000917779185732) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 954848892909928580) (lf 119857707090010) (lf 1098981670956531748) (lf 954848892909928580)) (node (lf 65424767508519) (lf 92365419610152) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839151175) (lf 105013292957716) (lf 5839151175) (lf 5839151175)) (node (lf 3227907) (lf 666607516339306504) (lf 3227907) (lf 3227907))) (node (node (lf 270363) (lf 9150404794865009737744) (lf 828755794622611498) (lf 270363)) (node (lf 1548349) (lf 963865984212058158) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 122606686961702) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 909801896486158344) (lf 3359031) (lf 3359031)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 1044916484390027284) (lf 22541666230281)) (node (lf 57727112241189) (lf 864791188308672536) (lf 882806686732550200) (lf 57727112241189)) (node (lf 12175328513094792527882) (lf 105561438683200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662547) (lf 882806688410271800) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175837705) (lf 92369916493864) (lf 9002947938064399990804) (lf 26939175837705)) (node (lf 62126769446953) (lf 954848888547082268) (lf 9003056057440805912656) (lf 62126769446953)) (node (lf 118211795902611) (lf 936853734980976648) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846119099) (lf 1004418179181199434) (lf 16846119099) (lf 16846119099))) (node (node (lf 3825410069) (lf 954842291477086224) (lf 1044949469739221028) (lf 3825410069)) (node (lf 31339772813337) (lf 927833888658145320) (lf 31339772813337) (lf 31339772813337)) (node (lf 991319) (lf 936853735786283028) (lf 991319) (lf 991319)) (node (lf 3457297) (lf 747672308155727880) (lf 3457297) (lf 3457297))) (node (node (lf 1564827) (lf 7896161305839299887120) (lf 97861232902192) (lf 1564827)) (node (lf 105565801365660) (lf 1116992771199516724) (lf 105565801365660) (lf 105565801365660)) (node (lf 827459) (lf 1004423674323501094) (lf 827459) (lf 827459)) (node (lf 3473729) (lf 666609713886167052) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 6567806579146423091212) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 819740897712504856) (lf 107756837699632) (lf 12953329821)) (node (lf 1153027620231151800) (lf 117655261069364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 122607492284464) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 89619862126608) (lf 990873288056373268) (lf 11476787339)) (node (lf 128105521160359) (lf 963883575726948376) (lf 8560172059089269456956) (lf 128105521160359)) (node (lf 1712269) (lf 981901275321548884) (lf 1712269) (lf 1712269)) (node (lf 112434676557187076642734132) (lf 1004417078730031164) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5570207763) (lf 927843788759089210) (lf 101158828245028) (lf 5570207763)) (node (lf 33538930286643) (lf 7896161312436369653788) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158293) (lf 1004403881369075724) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105583) (lf 1004423677276291154) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 7084306408210998558736) (lf 7231952430489609371686) (lf 8043618171440365453450)) (node (lf 136902151184567) (lf 954858784151732270) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 105015708942372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522847) (lf 936823494652854280) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 828739301948194828) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 963862685005709336) (lf 1098992666072973360) (lf 10773348927598900822020)) (node (lf 5839118407) (lf 981884782647132214) (lf 5839118407) (lf 5839118407)) (node (lf 136355080093864) (lf 115461539381296) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 10537279629) (lf 10939531288) (lf 7674674278363839266836) (lf 10537279629)) (node (lf 12684976269) (lf 1117012562409111576) (lf 1098986069003124804) (lf 12684976269)) (node (lf 999913480378728590) (lf 136347495825504) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16577781943) (lf 1004417079266902084) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 981901273039798307) (lf 1098976173398310948) (lf 29139004497941)) (node (lf 33538661720085) (lf 7084333443002902364200) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470319253) (lf 1004423672578670604) (lf 134704470319253) (lf 134704470319253)) (node (lf 8658067569) (lf 630578719320277000) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 819734300642934800) (lf 7748569350945473429542) (lf 121506572230805)) (node (lf 94905178124558541550665754) (lf 864786792409727022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 115461539381284) (lf 51133398294557) (lf 51133398294557)) (node (lf 3326251) (lf 9002839845076273135624) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3228021) (lf 8560226075896518934540) (lf 2617319431)) (node (lf 100617059360903) (lf 95665833492504) (lf 936846584397217842) (lf 100617059360903)) (node (lf 7047094341) (lf 8043735284817523802176) (lf 7047094341) (lf 7047094341)) (node (lf 13577380161132323209264) (lf 122607492448306) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 11745239183) (lf 89620667564060) (lf 8117450179329202356244) (lf 11745239183)) (node (lf 855780147877691534) (lf 756690507627036700) (lf 1098993765584617542) (lf 855780147877691534)) (node (lf 14027440272) (lf 105012487651336) (lf 14027440272) (lf 14027440272)) (node (lf 1153058410315284664) (lf 122609505796166) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116558702747780) (lf 136352529055840) (lf 990899676335603748) (lf 116558702747780)) (node (lf 101717107957927) (lf 7822239234749645635624) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 860288693830090772) (lf 65426781003847) (lf 65426781003847)) (node (lf 3318163) (lf 9002677715489687502856) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 7822284257551779889168) (lf 7453367404769078444074) (lf 778267)) (node (lf 33539064504349) (lf 1116988373153349678) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 860290894061338662) (lf 778331) (lf 778331)) (node (lf 3326265) (lf 1098953083654291464) (lf 3326265) (lf 3326265)))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 7674593213570546450452) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 100063074762776) (lf 8560172056890246201400) (lf 31338833174537)) (node (lf 13893197963) (lf 9150539936938691559502) (lf 13893197963) (lf 13893197963)) (node (lf 16846315731) (lf 909828286174543928) (lf 16846315731) (lf 16846315731))) (node (node (lf 44533509398537) (lf 102265520603188) (lf 9003001981259928535060) (lf 44533509398537)) (node (lf 1466419) (lf 85770228891676) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 990896930509520904) (lf 133605361377491) (lf 133605361377491)) (node (lf 14020102025499227619388) (lf 1044957722653294666) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1946378259) (lf 1116971880478343184) (lf 1099005860212703268) (lf 1946378259)) (node (lf 66524816023607) (lf 954855487496159272) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120967253) (lf 1004418175557320724) (lf 8120967253) (lf 8120967253)) (node (lf 3227925) (lf 7231871349203642138632) (lf 3227925) (lf 3227925))) (node (node (lf 1826967) (lf 954842294161932304) (lf 882806686598234160) (lf 1826967)) (node (lf 516143) (lf 102262903357492) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 105014769352746) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178821) (lf 666609715362562060) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 828739301008605196) (lf 1335429)) (node (lf 303139) (lf 981870486713761816) (lf 1098986069003108400) (lf 303139)) (node (lf 565315) (lf 7516979252) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 105015977410608) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 89619862355984) (lf 6936777493816350752788) (lf 1155085)) (node (lf 127555698237606) (lf 963886874261880856) (lf 1044938474622861372) (lf 127555698237606)) (node (lf 1810573) (lf 116556554960980) (lf 1810573) (lf 1810573)) (node (lf 136355885498580) (lf 1004423675799896124) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 10134659219) (lf 102265521143866) (lf 111055640854564) (lf 10134659219)) (node (lf 33538661834789) (lf 954848891231698972) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852433477) (lf 882782499154460684) (lf 7852433477) (lf 7852433477)) (node (lf 2056431) (lf 1044956072647655516) (lf 2056431) (lf 2056431))) (node (node (lf 51129505521677) (lf 756683909751963664) (lf 9002839861568947552294) (lf 51129505521677)) (node (lf 1116998273120780456) (lf 95665833541678) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138003407855819) (lf 107764957872164) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309861) (lf 6789203534629336137736) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 7674692288364302270476) (lf 4630618117)) (node (lf 56628003282983) (lf 92367298560024) (lf 1099005860212703280) (lf 56628003282983)) (node (lf 98531217821735768159698950) (lf 864793390553235514) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355992209000575352874) (lf 122610311200816) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 10537246853) (lf 136350381572120) (lf 9002839851673342902292) (lf 10537246853)) (node (lf 12617859212) (lf 8322285592) (lf 9002947964452679057476) (lf 12617859212)) (node (lf 1712209) (lf 122607492390962) (lf 1712209) (lf 1712209)) (node (lf 66528306077753) (lf 990899682979577924) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 116556554731555) (lf 936849882931986468) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 9150368779262130241576) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 1099000914021089292) (lf 134704470204565) (lf 134704470204565)) (node (lf 8658034785) (lf 8117197971152999383048) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730837) (lf 954842291477315600) (lf 936842186350526506) (lf 121508719730837)) (node (lf 138001394393267) (lf 7822347324439237607470) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 122610311200804) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244337) (lf 8117414143935113560072) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 801722100888141844) (lf 9597689991)) (node (lf 8486322024707362447522) (lf 113254932578328) (lf 9003001997752602951730) (lf 8486322024707362447522)) (node (lf 7046995977) (lf 963875879816708160) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161131920359472) (lf 1004418177570586674) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 11745222791) (lf 92369915904040) (lf 1044916484390305812) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 783712103512260636) (lf 8117504252211544850506) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 1004403881100640264) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056315) (lf 122610311200838) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 136350381604984) (lf 114354578571300) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 837761896110571560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830145686) (lf 1004406080929234964) (lf 135254830145686) (lf 135254830145686)) (node (lf 3260681) (lf 828737101985251336) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572614215221262) (lf 9150449830861283524624) (lf 1044928579018211370) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 1116988373421981742) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827031) (lf 105014501097510) (lf 1827031) (lf 1827031)) (node (lf 3506491) (lf 7748569334452799012872) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79174032212100) (lf 102265520676922) (lf 7231889370199221420052) (lf 79174032212100)) (node (lf 26940786647049) (lf 963872580610506776) (lf 945857082321059896) (lf 26940786647049)) (node (lf 14832771275) (lf 9150548944137946316878) (lf 14832771275) (lf 14832771275)) (node (lf 2007157) (lf 1004418177973239864) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 10939531316) (lf 846767993437601828) (lf 114908697059465)) (node (lf 63225878470707) (lf 837755300114546716) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206032956583854226) (lf 1098983321566609416) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1056891) (lf 945870283775557712) (lf 1056891) (lf 1056891))) (node (node (lf 3959644179) (lf 6862891436130552741904) (lf 846767993437683750) (lf 3959644179)) (node (lf 35737953542185) (lf 963862687556223016) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120868889) (lf 1044940126843371540) (lf 8120868889) (lf 8120868889)) (node (lf 3408153) (lf 9002758780282980319240) (lf 3408153) (lf 3408153))) (node (node (lf 1318945) (lf 981863890047156240) (lf 945857082320945200) (lf 1318945)) (node (lf 1564847) (lf 105559559241780) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 860290894329774122) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 9002677717688710758412) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 936825693676109836) (lf 1597575)) (node (lf 1368227) (lf 85770228695064) (lf 120952453644336) (lf 1368227)) (node (lf 1614019) (lf 7822284278442500816950) (lf 1614019) (lf 1614019)) (node (lf 8121098345) (lf 122608700391472) (lf 8121098345) (lf 8121098345))) (node (node (lf 1206980094371930122) (lf 10939170840) (lf 7748434233061047418900) (lf 1206980094371930122)) (node (lf 58827831894059) (lf 1117009263874179096) (lf 8117504244514963456060) (lf 58827831894059)) (node (lf 61028331806795) (lf 117655261151318) (lf 61028331806795) (lf 61028331806795)) (node (lf 7986667575) (lf 107764957888580) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 105564055928896) (lf 127550328537124) (lf 12013723795)) (node (lf 64324987412517) (lf 981870488190664732) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995510293) (lf 122604942311436) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023647) (lf 1099000919389798492) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 6715398548333900709904) (lf 8117414160427787976742) (lf 51131384569869)) (node (lf 136352328261800) (lf 819750797209681966) (lf 136352328261800) (lf 136352328261800)) (node (lf 9224371956933029675162) (lf 12818366500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 7674647250169005228040) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 936825693676290060) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 864786790262095896) (lf 9002839868166017318962) (lf 88859811120685952419553314)) (node (lf 4765294601) (lf 963872582355566650) (lf 4765294601) (lf 4765294601)) (node (lf 7449960527) (lf 134148203995184) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973575) (lf 8322048024) (lf 7674692292762348781588) (lf 1140973575)) (node (lf 26941189316623) (lf 6420223628153316507676) (lf 9003056050843736145988) (lf 26941189316623)) (node (lf 62128917192783) (lf 860264503768612872) (lf 62128917192783) (lf 62128917192783)) (node (lf 136905775554745) (lf 1044942872669577284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371656237060) (lf 1117010366271782998) (lf 103358791122980) (lf 83418980840616371656237060)) (node (lf 1499191) (lf 864783491727261736) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 860278798225293332) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018049) (lf 6567707497755597504520) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939732) (lf 79173159125008) (lf 7231925411090868355114) (lf 8117414157133615939732)) (node (lf 9224227824150620029098) (lf 954858784957300782) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492372788973043740) (lf 134148203995172) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3277107) (lf 7453367386077380771848) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 81368558370836) (lf 11208417415)) (node (lf 1384489) (lf 6442876952) (lf 7674692312553558081592) (lf 1384489)) (node (lf 860169) (lf 105560633245760) (lf 860169) (lf 860169)) (node (lf 7852679219) (lf 1098983324385181746) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 963862690173468712) (lf 9002920916466635718676) (lf 1187857)) (node (lf 35737416622097) (lf 819740897712701468) (lf 8560235120479169036368) (lf 35737416622097)) (node (lf 102158438020455122562727954) (lf 1004410478170505224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 134155384815686) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 79168327057424) (lf 134148203790372) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 864783494948585512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167513) (lf 105013293137940) (lf 5839167513) (lf 5839167513)) (node (lf 3260685) (lf 936823494652755976) (lf 3260685) (lf 3260685))) (node (node (lf 1564833) (lf 927820694518611984) (lf 8560226092389193351210) (lf 1564833)) (node (lf 12953559227) (lf 963870381587218484) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471084095471648) (lf 936839988334166054) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 9003056017858387312648) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92368641532036) (lf 89619861766160) (lf 9002776801278559600660) (lf 92368641532036)) (node (lf 57727112224777) (lf 1116994970222805016) (lf 7674755362948341383224) (lf 57727112224777)) (node (lf 13624713357) (lf 113258019946574) (lf 13624713357) (lf 13624713357)) (node (lf 68727597867061) (lf 1099000916973879352) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 720655664502898824) (lf 864791194952532022) (lf 990883183660941348) (lf 720655664502898824)) (node (lf 133603213631667) (lf 864776896805077020) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704933445) (lf 122604942032908) (lf 5704933445) (lf 5704933445)) (node (lf 1007735) (lf 1004423677142073424) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 8043483056850111528976) (lf 990883183661023270) (lf 10537361547)) (node (lf 66524279119913) (lf 92366493712424) (lf 66524279119913) (lf 66524279119913)) (node (lf 991257) (lf 105014500835364) (lf 991257) (lf 991257)) (node (lf 3440925) (lf 7453250292487068925960) (lf 3440925) (lf 3440925))) (node (node (lf 6509830173) (lf 1116971880478933008) (lf 882808885621522480) (lf 6509830173)) (node (lf 96718788228421268288241712) (lf 113256140750900) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258181) (lf 122606955577386) (lf 7047258181) (lf 7047258181)) (node (lf 3244363) (lf 882782497342259212) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p31354 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeae1f583aa875f0fac1d743b187d60ec22c8c5cf0b2112962e984a48953174c254446588361192234c41b08d1137e20e84dea5df1464977442d883e10b29d1c21f27454e9e21193a6a6e708249b953898c6a4e229bbc21126ed4d863399360a65f105c997534387d64d0a9a4c5d526910b461fb82d085af0fdc16b44b58bb212d22cdc5d50b3511ce2108472a623088c98844af8bb212ba256c5d9095912ce2ec84b286b30fd41ac435d87ea0d721afc3f506bd0f161f983c4877f0fcc1df43bd87e60ef212dc21f04b5095e10f825684bb087c12e430584460c12184c223061113e621184f889e7108c2794255843e09522abc5d70aad15562eb855486af0fd41ab435b87ea0d6a186c22306190c1e11183068617088c18542ad84420ab227bc42309ed15462eb85508aa7175c2a9440f87e2103a208c3f1082110361f8840c8b4717542d1459f8baa167a2cec5d50b3916862ea85a089e3108c278532b8bae4caa99fc223267d4cd61fa93348ef321643bc42d384aa096c30b82d2a79304740a653c7859e035c06780748f0f1e1c0eb53c58be21a523d2c8590f491f2e42c87caa78706040dd53c1841e104a9dfc77310a54ef639482cd03e94eee06b80d3004d4ee6847920903324082981c18926054ede280851b0a2e43329dac50f25711e0e3f68782885b010c21653b38aee15bc2ae8aa4a7634ec49d98a2906de28929d9c38706ea2d329d8c38906e60e1453353ad815e070a7a5d3ad1e9606740cf8f249e973d2c0cc8f36a75f185431553ad9e863cac0cd8fb6a757016c0208074984b434c28192ba96a743bc95e850d25d129c65a98a70815305fc05481ba87830fcc1e047af8fbe1eba5a9cc2507060db45a94c2596c20dc46124a7194e228d41b58a8aa7534c2c97984d319414e9e08e84f6a74b4e849d1c05b04b513c62ea85d709e14e8630c86170e514e7e15383be85f3087417c4bb385c62eca27ac42309e91d6641387589027087c30a82568f63204c3d8539d81820b121e1c3f307854e6e0c081c0a7331cb433f86f0a72f0834057810485ab0fdc16a539587e2083c206539385a24e4632285faa71f086c04282a49e533ca47c380e9202d3ca607680ef1e512fee84181651f0d2f9e986938f17f62f6c1c38be697f70db41ba8bfaa71f4c345318a5106de29529c6c7150e161b4a9c5c3f30cca19a41e25319883618d498c93898436022415253878d36199c29d47f3904e1fca9c2c10f00720cd4287932d264e04ea3b9c8270ee54e0e1c4868aa677105c0cd932f26761fd43bac7df0ee94e062f886e8a6ff132c39c937d8c7a20b442388450ca54dee31e83ef05c60304161537990c2218c4215377819e04129bac73308014dce2e687390996177a9b8c21108254dbe3d38790a6db04243b6536b8d821b24394536982ca146c09d47b981120a8a084c85b0f71040e08481dd0205268616e82e713414d9e9b3827b04de43e29b3d18f04ca44ca9b2c27704d643e29b1d11304ca45e29b0c12709f10d361f6834ca6bf1594550534b804e4c4c180835aa68b0fa439c934526961f849aec86b0f614d6e415935990c61df29abc211019e041a9aad11922fa09947c74259843e096220ac3f10e7e0e3c20a535387e210529a8c6c70c554d3e1088108a69b18f416e8654a69718f411982c48963176406d84b0a6931b8c274859ea68f1fa4417c831105d4d161f6836b041610129a1c6e102f60eba9a0c5d507e61b9c394533f8ce6049c184533d819e071610880fe8387070c0ec81c4a6770c84291810d02791b56300822c8da31b5438686d0a67306440a2533784f24bea99ac6b102be0d6a999c19b01414cc600c801300ed08ae01b821b0c0e08aa997c6030076148c214532d8c0a0cd4117532b8d62057c2aa5329827a4c9e3ca8771907e1dc23fdc7fb10b61d6a0a7c19b014505260ee81db05aa1c741ae407f829e00540a4407d80fe004403e5325a63e0512991c1690d7225ba990c5fb0c921994394531f8232045c0fa44b18c8e12c298ec3f705a54c6e2ec864709694c2611193088f47176425847538ea61e8a409c86b10811fde42d87fa8f4f216c3d347cf8ea61f3a3a5c74b10251efe3a587be8e8b1d143fb47bb8ffe215c408479d8f3a21743dd531988ce200e3a787ac859f0fdc167474f8e9e200a3d4c79d10ba1ea23cdc85b0f354c5e20f842c8f57215c3d55315905a1d9e423876682bb05640ae8026a627056c0ab802688270fc4209440387d2100a988c11b06114c3e0388073004d4c36986930f07020da4533530fa61a30941b38a8aa61b0dec1b1837914e14c2e2b8856f0ab22aa2984c11b0cd20c22983c1db03c6070200fc21f003e17cc12e530583ba07940e052ff869e0e6297dc21704554be610f85f105fe097291fd23f25fe4bea920d2f924820c3c191912aa48349041889140a5ff4bfc8a3831124894c0e389870b05560f0a91fd23f064e0c3c191912ea6031c4c385818107814bfe18a832b22494bf6888831f23c54bee97d923fa47e0c6c1989122a47f44f418b923ea5f744c491c831f24c94be691e9137062e497a97bc05d00be07d297ac2e105d626aa979d2f30ade157464c52f39952156464d52f1808a0532977c4ff0a2243a2976d2ed25de00ac0178fe0a5df4bb479d80351e494bb6016803300723c9a975c20b0801) (ReplayFast.packedGroup 6 0x51ce2bd857914392aa62bd8aa8a8e315845174a1f8b52287aa37c6dd27b12aa62bc81258ac22aa2090c125024207d2a36c04300f551ae2718550a8d301040a354678026006403d546584060f5c39983790801518e1f9818103e9518655e85a9155d0d4e97c8352816f171c05b817d004d31f625d8c7c990312e464049e393c632bc50184c11901278e4f184cb098631f24f1c9ff097e278aa2fc64701b612ca9e8c0d527a150d60aa9434a8bb06c498f53a5a88a48fa98cc7d30fc54c5610593a48eff19a434b40f1a62a03c23bdc73904124c620d0c4e30aa903960b983eb03f603940d080e301ce1d463aa877902d503963bf877b0ef21d44072816aa89f513c0c38304a873191ca1c545b859e07ac1af544fa67e513c1835459839605aaa2bc12f03f2068aa2ac6dd0de5514e1718ada8eef1f4c3bb5425a84a068aa28c31f1f29513e338859ea89b010403b4807900e20b2a25c0bb07c64e6a0bec17d028206f2a24c2f12685511e17883aea6fb0b8c9be544182aa5102a22c11b0609510e0af8556a88317441f5869f05e20d343e6883aa7b31cc49ec543fa7760b52a19d43309c61c542cf543d884610842ce543b85e2478aa1cc0db05a950de3348694a86b1a7c1a6543389c616742aa847102b950c60208077285f006c0a240d781ae01daa16c685026e43baa15c1550d3e20daa14c38d26a61c34387941ca84f1e0c0d254258f021f5a434c1730dbe21a40d254238f061bc23bec5b70ef95086154931ca83f07942d0541d848a0b540f5835ca83708cc1b2917490530f7c4145419854e4da606d9368a8030fcca00541780824cb401354159f6e467c1329142a82714dc98b539f84164e7aa08c11b02950bf615582fca81f060414e83c2a7eb3f6c7af82671ee120ae40d882aa63318ec0619318905320a4153841303b207749fa540d8e2e4f7217ec2fd004d502e0be817f261d4fc60b993f0a81305f40bf8026a7e30f4c9f85407830607021a9c35306111dae420865280d7188c035876aa80b1ccc1e693e2a8071aa439446418c82129aa00c6e5078219b63368728a7ff1c3c16a53f783024fda9fec0c10c7a4c629fdc6630d2d4fe61ec873308054f960fd934d07a64f929a6c5b70e62177a414c2a70e161c3c1e181e527b91d9e41688450ece20a49ae82e9018218f49a6885d04e603ca9bfc2e326fd4fde15393f5a7ba4fce38b83c2a7e31b7c1d853ef8e66100c9f6c6f327d720fc3f153d383064f4a05bc0b7028606f29b1c73926c64dca9f4c7990fe91d969ae8764a7cf0ad408140a5815a029401353e58dbe16dc39893628953030c254844b0ca94f8e20193b101e14f86372818506060f129e5c63d05c24f2a9efc0cf27bb0a9c98e53cba7964e4c3295359a6b21e1a434c6f30f071e0c43453db819e4e5a9ecd3630bbd4f5e30a8258a7ab1b742c753d388da16829e8c46f01294f3e0c686e70b414f3609881a28df71c742ab465781660412328c6570df619429e5c1fd277b1cec20153b18ed21fa29d4c0cf26394e9639e8402a73f1cf42019347a68e177a9cec8450ca94e4e3f5884aa70b177c9bac82f10914da6323931c98331904162476b81e61dac32a4a6394c615ec60c53658e961fc29b1c6f3269720fc415534584e6447a99dc0b103794cde3d7878ca65b015c02c81f4906f075c41b531981e2194c3b5c76b10954bae8898603224120ce3ec8832984b049c339830a94e30fdc9de49a187ea4d2a169c21f05a521d69d993a890e70fdc9c94871843e4e92437d3b7184921b69b2936290d700b49b4486385ce4d120a7c033029d2186044931890bb0fbc9ce485b87ee4e7a42cd3b114e1215e17489a090a30fa49ba4847842e4e12418c03b26751ee631a87b88293077c0a4482780724cb236ac2170da920763009336844f085c113440587d21012161c3ef05850a8610d82a0854b086c15242a384360a8a235c41b08d5177e2e685de84870864121423f843208fa120c219048108f610c823c858b0fbc16244678836119a1d6c3eb075908b610b822c8453085c114422f842e08ba17dc21d05f51fb61f492ea88030fa420043ff87d20ffa1fec3e907f910a620b842889bb107426e4437883210da26cc41d09b1138620e84e089b7107426d458f8b9e163a253c5d3094d1e163f687848fd71fb43f547d98fda1f623e6c7ed0f991dae3f6876a83af20c40eb478190621e02404c83110111f7e418881c8ed320c43b4400f8fbe003a3eec7df0fb91e663ef87988ec71f7c3b1474d904e1d323b0c8270ec12056413881480ab211c02a4845908e2112403c847100d1ece42387b28f8b21643e2483f90c6218240dc86310351f4e43187d28f87218c3e1475190d61d423e8c86b0fa11f1e43587c6907b20fc4284823907e208a3edc83f0fb5208642b88208fff215c3ff47b790ae1eda3aec8570eb9206642e88188f1f216c3c7474390b61d0a406c85b10191c264388708907721d4384483990da1c2241bc8730e1120d643787088c6f20f431b45ef906e17ba3c7c8350bdd1e3641d85ee8f1720e42f741d78f1a075a3c4c78b03ad1e163c781d68eab1e240eb47518f0a075a02ac75500a9003e3a8800e8e9b1d3400747498e92003a3a3c747001d1d0e3a1800e8efb07fc2e685df1056218c3be81730346218436f86f1105221ac3e88321075d)) (q (ReplayFast.packedGroup 6 0x204c14787130e420fc4991c6cf17cd3b761fa884707ee204c12f828f05223b74a998605264654c466d8ce119aa54d4195822d0f2e1fcc21484390a3a339c2458ceeaa633b74a99860507ea211c1fb881304be00bc97d9533005e4c8c76e8605108e0fd41fb861504ba006c00887970fe654fca988428aa7f1e5c3b0802f1d3e386c2228eab091e3454073952501394c8e76e932328fb1c4c39083f5108e0fdc409828f0cee1b3c0f682910aae335435c8aa928f94c8ea9e87130e420fd442383f710260a3c76e86770d9e077c14881f1091203fc2248e6b1c424c8c68d553d8892116c765553b87e22f9aa99c84707ea0fdc40982911b3e11246634edd87ea211c1fb88130522185412e95332a7633dc2248edcaa77006c0088537029554e61f983f72a4154cea99884707ea0fdc30a825d00360044409825f051e0a446cb8cdb1cca386c761802f2612392c18882270f2e1d8466d8145032254e405d8d14aa73039ca92809eaa671154a995537887e11447655533aa66211aa9ac03d0062331aa99c3f507ee204c148843b19c154c627d814aaa5f0c44a808d4a861b0fcc1fa8de3061a19a4789552d87ea0fdc40982911b3e10fc663552b862654046c55529821a043c6c58de31b5d549e359868aaa4b02140438df929f23a92a91cd8501ce33f2a90c2ad056d547e037843f2a3b38840738d1aa66f18d499b9388aa371e9c1525519887a115c6705517aa02396aa8ace9f0896336aa89d5130c0217fc6cb55139d7a181c6dc47558f961d52a88c2eb05c62eaaa87c7f10cbe20f434554c1a9822ceaa86c6cd2a171adc53155099b7210f46cf55078cce047429784f4aa0b0a34a58550384be0fd41f89503072a39e2a81c27904fe333aa80c3f307ea0fdca7fc307060a17c400d825ca9fb0fcc1fa8ec31b86392a045c08b055953ee042809ca9f30fcc1fb94f781260ab2a7ac63508cd53ce017802d1a713bde24e8efb0b0a3bdaa78cefb0336359aa77c0e701d238a2a76c57d193153962fe832129c953ae2b28ca8a9d3181418f822ca9cf15ac2be89f093eb27d44b7856513fd4c8e0739322a9cb197c6f654e38e9a1e5aa70c725096e07c42598d311a363484682849d0c962782a6fc71b03ce14ac298859ea9bb021c6f454db811218d423453bf810e02829c1c7f3085137b635a851b0d1537a63cb87610141378e1f983f51b9f049c339830c9b97089c6e4cdd701390dce32f810d06e60be43e081090ee621349c1813a86e70dc41b98d7f82764efc3454847908e35fa6e2cbf905be2e526e1c669060d2fbe1e58bee9a7f02140504d01836a01fa665c0210295211e423825f1bc63724665831d06220c5c18f8d3f1b96373c6f68dc50d8e37a43008dd10366340401a92fb1b86375e3ae87929ba30fcc1f883e69b870fcc1fb8191036634040508081010a0ab46e14dc59bc637246658311296a372a665cdd7108e37141498ccb005e378c6e4825f1ba2536c35986c71bda181432f94d30459536e6eb94b587ea0fc41cc4dd1a9b637446eb88471b8a0a4c665802f04be52d4a63c797044d52d627d8773299a211c1498ccb07ea0fc469f94c710d652d41cc54db9bae211c6e2829308aa332a6e2cde91b8a114c6e854d9836a4bc2a6bc6670d3152de5718ae1079a2bba6eec6b514c537166e28de903e2077c24a84871a02377408280ed0c9626f2993c03902764c9c1164de58cc2045426e4dd79b9652dc6f28dd10876375aa64c11d02953796a64842d262e332c024816908b634fc52c8ddd0a2a12146f254c98e36079c29b85310a5634fc6f2859f02ce52f652f94b994ba16a453254b787ea0fc46e58be729671c4c39086ce9bc7211c12f83f307ea0fc4183933f288a19a46f18d3f1bda143c19a80390c0a08b43ca883d29921acc1cc8be71b95211e1f983f507e252f46bf94b71b920c1c99f9445296619a46f18d3f17b62cec6f68847070652e2a6ac22f29a71a2ca5dc83d0f2952de6bf83f507e252ec1fa94bd07e22f6c59d83f7296d53460c883e6a99f14dca66c049262d52dea5b8b88a97b0fd41f883952979532e32f868aa9930fcc1fa83070cb219a43458deca98f0fcc1fa810b021a0c146e454bda97a0fc4a608dcaa98b199c9d354c38ada2d0aa60d4c106d60dc452a54c194460db459f54bf87ea0fc41ca54bd9afe52cc6e483f507e252ee18894b9872a372aa5bc2d91b8952ce1f983f5296552d63638deca9670c1ca2286691a7e37b419a8d7ea9630fd41fb94af80b60952a56c3d710a152ae1e681550d3e0bc41b1834d10a21f1c3f053e38e76081c17593e2a953088410f82d08cdb19c433654a78dbe1bcaa52d0af250e0cd489b5421804e4eeca1054a38072089aa50c2d5049217ea320c0c90c81527e058820d038152760c686e70b3d526e06580cd004d4ec69d88404a93305cca4bc6df075d5256357835ea9271cc42d485dea9230f94209548f842252361c99482834b16dc0d2548b8f961f52a44c7d310711e363cc878ca90f488421f921496e316dc5b8548584f6447a434c5b710d14d2e9a586f4a9071cfc9a9486987a621a2a40d481290644ec13b91faa9070a1413f910ea9033e1c7d682791ead51fe2d885af192932062628c809617131425c8b0aa8fb51dc55a547ba8ee2ad4a3cc567154951de2b4857f194151d62bc856d153d) (ReplayFast.packedGroup 6 0x34e42918dbc837306e41f34d9f99fa367c6d783f307e214441f381b91b6536be6c58d93061e007c1a083f507e22f6c1fd8d8497b30fcc1fa83f117b22f6c1e58ade9b3f362c00f834119fa0fd46cf8d391d7a2f746c58d9f19fa34e475e8eab06c21c4c1fa872107e24c8c00f83410a5e36bc330811505f21f0440a8ed18ad2137275ec3f307e20c3c6c981b307cd3aae00f834107ea294273ec2072809367e6cf8cfc9cd708fc2f582f89b3f36146c58313003e0d041fa83f70116360c15d8b8899db33b467e83f307ea0c14a228307004219a415a83f307ee0ab46c18dbd1a72007c6c983331b3e380615d8d849b3f0fcc1fb83f117162e341e68b969a471e6c1204ced85de33b4303860529f933b6691829f19d9346e1308d0499db39ac67686b3007a378c00f8d1b0a460cd499787f50fe21e6441e822d0d16098432e8e2e9a3700f400f851908521fd43cc8d5f25f6098471e4ced9bc633b428685231abe3c4a676c03d1cfa346c7008d1b007a33b41f983f50652367a68dcd1b003d39f61fa83f1072e00f412f8dc29cd7378c6b68d5f1af6142c6a3803d003e09846e14e01866a08b43cb87f3265d370e66192fa9b3f370c73e4d5f87e60fd46e14d23853e378c177801f1d62356401c8d5f1a46367c1168dfd84c2386a6cfc65d0a1e043c3c887970f2a20343b9883d09ba04ec2b5868a9abf0cd4a7e4d2385de53f214fc3f307ea511211dc23b053e1e3a68dc26104c63842676ccc30459335635b868a999b14342144cc3a7061e5a423cdf90bcf0aec70d408b87e60fdc045430d810e1614234401f8bce12542f38ced061a1c940f881df07ee0fc4243847d0966041400f8d1b1a463484a708d050c96127462582df1775007e0f885e7090e11f42488d9f198633b4300884707ea0fdc00f821f03ce3334a58805b0086097c97d87910f2e1fdc3b08cd5012a009c6af808529f634fc6fe8ecb1dc253c431a811d08d23bdc2334dfd810a03b47108e6b1c49357e6768dfd0886380266ac5e7090e12446cf83f307ee0ac41568081013a02846af80ed1c66067c70b4ccd8bce121c0f881df020a11f46cf8cc319da18041f983f719aa09fca7792fb0f2e1d84a7d809d199a368e04082ac9abf3bec0cf8e8c999b33b46fe844b1999179e6768d5f00c6179ca8a4d5f9b3e330c6768601108e357c97d825f2962546466d4d5f9b46367c6618ced0c02211c1fa83f70f2e1fcc75584292a32113c21e805b1d9609742f884fb0e36079c23c848b0b423b54282851f1da24e9c6af4eab8f2e1d844238d1519b6549402d809d0142386c06f80ed1d56122c75b819b289a35626d1cced1d7a368c74f4ebd99da113c21e848f1d9539e621e8e209cd718d424e84669b3f33b46618035007a367c74f8d151b47123c2218eaa9b3f33b46618035092a121c68d84431a4533de0b3813a99db33b46cf8cf699db0c344238ced2a0a39e466183112a2d367e661830d007a00d475e84951a6133de4238ced2962097c1868ed91986089c67b8d31092a123c75e84391e0133de1868cf71c0e021466180351c721e443cb87f70ec21fcc04e80a101da3c0424384790916544c75e8eed1e2e10a431a85af08d133de42383f719da0c34a828e79296238e412f8cc307e60ac415682b31d3202046988323006a089c3cb8761013a02840768cf3833e3c042458f1699db0c346798ced061a33dc76c8cf30912367a67bc30d19e6368c1868d3119e633dc7358e070c6a3bb423e8cec9cd7330c017830d07e60fdc15680811c7209dc0738dc99b924bea6d1c30d1db2544c2438d9f888a3c0267bc30d1a62330c679802f19ee4bec13d950299ef0c3476c87910fee179c75e848708fa3c04776849d010e119a676c5e71d79334624a8e1a99870c346688cc31b72367c6cb8489088636a2672cd0329f23482670c75b0fee119a66ac1f10e4a12cc6708ccf19ce339432580ed093a2782668ccc3061a1c940f881df1b72367c6cb8cfd090e11f42598da91b4612746c281050c9603b44f048638192218a661c30d2a111d5e17182eb147d179e1868457087e3b62186c84707ea0fdc409861505220a3c12f825d0022013476e830d1b3e331c6c78d3929e6058ca94952b0bce1d5c3b8813b197e54b46cb4cbf89f64c5a2f3c06f087e1114a918d97091236a2186cedd108e0fd41fb861504ba0134409825f051e0a446768cf719a2181c1138797061a3564661951d1a9d0c364238edd07ea0fdc409828f19ee33443028cd50c0e179c1488ced042e185412e801b009a097c3c887972a660c3466d8743092a11f465f808719c933561fa83f710260a3c1488e6b19a933dea808cf71a9e0c747214cf7865254ba668c3f5108e0fdc40982911dba33b412f8cd1045933b601c94f319853346a3e8edd108e0fd41fb861504ba0044409828f05221e5c3b9951f19c2330c01c8cec861b0434087830d19a133b667b8cc319aa10ec66d931709f614ac67681672a61547e3cb87f30eb23b7442383f507ee185412e804d1026097ca798e6b2a6a10a421f95371abe058c28f951f091a3b52a9ac8471dba1e5c73583f507ee204ca79861504ba013412f9533aa3a112474f551d8eb254f40b48449091254740375531821e04ea735c3f51cd551f6a3e953107ea211c735c3f710260a3c2248e6aaa6319dc1fa884707ee))) (q (q (ReplayFast.packedGroup 6 0x1d1e9c18d791e32175450b939d036634cc7aa8f23032229dc2ec8ab1117622fc54a8dbb063e00d472e93651e22135c2c28eef08e602040498e091db634fc21a8746a73b3c647aa8f231d360cc46dd53839e323c8c7aa83351b754d962eb85d51cbd370e01e8dc2a65f0d7c1cc4f3b8e221c7c79d86cd1e463c642ea932f28c24d942d4867f14b94d9673d871103c229941bd935315194cbe55b932394be19fc55a4f3b9e764c8a50bca17265e2ab42db8ab0a65f16ac2d88ab6a6473c647aac5d529793cee73d8f3b1b760c8c19483111d3635e472e866902360f8c1854f3b94ee3cec6dd4f3fa6a64c3279dce7b065235e403f852f1e5b3c4477dc5471db529de2eb8aa514ee1c4438f86d315513bde9a98c569dc313c47884edd9dba10123a3c75d0e8d3b6663984bb193d31d625c8c7494ef175c55385d71db228bc55285d9151e1c8c38884bf0e7238ec17482dd05ce25a45228a8326e24f7c53b4edda73a1f9a76cce3b0bae2a942ec8a8f0e4607cc38881e1154e12fc39c8edd1a663b6467a828d05aa29141708a8308260f7c53bc3e514b60f1c53b8a150efa2aaa76ec5d90bae2a3c5528aa7097e3c142ea8aa3091a02ec78c85ab14293b6604b81f30bae078403180ff01ce25a2768c20b0e7a1b742d483d7295a4fac3784ec38d66175c2be94769c0338046994ebd80b601ea75bc2bb04813ac608e84f89cd70d3c1ca4e658ad63032279c5d70baa13ca278c66709e113ce08e84f29cbf108c9b04e47836e1722721c3350459380621e8d1e9bfb1cc437a4df7962e37c62d48b109b471b9c0c683c29af7087c14b4a1f8b4a16a42cf8afc942f285c50f8a189ae314ac2164d53a9ce27d26a7c773102a04ec2b584dc9a97014c1204d2d81da0272694c7d3075d3486690831f06423cea690cf3f066a3d523c4c5ed09bd1dc63b8875e80ab01543c44d1b821e066c2c28d3f09be20343ad4d0d8c6a021423488050f5e1d8c3cc82a3013a0b6c97d4d09865e0664994822e9a07021c04e4cfb869e096a672c34f0611330e01e822e8f7b00d40178f2c8b270aac0c483bc800f181c01e8d09000e0c5c1888d111a1a0bdc69685110b26370a2f3c607007a4bea2c9c3f507e2097c1ca42a1a6ca10a211dc26125f5001e15080071a220bdc696859319ca144411d45939a5a1c6c0f384610b42531469485051d790bde1f983f1036e0f9a003ceab000e15cc2298a630d8e34c2003c03d0c0e08bc3c887a702121e5c3f982f71d56164c67287f70f36007c686834104c61ef417c85ed0bd6196433082431a52001c2f347bd803e002c0048115048634a42f486670bcf4e9c2c184688b270e8c9c48d210a2213fc6968d290cce164c9d344178f2e1fcc1cbc03d0c0e10a217bc4fb085106e62bf8b248117367c04581b919da0bdc1508d531a960cd472f42f789f60a84303803d08521fd43cc8d03072e352a150c607007a13ec700408b8372367c6768d15056a392c00f8d5905ee0d04732810d063a00e47408417045e178c2f2808b1bf20e8ca5182fb04661ef43d582a0882f3a047258d59021a0c7401c84fb07ea0fc43c887970f2a20343b9883d027a04ec0ce8eb7082e3b0c1cc86050cbe549a20bc10d09f6149c75886611da10bde00f8dfd021a0c7401c88471d860bdc7408227021a13ec3c8879702121dcc17c813d0cc2067475885271d6d0bde01c831d021a007c2f3879c8373367c17b84170371211e302865f045a0be408487908f3b211c3c8822d0bca178417c879d047d211e3cd81091cd5179e1578846837334546768e4b1ab20c741fb81b9171e0abc6fc85e7003d06e66ac851503723ada20bc2f71b3e33b420b8cfb0a3233b4684831d0c0e00f400f8cc31a3608b220bc4170a22105c28c81b91ae1105e1578d4f1a860abc20b8df09a9f35ec00f8d4f1a96397c19a83f71c1a0aec5c74d7b9a9e3aac6a9c31f063a35ea681c31d1a05105e303803d063a380211dc607007a105c11d4d4f8c0e00f46a98d4b19860e5a570c11515c10e5e303803d003e0fd41f8822f25f60c4412f82671a9e0e5c3638d769aa7181c01e84171a060c7411dc22f04761e42681c607007a007c1fa83f108521fd43cc822f25f60ca412f82671c860e5c3638e5a83730fcc1f881b895c3198426f42f79b3e33b45708e811a06344211dc01f04320fcc1fa83f717ba2fac5c782f70475340e6a9803d0c0e391c18e8d030f22022c6fb87a7003e086470b82bb0f72120c7444d03803e08b41308e1695c3367c67681df03ce2b8468a8d0919f606ec01e8607062e08bc3c8810d082e2f6476c8edd0746368c6814edd882e007c10c83f307ee2e2c11c8743010254e26d1c01f04320fcc1fb83f107962e3411c8da30e853b6628c8ae695c3367c6768ae119da392c18b801f07e60fdc0458df90746179c5c54eab8c0e00f4700ccc3045d2b861f98ae11d56352c18b8beb07463802755c3f307e20cbc5f58bf1079602ec5734ae195c214646a54ae195c21464700c08b1a852b8618b801f07e60fdc1d18b8b0576351c1d183f314a604c405d8ae09b3f33b46cb8d9f1d56363c6c58e011b260c6c6de8d9707ea0fc41cc86c72a1138061f98eab1b2633b46c58cfd0116360c1d1801f07ee38045c54ed58fd6101275ec58518093aae15a8cfc9b6704f43b887f1085136be9c188529a73) (ReplayFast.packedGroup 6 0x14a4279458d8c1636822b3c6690a6a1a62062c0c50457031c2238d60818b031411586370f0a159c06387110e3e1b2c53b858d0b0a111c76945678456031431b878514ee031c35a85d70baa3c542c285790ace32623c2c0c7088e3b223a7c60b1d9100362c2841b061a20043a7874b0f16003426f47498c163a8a31fc41b0e3204543a44637818e16242eec4471d4516362eb85d5193632a42b28aae8b1716342c588368b13114c06345878082135e1468ebc886b175c2ea8eb08457031c2238ed68223182c76b40c58456031c4ed94cd018a3aec063843d1dad031606284fd09e2144475a40c5818a021c27881110b0a3ad42ff803708521fd43b180a1032216c45394111818a021c27881111d6a17fc01b84290fea1d8c63780a08223031408885d50bae320c49785d918d6021c20d8d9b0d3200d43348e4d0e32045440b800f086a3a8a088c5d90baa31ac6458097018a021c33b81e103d2172c2ff803708521fbc3fa87f10fee20343b18823061a1c642f6863309be04440898c6f162216fc04d81c10e62030c10483c70dde1a644338669196e075a062c4f1012e3b9c7758ea90bfe00dc28284290fde203424c80c515c23944252c6690d31031625b8eeb09e23b9c28280370bfe10a43f7841d0bae17642c384a5190a31b449884d509ae0314764860b086a1e3c3a1863f010a129c4048636894b13c47738eeb0b12107465e85d70b9617642d48c89126e31c426b80c50a96151c2ee878510161292637c5d518de31de64585b7191d31be2ea8c698b6a16e465549db89e2025c0f081e91aea35940de8d6f0b0a31a40cf8d571a7a18044ed4c698baa2c44583cb1d0b662c82115c0c709f608ac6b28b070a5635742ff803708521fd43cc8d49103a34f2583cd75012e07840f481bd0baa17646b785851a7a18044ed8d57033e2c1c58e8b1f097e35ac542c4870a75276e01a82b11a8a34346a447198b0a2b82115c0c709f614dc297871913b608ac7878eeb1d7618d42ff803708521fbc3d3880d18de2a5472c81150cc213742a38ed68457031c27d85370a5e1c644ed87110e3e31a47738ea90bfe00dc21487ef0fea20343cc8cb90bda31dc72886690d2a369c369822b06c2099c5424c778a5e3b9c27d811518ed32e640687a718de2a5472881150cc231de26e85471d9131a631a8c691d6a1614186880510021ebc3a58ae11c9a2a54637c3a1271d31a631a85ff006e10a43f787f50fee1e641868db1103a38c254ac669143f046c18549db88a637ea38cc52f0a6e13ec06387191b3636dc6d88da70bfe00dc2148585010e1fbc3fa880d0ec62b846c6866902360c2c1d98d950f0f067c0504719818e0ac427d85370a5e025c38c871103c207a42ea81c10f0e3ad47548ebb1d0a16140cf8b1d15d22c8420983d7143d1e1e01a8601085200d430087ef0fea1fdc40687630f32330c97d825f04fa099c13f8a95010e028404e80df13b63a5c74885850f0d2a56745831715091e1e33b8ae10f0e2a166ed8e711ca229e61a793088f0f2b840438465014211a404e85ed01be07ec06184df0222044c3c389db833e33c49d58de68f0f172c65c833b0f861e1a3a3c6071985107e00980212671031e0638a851d81031e24a841f018e14ac78887470a6e35e476d85470a623c642eb81e103d234cc0de819b0edf15ec58c441f950a3b0453c8a851d821d1c0b2842d19e9031e0638a85092a3b02063cf23150a3b046dd8d33018e1c7c38886cb152a107c23e8eee883f3b6c3a3841f1e321dbc788854713b612742428f0493b7175c2ec8ec318ed1dbe3a385d70bb214942428f05093a31bc2b58c68883f021c76d84190086107c3a385d70baa1614788936114ee39746bc821d06420434019819b02ce04f473d876d0ede1d0c3ae804d00a6026c6f580df051a01d2063c0c71dde2a1476087110e3e1b2c23a8cf51a661d1c0f985d703c23c1408080e91aa5031e67a8a851d82276c0638e091e311d263a587489c131d1c54a81650b0a35e453b8f10818f2a1406349db93b633d46998a851d8207cc0f08f05020203a471d8e0909223c62704c5851c123c4271dc5d5097227da704c74714ee05946bc49db99ea34cc3a381f30bae07842ec8e091e0a040407489db0aca277a704ca85090e3b026ddcf231b76146c6bc4dbb9e4629dc2808f10952b1d1c38885d70e3e17543658a9529d6326a54ac5d70baa15aca764a8588763b6a53cd4cd1af129de29684f294e7175458b8c8f0b56325245fcc55192e0b845e240938baa1764049847290eb19a418547478e8e21d47708efb14ed21d63a387110e3e29cc3658d7910ea13cc788474794ee15843a38f230e3e1c443659323117d1d1e3a38a770a4e3cb2523c56114bd031e2428ec0818b0314063874290eb29dc2eb85d510ea291a539cf2314ee1c4438f86cb0a36291e54f856315351d1e3a388bf956e158453b48bb817606f23a3cf190baa285c45d83e5117e0f8c1e387470cee3cec1b08a770bb23b6c523842f1521291e39985a90fda29e43f186df107e1bba45fc5d5150e16a454248bb9e32175450b87190e2207840f48e9b03823d5415983d107ae104c1e18a728e8f3c647aa8f23273a4e0c6bc87471b760c7c72e85d5142e3cec1f182b1288a0d3c704872303e637ac16b88bf0b5222ec52448bf8baa291c45dc2bb1c75)) (q (ReplayFast.packedGroup 6 0x32ea67bc43d089e455a66accd5063a0cd492a4cd5a1ce0c7c84e4ccd999a0c7c18e90d8999b426c19a9250997f32fc92c8335214532fe18f831d21e132ee22b843f2595328622e844525592dee5bd8fdb087a3f225bdc44f08723f32588d4c3168d001e0038d14927f007c1328261199d22ae336830a9153176406881f4901722a445585fa8f831acca3b94788f1f2084408478d927e15944a647898f121e345f8812f15011e3609b813114a91e265088ae302662bea3c2d30b156a4c2c2af8ca08eff0bc419d44a98c76030c3f487e70ed2202442284a901e51c9e8719165066a4b92078c2e30182132c07893728d6f1334068864b8422195a306c1ff0345182e19a83211b1916362a38de489af175c2ea84d58cce13e2231c05b00ed0d0e17480f285f700e4994822c832b37dc589414f865208b2088c5850f120c32085c217104e4dbc3dc408d888e01563e08da100aa3b3c30e808d01be03ec68f8e23103a1e5c3b080c50066053c6818ed708ee3b22046c0551d9e1764267405580aa3a1c711864b0c3a37640ca81111b42180408582791a3e0234764834304560cbc17d43438836085c2eb85d50bb233d476983431802303c609822908c613543c64343862e0c8c7278a791cd90156711864b0c3a37640ca80550baa368413c8343018a08ac68f8cf50f1602347698ed71d9216145bd8c13049a0a349848e6d0622393a1a1cdd91b42388c02d80550be21c9c0f982fb063a0ca47278e6d069e0a3418383b305a50bee32585d9180208be25c8c168217065402a85f10c3a1804405810b0072342427d84f10a063b4a085c5d70baa042c08784f91da5065602a85f31dbe06542eb85d50cba197c76993611c9d06566d082171dbe17f402a85f1022218740ca822f018a08ac68f8435011a3b4c764841d0f1e18d41598dfe845f368476f8335007217f47118279045a1e5441e8dec832b37642fe8791109a065401c8335045a09f473684d71d46148c312868a832b21343c88dd90bfa01542f8861d0456182c0208195045a00f475185871cda1adc65f868a832b0c7c1958e4f1cda0d3c988405580aa3682092c32d2a15015602a8e4f045e39b46ec861d032a0494195822b1dbe0d0c2298ea2832b0154727822f1cda1c4438f861d05f63a8c0ca822b1aea0d0e388871f0a6e1b4c3bf42fb80aa393c1178e6d04fa18049b28ed30c3a00f411687970fe60bec68f8ccd10150bee01e860100aa393c9b28ed31bb2016c3c2842901f61434a268b10832b015472793651da608bc736803904fa180411687970ee602fe087850319ed024e287868a80ab376402d806319761c8c0f981ef0b961c7c10e82ef0b1a39b41ad825b04ba097c6d0931d0c020c440498ec90836183476f8cd5021a00e411687910f2e04243b9876119f63b4c33082f905f60acc1a18d1f010e1d0c050809d02e6065405f805499f713c427d8cf699ab187406282b31a3d183673687110e3e187433b950c8b1b37646a28da10b1a3764146805b0bae1754300831d0072388c13c822d0f22042466a86590cc23b4c27c801500f5182e13c8e228b1b376430e85870455044630e860d0c16117c6718dd9022208ac2c68e4f1aca161c736458d8c3a1824306860b08be338c088822b045e39b467d8d331dbe14dc6bc41118c1a182c22f8ce3022218246ec858d024b0c741948e4f024a39b26b2c11106221632699c1110c161874062822b1a3e163418883231c9e34cc7434cfb82220cac2c644d78086135a66ac33f069e393c08682f88e9f52ec11641118c1604446b28ede845f3764092c28d00b633ea088c60b02223b4c278852b1af1044608881250c1618342f085eb0c12175c30e8d790e9e1634117822b0a6e301c3dfc565180508be087803902ca338c6ec8d45067e0d3c72782f90f7e1e54117474f9af204443a7860b0f83117c671474f824a182c30685eb0c1218746ec8d45051a016c67d833f1c9e163408a82f90f821dcc3a480c50456347c29b93ab016201fa3a4c0390275044630584fb02223b7c278874f1da613fc3a441118c16187428085130a363b4c088863704551d3e27d860b0c3a13c4769850309fa031408884931a3d0496305861d024a031468f8da71da61d3c27e84ff0222124c3a4474f8c16369c7698e6d0c3a04942c6827d0456031468f80450bc217ac229874908fe1d3ca098edf19aa213442a880d0f3208b400284df0b0a124c0884da78c3a04941158a771af3114c3a441258c1639b40b3871f0c3a1c4436986bb156a175c0924d75aa1a3b7a66ac5e10bd633526b2c6770e221c7c30e86cb1bb9351614693a29a67046c0d992f09a5b34b418883231c9134b673183171c8934366868e6514bd34362b1857d14b533d629784f29987380468c4cbd80b651b2046c5d50bb202342394cb9836e01fa656c0bb25e12abe5578b2a818b03144058cac996f1e147574cad88fa11e406387851b35326e29384f0991f114c6cd4c6f80420532588c43d1ac12b8619d87c50fa92abe65685ab1961202e0628479018e1e14062847d1c3e00d406380c50baa176440e87970ec211e423e84730f0a02046968eae818b202c06249db8322028249bc5d51c8d202e063849108a6202a497c11b0289207601a881c901711642458eae8fe3180497d478b836e175429a85c88f0b10f42278ece8c6f) (q (ReplayFast.packedGroup 6 0xf5c57c5571950e07e457f555d8cd25572ab6c6492a6e55b2ab7c0b3020555b630b8298a6b707fc9ad556b96460b8456b4e7b98a2318c5fb8e7b15fd2b76ab582e107aa0f5c56e556b87aa0f5c59555638e4a1c5c391870f2ac555a61e283e698c332bc63082e1179d559e09183b5060955961789434aac74e8412e55618ac6202aaafc53b0a86199c34a555da85214fa649c57f0af6324aaadc381167d55660f283c4aaaf17042cd554d83b655320d1c6dd0b6205d40d14b8986ea2e22aaac05902c1324e2ba8c92aaa704c45a155478ac615bcaa38aa6a8b7088410f822328b53dc67b8827721f95546308862caa9f087c14a53998be219220d1c1a30f071e0c9cc417d8162171c08181051bda05f40de8041293555360f58104aa970f3c072554980c605aaaa3c4e50aa9551610680d101621334082554389d211b42cd5541808a0512a9fc5c7038554f610f822306b1206e40d8838a84b38ec1e98173284954de3088628aa6b0e3478255338c8617eaa98c37914c554be2728550aa5b108c2a854298446108c33985fa82930e34a148245029154ae8ae843f22a154a6339853eaa4f088410f8eeeaa4705742ab4ddd9bba0a04a4051aba2ae09848d554bd8aae52f42a8551f8afe32caa8ec5a303c61552a8cc1331589545e099813115a119f633e867f14b1545636e81750de254363c181a2aa17054c5a6550984620a5a1d6c6df07592e062bf8b80aa0b1f2c1a64f7584f209847ba5503a50a49d421e9268aa03043c17d463f8c7e459c13091b08c7f09e431f5101850a09ac13b9100a9f3060c2e285a0a9e72e741788ba4a9e315f4531415f82be0d7aa77c9950af6256aa76c7370cfe4d2aa4cc57914914d2e2db8e0107b64d2a896d499225a2bb2a4cc12f02623022896c13316293d961228296997f32fca4c912d22dd335666a916920c20c8489541a983523d92a75c83f1bf9539e2be8c16a25b0c8419a912ca9c310e48a854c59ec60c7c7d054c399ee459aa5ec15909ed32ee010817f197533de67b914aa947528c14282791ebd52ee0f1835ea95b054c6a254a3a2ce09dc7ed53478e7a4d1c3f654a18afa30c2a4cccbf20cd1f0639787c0a2531ce43be4ccd999a44a2a48c45708964522a42c57914bd51fe55985791571321e2b28c86a8fb00f421454798af615fc6575477a63e0582a3ac57f14c5312625d8c48a8df048c0fa54618e3a1c3c369544388763f22a20c60f086d50b60c6818509ed509e0af835ca84300f411654138086118a691cd230f2147566dd91d1803601da6a5c60f1a953e068e891d5087e3e02a02c44925954ff60fe93f987b22142690c0350dea53ea04fc035013e1bd66eb92fa838f05d4a139454835334847a7831d1f45069e37a81a7038e06a237ac67f0e5e1e0443386f4a7ef0cd49e9535b8b6e38049ad81a8a7a7148c75553cb8e621df29d9cc01137a130460b53ab830a4c3a9d3c28304d244029ced39d274e257c1b48960a74f0dd41c089aea73b271c531836712dd4e3e9c78a6317ca0dd4530538fa71e0e041b48a6ea71f30d41b38ab8a707017c12d4f51850209a47a85129a2be417c1909128a6c7081474b5361953a15ec648534d96fe15ec5195339831a0f1299bcf5104da3d8a625cc4b0972317a994c57f12d91f0e3e187c89ecb34847b24f199ebe3c648a5456fa6522acc2b78a9ca65315f42bb8c909fbf305c2be8a609f9f3f3c7ef843d1f894c8e2bd94748f831b7ca2047858f0a2aa43e08c92a6231a740a98836a617016c02c835ea5e3400c0738f5ea1471224083509ba2d20c5489547a98e1e1c7436742418f52090279dc43b22ad3cb67968f5b08763d72796c44908aa4522791c71d0e1e1b2a78cc43f22ad3c460f580fe9e0b08449a9479f899a041a3aec75d0f3d028e21d915c813f028c001809e9df7083405880fe9ddf033c167482d905a21143264eeb8592192210ec08704393b9e0ec81e501fd3b8610681ba9db7002c0504ec3841a03fa31fc26d21f912a626484a8843b087431f4ec188364cda1b9c32d06e53ac6a5494209d534e44a504e9b85c64ff24d0c5f71341001e6768006908f0c7c4234e978b5251ba1a9c05f06a51dee261877a834b07fc0d24e8b8e764f2a73dc5b928591df61e8877c90e352c44384e658c2217ea3c2d3b30f0903c610480f09cbb00d497d414f8072053a72cc037085139462d5947e9c8f0f8c9fb4d0982b634223dec03d0f7938ee1e994989c1307f49fc4e0183fe4d326ffc5c527a51ee610d87b8904f085c41347ed8e7a1fb26fdc52f298937ae0468dea9bef477c15d91b09bdb07640f28104922f37b46fb89170796234a6fbc3cd07b2231a6f6c90d12460f4c4644de58886113c8a44ddda90209d41418f62829b4c7c0a64ddb88de03542574dbb8082052a6d3c6b1288535e630886130e5135d62db93629acb083ca484d458d3a0d324eec9dd098e12f463c49dd93ee12e44ee4c7b808601da4f0c1e303b606f24efc9e113be12f42648c7a93bf27844ef84bb13f9278626384c509722782699c29300f93426125835c850f0a04143948499f733ec64a8575156d33ee2b6857b154132ee0a581bc9943083406681f496f733ec5bd8cbb089632825bdccfb16f63f042218fc299f7342465d8cfb194134265bd8fbc99f732ec22e92aa9943328495a4cbb88a2) (ReplayFast.packedGroup 6 0x1dfe81880e71f551df611082b68eef27641ed89b2897b12f458447378af22af20d1c053048502ae3bb870f015635945d98bc90e1e35945cf40ab8eee1c5c387871d0156568c1c6840f26a60f1c1ef81f703b2076c1ad82ef184a27d40d1895d2b5e567439b8783147a03b450d8a7d0efa2aea0d1c1a30efe1f0c171857d16451dfea298b2883471dfc3e494e7025e15f46208cb1284a068c2d2859f17951f261718971070204bc2be8bd1174a19fc5708e3a8eff298c5e7812f0efe311441c8cb48eff0b8c39c84cb174e1df45eb47058eae15ec5e4456f8b724f320e9c94b12f20f4c4e440ab8eee18e405583c72b460f7c2b787050efe56bc55c83ed0d3a0da43e48a1b14fa2aec17886df0e5a074a3e4c735147a56723bfc77f29420b8c2be8b9c8eff18e41f683750d3a1dfc7ef88b516562bdc39682f10dbe52b43e487cb0fa620d40e783ae916b22d42be8c40916b04bc0a9837511691dfe171877f0f8715f456b477f85c6258c4b8857d025e19fc1ba8ba529e61dfc3e194ac92e315f4ad8496382a60dd45cb8ba9025e22d617881732a9652b43818d290f911c164ae87052b5a30d2382c20114c61c141718b29188a32d409782f1107351fca12470582a60d9c5d38adb17ae0bc40978e3b2a961f5438295048adf18e49ce856f116a25b44b0895912be258c4b8873507da1a7417886df03a738ec3ea87d30f9620e40e98d44916b15fc2b7c95d14c6271c4c189cd140e07e409782f128f65092055c77701565674ab6947881574ca405582b7044215bc387841303b62e6438e8a4f099613042be88b51526551ca994a4f8afa56bc5278a1b29da2aea527c2e3141653b45274b998eee2574ad3857b179d15bea9b856e933f2e644cf5511879e0f445814977aa462aa24a5c3cd07b225da055c0bb015523ae19790e68aef0b8c5df456f873256e20d3d5112b7e314a055c7772b5656740d380b9015608043bb95ab2b761c74ad8857705c625244a58b23196215bcac5812f07b605740d181a1194d15de2bb88e92a6a23ac56b8bd1177e057409783db0342068c5e555c1976a0b7c5ea55bf85be2f020d3c7772b56069cadd489183f204bc50e41a7812e1c74ace89fd111e22444c08a01137607e409783db034615ac5e581a713e216e44f580ab0172138c0ae85549347268c4e741a787b6069aaded2850d6a4a1a4d1c9ed05c2268aaddcbcf13fd2bf62d48afca473429c91c831d22612eb65d689d8ab5715e4ad555b985360a5c02d9562973f15f43ab4b9997320bac5cf55b7a252009aadac29b052e00fc23155b38afe297aad8cb9305c6305a3c1c737147a286c53e8abb02e616dc36f8783034928f617184cb141628f43be8a4eab5f28e41718a60ab5b0b8c5d055ab8eee15ec4ae53298eee4ca24fad32b13e94ca6ad393292b3a55b44fe55a982365502994c57d2651569e4ae956d140513de09384f6ab4b5694ad389d707022592ad3c37906f625baad2ca6313660e1c4af4b999732308aad1c77725e9568658082e315a52ed663382e3176951060299440938b00fc03b499f9382267c4e24b9985c62e62accd59907ae0f644ba5599930a0f544df557791260b844424b9f85be2e7a4cfc2e1133d354e6a9899c9b8b371417582e31719354e4de82e113652f3e5e782e3195d2eb64d682e1140927d66a989f52b3a158c4b449a5975a56844d24bc9979256625d6cbad05c60b7c62c5329a65225ba5e4d57705d6568a5d6cbad05d62f22accd59913f956864e882e113e54ca62bc896aa5eb2ecc97a93290af255de62f82df17994ca617582e30af22eba97ad3290af256625d9d5771766319416f8bd297674bd45d95577aaee280a55cca6f05c628ea4aecab9149a0b8c4b74757ab421d5c4b282e112b9568e1718baeab432a244b682df149556765248ab305c625aaacdc5c109f214faaccc9a705c2274aabbd2f513ad55b62bf857b179e0b8c4ff55358afa15ac5e3551d823a14e2a4cc1db06b951fe6578cb50b6e2ca2a3dc9ff140e16dc4c14bcb93ee329c1718bca9bef1c5c38e951c943b0bc4a124777ab321c3c3bb953518c11dde3bb947f2ada1ddcabb959f273201c4ab1953700e61c3ca3d937104220f7c15886952b362874a4c959d1bed567e26284bb152137de30f8df6ab3b03dca42861f2afe32fa50ecab519022872abbc7770d6e51eeabb947aab370c1c182939901a244a23bbc70f0eee3c14630477786c21ddcaccc70f1aca31823bbd56d00c61c3c2bf8a6318c24dc4a9a83df0af606e46198c43196607e4097815305e21ddc71d51298e4a1c8c08f946e943b298c55a8a1d157a44a453f47778eee05aaacbc2ab01294eae0c493aaab2b0d6c146835e812302441565593929a15ec45b55918bea1922ab6c0b32ada040aac7c07f025156361708bbeab1715f42b58c9eab130d3c14c55878cd20c22ac2c0d1095d03360668060ab07139c2aa5581841607fc1028a10aaff1c943919324aafb55f4229845f1f6155f694784551f713186abe8c610afe51eaabec57b2aef15e4abb556baad62bfaabdcda715513c460ed8f1082b703340ad8060aaef55dc55c5579aac60a6261bcc6716020f4c61b557795160b84526556d899a55b2a3dcab328f62a1a62ecb030b563172a3dc2e114912aa6554947aaaeb34244d05523aa5a548aab9c3c907aa))))) (q (q (q (ReplayFast.packedGroup 6 0x56c62a9855103d61c7425955579c7e173c2e68cab2b62555aae7cca90afe2ab2ad8c5cf0b9a174464c95b12b9b1a942a853eda7da1002ae5c0d113ee132465355c98aea2ab22b9c573195156c62e685cf1286174c63c85d11932108c25b95b1096654cc2728aad0aea322aad8c5cd0b9e250c2e88c9903d65604ad88556ab8f17442e68ca2ab8756144f884c9193d507e25684af0e2e507aaabd5c3195124ce2e08932927317442e689390ba631cc2e78c9912761c5ca9984e92aad37de6fb84acab8b1b8c2fd55c38cfe3042ae0c0d1096556fe2e785d10b9a3262addc5d30ba217342368c72ab73005c012814698df004c63755b78c2656c635485faab5f01242969316ab573a9cad088050f3256ac6cc4853902a214a044c5d30b9e022431a846aab5b083408255ab903a3872ad4c1b32b5156862e985cf2b41569e2e785d10cba1362ad1c0df00f9568604384648f1f066cac5878f0b7956760cd85bcab17173c2e8810f09b554ae23287f7103d38fe2268ec52a563bccac5875b092a34d40438e3f1b7e03b401a809cab17174c2e787f708ca021c24a8d34aa57113423e8ec4a923198417c423b8c0e08ea9a3c7390bbd4bde1059346a3a70fd435387288ed71ce4265935d0ed5473697b825ca24f449c19a831f21313dee8e691d308963dea7b1cf63292254aa7b1cf631eb610f47ae55818d5a155a893d05d0642449aab8c66d060d3e3621d8f8ca9ab1814a6a556d9f3a10ec7cd466b8cde19ac39455618d521ca43378554aa97185412d55478cca198c3945543851e4ebaa9ac6c70d3554363719542983305040a193ba8193032460c55038d461a842fd54f58c76130c32953b1840e4ec2a79c6a50d9553b6103806705ca4ec69d880f2957b0bac55e53298e7e3c128c0c1bd012e022a5afc6a50aad2cd602393169347261c59a899705be2d7a13ed2350a22485a0d3c1a7134509c6994918104fa09c48794dc58c5235ea6a9d47f0c612cbe6e28d52930f2cbc17582e1130d2cbe59782e3131d539ea5480272776016c16a54ad96c226641758b84a943187c5a4519584c209d48ca42d7843e0b5aa43c017003a01e29d9d3b3099212ec4da4b99840e351226ac54309aa14ea201c20708051ec631e82c50f621cd45cc5425a84a4392a3fc29528f7185431454798be218a2a29c07900ae12ca994d1fb2652443a73cce1b1cf238e2918d21324621434847543d87ca4dc2a19c2e70c7612ec32a4acd8176070a10bc23322ed023604680c6827f181c286810f264d04e609f80050271013e10b8265009e538c1134abf957e2b341708ac2a84f066c0cf9084a84b432c21e90d4a7eb447c88c844322294fc61c1836b14d94f365618b6307a62d529dbc3cd16554e4e57f8c630b62316a5d7cca7196216c45914b5d975e2d729c2c6230ca12e7ea818b9f24de10e493d4353823e0d4a294c1b50a514dd61ba94aca68b1ac4a13458b8b9e162a6a7c10f1a9d4cdea1e943280d713240355181a302098c88f532984ce45d2965c6b90d7648da95ac015003601ea3c6d2b50f1a22da95ad2b5115e15ac49c52b58afa55825e8cbd10a2e1464849428b85161e943f25129a2524aac22392b4a253114c21d92ca8c7f18fc8945323802e007403d52eb8876114c22692ca90df21bc9db851909fe43aa5e6cbcd19214b7e9198443243d4b4e0f1859e8137066c09e800b013546c601d803d20c1401e8118267200d45be16c82e7178144a688c922d04ce45f27ebd2df258e112c7eb5101819e03fa643c61704ad28f651e8abc979b2f3454e8c7d8ab22a9a5e6c571190d2ebe5d782d905ce2f325e5c739270a194a5d4cc7d17952d765d48b5ca1d328cc51482e1144129f653e8abc9dab1cec1018ed510953f7e2af8b74905b1ce441685de9dd7185c7754f758a862b5a51ed3931479351653e93bc9a5347ec8f784571f0d32d622b843f25a529f69c98a7c99030224a7a4c7da2023dd499b4c5f96622d6c1708b6e9897180c8b74c49916624f42b2894891bf226c46f856511c5311613d8f66986b185c12c4bd7a5d61814303921697a3485c28d90868a53011429493c897972f447c98bcb1ea52f465e8934521e52f4613f826523012f3e7c9827d1ea52f2e13f82671ecd1a3632e868c976b2ed422d844d1f152ed67c78455242128fe16e8a3e975f317c16e8bae97532dfc1708b32974f2e9c7c98f8d087a3e2a5d3d4870896115c907427384e64fd25c0cb810af215ec51a4b81970228c2139cba704e609fc87e4ba7a2ce09948d84ba5844656da27bc67309ed2e760428dca93932724910843b242927262238453241d201e4e48b9c8c83201c3204b9faa06113c2219266973b5604ab8436f86de0e1c5374b998c3e1952594c20b040622ba570d0e90a16433a56ecc4b098a312256dc6011a412b5e9918c93153615cc55a4abd8e76101255cc557155129f639d8652949f4dd43284a3d8e76193a503c46d095d27d639d864f139b4e4c9de49c9ab02080c0fe8a18938f049c29f4983854e06041f183c292e3025c15b49638e2e061489483c492bb5434379494b823a19d2419ce0110664fc245acc8118fa32ba41ccfaf01ce40d241ac7c315ba0f6cad047d98e4a1c8c1568091011e07d23e9c3eb0d3a0da4178883b0f9a1f643e4cd4503960eba3e1d5c105d62ed23c1c0770531) (ReplayFast.packedGroup 6 0x9b489d5379ab36150a8cac27923292a063108a809a9f140c6a74dcb81da00d40438dcaa66b309499a5337a67e47a298cc0cf05a91ac69bc864e82bf1ac40af5303a3d60c74849441f883e454a922c3d105e25124a459434a14b1974a6a5097863e0cc419a90969e3f3c7c18e832f24893c7e862831721491d560a9875526e93c3e1b682e114f9071e2d881c69dff0bac4db49d993b2266c1758b6293b30b9c17489d89daf4e1c34a4ebb8a621a6a752c53700fd3a7e0cc8af5a96e55cca888af49d2b02ec0e04787810e1e1a741c51d1cb12f661a0830f17b13a063f3884529e90eae98c83aa9c970234aa34e3f8bae500a71bc5f10c5d386e04b81a49aff0bac2618d4489d719740878d7e830f061c275859c9bf34c7c0a54cc787821b9434c48a7852254dc16a482b8c0e396239cc5150a26424a2efc01f198e09ac6c2458f8bbe20ac2c74621953a188454d46ff8dfe0eba310c6211426229c4b381fb09961ce46fc934726fa290c52c882914ea188450988a712ce132c9e58aa09bf3188454fca130b6e2a82453c8a715ad293e1909120914f2a8439f821126e20f7c20a8a7514d22964178862114260f6c0b986df075e1f4442f88a7153a1cbca5348a78c42284c2db8a9a8c43188454f88a58e7e35923b5c5f10d3119f62658a4f26e5188610783e515420fc445288a70ed6259c9b880af0e221034310838d14b229a46db8a7503024c04981939b0376046ca0b848b269d188654e876b12ce37e45218a2d05ba2a7451686210d662a8434d867d0c6248da6fcc20f07ca10349b8870f015e2a743598aa1019e440441482d514b21a6c33e8a75051a0f4451686310c424aa23b5c3e5153a1acc550876b105229d46fc8a2d05d2296434d867d07a248326fcc14914d229646dbc3d10f8d1dae54d8d650e160f9454e86b31542290c31e82e314b21a6c33e920d07a21dac53a940f26f5365e17482330ecb030431e885d0eca03ca6acc26304ca3e1a622cc4522e934561c786a70da533f608a949099b70b646db4c4b8c4e17ea003c00719f92e2ea3b81f48f3b11cc24c45ff8bea18a220fd127249a0c74869441b8bfe312a17ac5f50c550b5e11082d685470fd40ab946f047b1a9c1ad40a9a81206ea04cc0e70139013e1518e1b07e60fdc6cb804f1c6e0acc1568d1501320cc418b94fc8133365c01a8021003e098411387910f2e1d8417a8e4b0132107c05442398042004c0a240a99b2e00d41fb83f31c6e53dc9df8ea481330fdc1f98e3729ee3a94043841b078e007c10c81df07ea0fc46ac80a90332043404c874305be08e4578404f9b2e0a8c1f983f71c7e37e4a7b82b31d4a0ab468a841b010e345401a80211c36007c13082f51c960c5c02782270f3a1e44004879b04790bd61f983f50609013e68a8e1b07e60fdc18b8b8b003e098401a8317044e0bd40278cdb1d02037c9984e818f261edc3cb876105da0f2c04c4e3f9b2e0f1c1f983f7053a0adc04b8ced1c960e8c18b8b8a8547386c74082b1003e0ad468a8d972a4a00d415180531d3d0a8e6fc801f1c6e09841514e37803e0aec6fc4df7a63e36ea6f3c203040e25aa6dbc36b046645d26aad4271fce067480c4d23820a277a678c21b010a1d0a3a7c367133d13c66db84f10e9e3aec2ec84891dfe24e605989de8e9f1d3c6918cf08e9f13c42ec874f01f6133a278c4f11272097c31684f11272185471b82611bcd13c62788ebb1dae121c2208efe9a5f0a4465e44f19a5e00d430392fb0f2e1fcc21484fb0a2e3c7c27884ff1e1d348e21f8ed68e9f3bfc21c8ed68d1b18143a7868c9273031c13c8e368bc3197426f42a39272178c2f0824184820a8a49cd2fb0f921e442f487a705451f2669192fa8f8f0da417886df0e5a19fc3e3885f0ddd1f1e3e387d10f9124a634885fa89df199c29586928317062caab4421abaa12dc2779317085a011c081842113bd13be2e684210ba624a449385d118e6173c63c89390a6210ac27793370d5a078c0d049459d2a3a0c28f8d5492672c8c26489808847084420644219272108433395d32ba1108625b95d1283e10844a295c90b9a24cc71f4421884610846fb541f928a5744ae489390b9e173425b8c8b0a4e56c24a2d5d1127212dc4a286672b612516ae8941f0b9e17344a18945096e38faa0fc4b708da507aae8d5d10b9e17342e88c9908da173c2e685d1193212dca0f55d18ba21734ae48c850b9e170464c55cb831a1b9c1e055c9ab9217442e68aa50ba21734ae489392b962c642e78c9909f61a643328dfeab9717442e68c0d0ba2173433b8703039e072437e8ca307b615baae4c5cf0b9a5744ae595c8aba3576425b846d0959508e9a983e68adf16e4a11856eab93173c2e695c9096e5744aecc939096e56c4333871d2a5a190c2fd85f909f61a6449c5557830e009a49cd5570ba617442e6893918e6249c49495d90d5a13be27785faabb317342e989390ba231ccaab946b18da575e2ba8a9089df13bc35485509c7f54cc25981eb2b0217ea49cc9392aae38fc27784e3084612dcaea931708da005ca9984acabab11042268ea0ab8f4c5c00b85faab871c3caa8953705261b3a71fd55708da17442e684b72b8524e6aab846d0ba21734ae995571c7e12dcae395d50b4607943d18939190a1a1460655d5896e1c5c25655d3896e56c2ae8c46d0f45)) (q (ReplayFast.packedGroup 6 0xf1416b88db11ba235c6b288c12796239a16bc89d0696055416b83a38af6228a16bd4a90442087c16781dd291a0b5c1a4d4f1113d0b5e38785f90446009400b8d65028a1a5466a41558696173444e9617043e088439e82d702aa0bac1d19315074e52a4167871d0c7202f4a2d834912010e8e44e834b05ae05541758223044247a41d191b682ab0ea40aa83cd12a905560618209043e0884a5482cf0e3a18e438b81e503d6516c484815506da22ca0aac73d07d21fb497b87e90b4a202425384610aae168449e89470d3e05542c542d7913a0d2c16b8223043e0884a5482cf0e2e556448943a9ac2e24aa16bc73d2c2e0bac16b939f262a0e9c4879427124a16a449643a785d63a0216bd617078e0b5c487877d012e1dea1a5c89d2c2e249c48c88e3129218ec2e98223043e0884a9394a9059e223c25f871d0e1e1c5c05e81e503ba516c1e2890712220fb41a4891d082652341e388af129a23dc10087350fa60bc48e083a90ea90d261f68223043e0884175873b040e47a48db917d074a0e9c1a4834b106d246644e96172a4e246489584bf11261304495512b8bea097c10f862d0c7d246644e952704be087c11080171292223c17484bf278e4d52261c91d1146159448c44bf913a585c26184bf111d130e44e96170996130c4934887a25644dc18990608797221444183cb10f512fe25f8886ac3316dc9cf44a9840e1cec25442d7844608841de83bf03ca1c5c16b4d7f840e35fa201c3cd080553b61c194ecac2f036c32382d6ac2b0a4c31641c784420adc04b81c691d304ac1908f1e913b23a42bd889cac2702ec3be55db844608841f195daac230bd4138559b8442566a37fc20100ce05aa1a6c6ff06993c7e1118f1f228d509e0c69426ac1f005c00e8076ac1b0e4c03e560b8c2a0a449d15609980e132c4db56078e72423a351c6a30c3502d60ee81e5016a06f2b00c04300f1510eb0095ff089a510ab02c8c311ee16ac47a5603863e53527e5cfcb0892116c9644fcb9fb211047e55601abfe3ef42208fc0abff112422d845525554ae628b850125714ee6289851109fa4aea634c5af18d135566aa93b8abfb0f4c5fe54aba06e4a7c0cd90bea84f088c11086e707893196440888510fe225c44194ab111530e62db86f2934726a44d149ed93da0f5c1ea8b1693db302c1ec8ae6932327b461c8c6513213b7639d8edc988f509c623519b9eda466c21f9198819b091c0664abd8be61a4475444a989522af29d8c069276157ee2658e9aabf3499c937844b1f4d57de7d4843d1f5957d621f845724f557ce148862cabe312d42674c459ab231128ebc45723ad57be11882c4abdb1a9c1ae55eb815612b2af4c20d015e44021f0c3e12bb5579e1be838914c501ae174806aaa0b54143ea55e58a064ae26bfc63b1afd54b627e90cca14b12b44ef494f88b24ab249dc73b05c219522f9c93b2bca17ca49dc5610be522c60ff88b88be722c42f948b9897e18ec41648b1aa5a22c42bd857f129d22c6a9688b10af222e22f9c5f3127517de01a90a48be717dc2f9857b101557962b488b0abc71a9c3674f6984ee09847b455e1810e18d4152551b810e00d430386350852546c3f7471983d21ca2150c03d0c0e0a8438c55df8a6a052aa10c607284157763538358abb706041de44e18ba2173c27055d98c0e370aaeac7f7061953d639f937097df53d45f755d38e7e103aae8c7150e161b3aae4c58529b5068e30781a2ab6310fc81f4271a27609c2acdc0b3056d32fe20f8ccd087a32fa980c3e12601565e84b8f1e868708040338342ab07083ca46535982a60fb49ac9456aae71c7416855578e2e4c729d3c6df274d54b6352952c837f078c0ed81be9d2f082c1e68e96a637036c98d5301a6024f02a92c38f081d53f61c786a706b6076c20a54f587b22bd25f7caf52ae62fbaa75d28722d20c8c95154b7a96e0cc478f54b7a96e41a418d9056a96f0c64199912ea95b15ec54e54858afe5212a53c211082952468a2826d21ed4f0e1f193c2a9172ccc5bf54778312565a9ecc3cd294d4e9e2db81ff27b146562bd8b5ca27746549d3913aa24f17b426c441fa24e107aa24d449167d51be2bd90e891ab239446a82e111b92d361bc8367169951265a482e116594fe62db93f907b253ac3f1543596722e1c1708b62966726541718b32a76f237443e82df11a9288651082e312b52dbe9db8b6ea84f509c17482e712c92dbe5fc8b6f13794ede9db89b305d22cfa9dbc2e705d62622632c2e7139d286e8968a1b026e2982623d435146530de240854295ef30dc6328af707b2311a632c3cb276d29be5378c6506da0d9c5fc516b8ae2327a8a7d16b229d50d64b682e51511509e4ad8a2905d628caa0fc1591761503e3529582a807059c50b538787ca4e5268ac73f1a29319653083631511314e6db8c4097430d9c5d04b6f85ca2d224ebd4ad16de0ba417389d696df280c1728c6493db27b46298b6ea6fb469c85c85172189469e28c851b2521314e1728c5298730ba41758b5a966f0f6c61c4999966e0b8c4cc4c238e2e0b42537cbe514de0de4611516fa1a6144c867516b89fe14448b5811d20c91d3e3a78756a1f31a9c1af4bb18d4a15525d5d16f17560b7462949d593aa43e4136915093ab09e413091a69353215c4d482db05b227524d4c9a905ca2ec289dd19521ea) (ReplayFast.packedGroup 6 0x8c478892302aa17e410f822112421a5410bc67f241a468c15d91ca842b008c0d282f111e106960aa8223043e08848de91e30576461a0b8c21f052a02ccb074135804604d401189232bb623241ed88f082df2ca448e8205114504d6b098916819304d401180c92c262322064c1350192584c46940c9804604d40b780c90efa02ec04b8155118e2334059887b0182131c73e416f82aa0ae416c93b70efa02bc46041358192008c0aa82150322245c10b81a5039a05cc0b8816f121a236c43b891106920b642db87e50fc21f149ae834b0e021b6c36c82c5058608cc11b8235054a23f43d687ab074e1d342f7836111de0894341813506790d2e1a58154834b008c0648191122e085c0128017034a1f5c3f488670692243448e86df1c761cc42db86f107c223c418f83ca87c30c84478434982aa1ccc0fe8e0905b21df446d88e3012e21a20d2c0230192064448b82170f0206943e887e110be0d241f08e088693243448e86df0e6230e20d2c781004603240c88917042e08841a4891d12e206921a4c78104460f8470487e3107e0d2448885b70c1a04ac6fe867711de425c474912486931e041f08e090fc620fc1a48e3a87c3055416c877d1c36238a1a4c6df0e661bbc1a485b70322009400b867711ee0c7c47483cb828a416a1a4ce090fc620fc39993d8842f008c0648191122e088c10f82171216057c4a0856112a1085e011892311ce055416c821f042d032606488e701e2242c1118221077a060446981550466008c49182d9043e45dc1ea88fa8193088c11083bd0302008c064834911920f5c46143a5806e34fa1a4c1550046088c11083bd030203241a480f1074a08cca1383d9123616c415b8155043e125c8bf82db016622121d2c8ff07b223121a4c8dd07b22302064c02302aa0e94064823306910e961118221077a06041df86d701e2509c0aa88ff120a236446282d903fa16c49f740c9843e03c4011834901920d941ca918c8693088c11083bd0302509c46e88e111821ccc0fe81c68193008c1d09427044608841de8181043e45c40b681550692232446582d90e660dac1ff87e90fc21f7c9ae80c9074a21849ea43a58b5223321a4c21f21ee08848b883a10692467c2408491233a46649c4936f0e8d0d2e16c81fd27dd0d26a1385b70b62250a011d59b004503c6111821f04420efc1de87152975008e111822101e20f840aa82b90046162a078c4bf01e20d2c20889090e5e22040aa88c503f61df404b95fb120d03c6078834901e217e4111923f2ba61a521a4c8f7081e1cfc1a440f1897e0d2c0aa83ef0726130431e872f07d221fc531889f01821a7410080f1079623bc36f862b039e1c2441d87b30f9a4dec1d293748c57055431e80c104020b8c1f78e1926210f2e0aa83ef04460884a1383bf077a0f2c47a40f190fe12fc0aa862b11860f4c47794270efa581404b80f111ed18ae0aa82b90446008c110862a87d30d2c1c985f90d2a055415c8223004a008c110801707d252dc0a2862b87c2162e05d952087d30d2c25f83930bf21a54260815507d20b8c11182210b160f84315867f241918ae111943b1229162e1118025002e051478f867f212e234445b812f20b50fa611180250442005c1f488950f8e19fc4418f1f07c20512260c8f9112605540608223044222cc4a982011b6e244ca1383e1077a251c467816d0b9e16c41ed9358897f12fc1a544118446087c1c6835906ae1c340ed8410897f22f41d489570afa25421e5c6d702da173c98843a98726574a1a5c1550446087c1e584bf0696225c4aa8209099622f403385651b2e25040af890a869712fca4383cb0982224c1a58947284e244c11188b311f2019c1be83d11f320ea41788908869708240aa80c10b9a088c10f85f5069618ac45988f900ce0df42c58f6b2bba08cc484458b91f222cc2fa862b02aa0fbc1118025002e4d441c781a9121204ac0a281530ea2576c0bd8912898312fca4383cb02aa0b742c584c1111a0d2c2d481550c7a1cc430e83e90d625152260c3cb290e12fc2c58731043e17d4a1388830dbe130432984910b8a170443d888903fe0f4c0b9895d234e14641a5935126ce3ec217ac2f51751194e10f83e9282913062d285b710f602ec260458b82aa1cc410484cb0ece4dcc70094930b4a162c04b8e9a8b17055406082dd0c7a194c4248769068622b444c84c1841e501a25fc3cb02aa21f447288e705c6082431e84cb097e236c26088c1041e2f2c2d285a911c2060c74a44c18dbe0f4c6ba44bf89960554111822107c24dfc70088c0894f17d431643e98446088443f83d107b6220c1f0887a879725441e588f7044608841e883db12220f8446643cb911e007410f801707d20f2c03a8f6c8797223c1f4801d002e0f2c03a8f5887d3238c03388ae8797238c0aa801d002e08cc1318265120e01d41d4c5f506963e941c7862a82ab227410f82211dde05521d3c223043e057c2fc85f52bba1e321a5c21f17510b5e38781dd26a5055644e9617099e22741a581552a4e12fc1d484c1112505561a58919113a0554111821f0442549ca5482cf10fa1c7438b81e503ba07aca2d83c505ae523443c857d11290b5e442820b11020b5c44b887f18ca0d8c97b85a90b6622240d0888c85af0f1cb0983ca82ab05541a58919113a088c10f822129520b3c387871703ca))) (q (q (ReplayFast.packedGroup 6 0x42520d2c75b1a7d057e4518363114104d611182212376440c18f91c880eb007410f8017074e04d40af807510f9057e17a83a7026a22540d281c70732088c10f815f111615ac43c41c7871a220444b81c70446009400b8db70cfe220c890930111e9069617a83a7026a225401181a5071a22041ef88971b6e220a17ac3a7026a17d46e2821f2c2221f209ac3a71126071c0aa8223043e21e409a95dd11020d9c1a181a505ba245443e4135874e21e444981c702aa088c10f813510fa0b743c182331102057c4458565111d04d61b083a710f20554449863d072606944428203026a18744828edc80eb01d417a43a78caa0e9c45b88db038e007400b806900ee1eaa1d3c3a70caa243a1d3c3a711b619540e3839f11360e041a143a791820e9c450857d120d0e9e32a88dd11360e341d3489b803a087c00b807505ea226a46ec8db038e007400b838106860e3403a80690f55236e32a815505c6254c459857d1291230632a802302aa230446d82e312a60f7c4aa8db71225236e32a88db06d20d9c45b48db91820cfc32a81c70046007400b8343080e0e6c03b88fc91830cfc32a81c7034a4c341cc83428f07088c10f88fe8cab19540d281c7003a005c03b8155043e1eac3c180691166226c451863d05320a54103861d06c2132476e478380ce1e0a3d5c22312011e0e10f8ba90c3a055445988a30c7a081c1bb8edd099622ba32ac01d002e245403a821f0bea18b45d488e5099223021a1c22323fa443c18f91e0838f05542fc81c7034a195417182db0686239232ac1a502aa17e444982dd10fa0d0e48a8694838f1e0c48281550bf2088c10f869511821eac0e3861d2bba240c4848881121618f4060872f0caa21243b4834311412306473887d11ca230447788dc9183008c1f283df11c6236c4604911843e244248ac01d002e0e4c03b954e8f07007410f85f5002e24543148782922b007410f801700ee244614c86c70529243e2fa86290269243697790ce920b241444984c71291241626484c5111d240e0aa821f283524067a994511f0923fe8b990f3063e460a34bc6c70d2d236e9e588da91fb087c2fa8299291a18a2477c15505c623ba47dd09321020c7c82a48f5828a4c0a477c63d00460f1c5cc48e9a07a10ec82248e186f24ec246cc1e703be4602468c5c50306234246bc7ed0379235610680b10b8e234e44481bc91a3083499d48cf84624e8430a808c919b451c19091248b1f0364013417582ea07fc2c7413b8aa2369c354830880030004004813a80c317d430a8061004d0ee61dc83e68d9b1c7438786cc91970c8c11448c98c2a087c36195470bf5231e30a95f28be717cca1f48c58be6312a45ec5f32b8d22b62f995c4913b17ccadb418b8be6062a054c5f3015122662f994e6911b17cc60c48898be6502243fc5f32a0521ee2f98ba485fb17cc17e48778be64eaa439c5f3281521a62f9953282fb17cc0be485f8be6399242bc5f31d6121462f9949a907717cc75440b78be602da404c5f327211fb62f99416814b17cc05247e38be621ca3efc5f326411f4e2f9931282bb17cc0ae47cd8be64c3a013c5f3004d17ee2f985fa869b1f943f087cb0fa20d323e3cded01291656337859509f11ece2f989288f5b293c88641c7838e1eae12f821f26462ea23cec0390f1b197cb01477d87c605123bdc36b0ecf22844818565120d1d562cf879c8e33079c38c47518446087c87c44a985d612a2201c73308051d3628992b8819b01c406642a18a0a0a823a3c63d12751cf602095de8e6b0fe45f740f181e22352384c3c7296d1c0600f8e4a8de309846ac423b807a08ea36dc857130d0a962fc82a48db31a84a9742358bf208d2358c73f2a49177e49f85de8d3f180c741441b8c0e106a34ec20b1bcd17062e0950c8ca710846b4462b884238aa306c4211d5917be2108ce88b17108478144c188423bf225fc4211bbd10462108e5287ff108473943ef8842380a1f6c4211b550fa62108d2487c3108477143cb88423be21e4c4211e110d2e2108ecc869317cc15c815527750cf61f69310813700cc04d42df8a12346a162c5f12ab90b0e2d89514857f00d45ce42a58d5655d2137c731269508de6f28cf68437086c76042358d56268210bc3c92a21085662290f3221e09bc7a941c78bf21b1c34a41a582aa069416f82e3123d0696abb815482e303443d1416d84663d9a09ac01d043e005c3c140f182aa0b6416e891e8193248411288fe804703240118171004a005c07888fb2c26234c1ea8145117a04bc0b640f18efa02ec3998361042a04d40fe93fd038e1f8c41f80f111ea509c47786df187223da078c1a504420554111821f01e24bf418f9105057643da078d3fd0fc620fc0fe873327f203c4377416d82aa087c110908520ea0aec8354135842a069439983610efa230c10b8391118a04d41788851118e1f8ca13883f119651542d4816c842f230c0aa85f9043e088434a821711a108561eb83d9118505b6aed88cc826b081c1018879015e2262078c22304421b5c36f83bf1221008e064802304460884491877d026a08544869427077a03c4aed891b02da23fc2e78235004623240aa8025043e005c47888a3028a07e40979359210a0afc835417182e21df211ac5b101762322112c223043e08d210ac0230446087c10a88ff044a08d61c895dc844b) (ReplayFast.packedGroup 6 0x5ec26b85d50a6e0bea2eac5d50f550bee02a871f03de0d740bd85a50a764c2417d44d782f6175467a84d7004a006c03b88d50f550bee17d865791b6368217dc0550e3e07bc1ae817b09f60bea0f4c17b0e3e015438886cf04be07849a981ef06ba13ec2eb86570e4623fc0f4950726120bee4738ea305f6393a473c5d7087637547268eb506820c442a38bde83d316940f081e90baa239a47fc17b0e3e015438886cf03c24d4c2d281e90baa14dc473c1bd0f57285c0b38d610baa285c3d5857b06f2222e1b38c208e4705ec38f80550e221b3c2d281e103d217546d0843b1b3614dc0de94031a79195e02a8e6d00aa10ec2208e69090e39d22aec54d04da07cc39182d50e22078402a93530e3e176431886cf0cae133c07d888b11ce157413482611b21239e5ae85d70baa50d42d4856116e5222e02a871f03de0d740bd84fb1c2a371c6c48263111614dc9848e1f1c1e0bee303831105f5222e02a8e150b4a07840f485d5037a500c6a446578e22078402a935303e6195c2ec888a8a9b09b40f9872305aa1c440f0805526a6176414a854d020e222a2a6c1e103e6176426780b301fd09b602a81f30e221c7c2ea85d90c2a238c148826d0c52133c3678efb142e1534736816919c5153602a81e102f616940f485d511de14dc24481bd142e11242a68cc484db220447f8ece80ab09b411888e700aa239406348ff88b6338a47ece4d063a357247ac0410289228e4518e9d062e3982477c4490876337a473c447018e09b4472c615051e18b23d5c5d51eaa1eac2bd856a91c7185431647ab8bae175450b87ab0af6328a46ec4491991236e21d8d9a9183117c0634897818e1b1c554426d912e031c13688bb8d8e226e2eb8aa8912f12f422c8447090e3b3a25ec4530bb910d62d48ac884db09b425e889b112e05ec2d28539086a04742f888bb008a02c40a248bb83e60784b0a80fe916f00d4a6a48a3863e0cc472448a18c0a0c7c17d4897897a09b40bd84fb0b4a176426789df1a66225c7858eaf1b5a378429c82650c064d9417d831f1c9a39542288cd2913712f42d2854302f520c62ea85d70c16397c43c8d6e897b20c424384bd110311242208cea906309b4243849503e607840828d32897b09b4440849508fa121c76f8da11bb23b2476785db10623b3c0f981e10baa176425e83351ac229dc769858516f227741498100897b347c01a86050baa08b43cb87730ec212f453b8ed30b0a304225ecd1f02f613ec2d281e103d217646b081bd033612f404d48819b42376476f86051d4605ec27d947d0fea1e6401e85a50a724d9472794e910630984711481d994615ec55547ab8bb215842178c7e85f751f49f4942084db031c3d58deb02f6169444d82fb1102228c136881d1b3633fc062812b106215049b28d8c903b20744508d18903b031c0bd84fb28fa1fd43cc881d1985228e063817b09f6362470f8d0704ce51f406287f5066a1e64a1048819bd6226c17d80c71102176405984ce9103176449c8cb685f7125406387ab02f613ec2eb85d5114636246838267018a066c19a82fb021a043c4408e0e9147031c3d5826d114622840f981e10bb2121c6918dac9147121c0f981e10bb2348c69348a1818e05ec27d80c5006a066c40e83350f2e0bec3b08eda9137031c3d585d91c82370413c889b1d8e228469b80c50336027c06f80ed099e3c2a450c5d9091224e4785489b84f205ec27d8dc2912f07cc0f085d9020e277c675489388a6337a447c98512fe16a44c0488b9346277c716481b81660712279c4f31625105e20b94208b9710ec73645918d8e18c22aec8c71b9a360413a8dc68a9f175c3c2454d82ca059c66b417b82f6153c2a68a728a9f1754634854f0b4e16b4593454f8baa31a4583454d82f617542a68df1162515362ea85b70b62322a279c561161d134e2178c0c82f705ec2d281e103d222ea0bdc4f3111606cc095817b0a9e16b42a684d318360f9469580c50b2239dc2eb8ca30aba144c65986c71e2916466318379156d153e2a6817b111616940f081e90baa02ec1f281bd1822316c2a783791559153e2ea8c1119561a14279812b0a9e13f473b8d2b1e2a1b1c062454f8bae1754979454d82f616cc2d3854d0bae175464e454d8ab205ee2eb85d502f6322c2b08c8282f705ec64a85d709474d7c644417b91160f1c2d285d703c207a42e585d90b521b746368c850176512c1f281bd1876301c628812b09e60fac0bd8733111e49146148893112e153c1a788950946347c0628da1063e54d476f44a38a8e12742a684a3103616422a7c3eb03de172c38f8e7706b639b417784a30a9e52249a1489789e6225c7698ecf0b0a11e476448978bae32142ec842f18d9225672b85471c9d224e0f7871f06be0bbc9a187d10fc2519454d488f86f22a6a445c5a503c207a474a44d38bae17546518cab09a63252442c9e90b6627ea441c2e11a89220672f8e3090fb3c5418f8e5690f33c5419a8db08c17182c6be8d3d063e3532305c60b1cc20c746e044358a8610d429c47ab8bfa18046e04783840a04bc2db945928ad04ee09d81590aa5195636394368ad72bac2d88c108687008c1f288f080eb01d447b857b113d04d60aa8223043e0d0c09a82bb21ea465c18f9184874f15e445740c987020d9c1bc80c885eb088c110900f202a0c7c7fc41c7866a)) (q (ReplayFast.packedGroup 6 0x19063208e0091930bac60e48c181aa032c26748bbab2e233482d48abab82514a451c8a3098a12ec4ca95c116cd228e5bf8997097257045b4489d913a548a0f4c31503d1017e02f805d03e9226e093867319c9225e2ab8b5f27f5225629a94d8912701042b148819102224c875851d2199224e282850721a5220657090ee86e705740a189e0829f181418e803929960dcc42a8799029d21f60fa88890ac521e629794d690e319542fd4693a8f21a4a02ac055119120c602a88d68fdb0154ab847df80aa2e2a3d5c0551bf11e2e02a8df685470154151472980aa5582391c055115519ae02a866a8e3f0154aa3471180aa473234bc05523a5053602a814c8cdb0154650465780aa35e232ac0550cd918de02a945c8c170154a31412180aa04822eec0550fd9176602a94008baf015499645d580aa29c22e5c05510e1162602a936a8ad701543ef456380aa4c922a6c055263d13c602a872883eb01540fa428786c20a1c6ee8bce82fb08340be44d3950e156454144bd897a134c5b6856516d5134e2b88fde897b28b4517855914610bee43f86ce835701540d593248457002c002809c811b00d4019905880ab0234226808d08760154278848b1d9d07be02d829127ad03162b88c0c811b01542788491011a175c75180c503c315842bd8a5a820317c431640c79b5e1a2a062c08d0bae17642698bfe811b07846d080c503c202346b083351dbd031606381e1018a01542788cb90a6604020f0c0c700aa13c4440848511dd040667184551d45031e08080c70a9a02340f788311afa1404115853f03c108ae6b0805509e212142208d6a83df03140f7805509e206dc0208cb9125e14cc726843b1c9d04062a680c503de01542788101036e010449788948203031c04688310a8e3582063c54d011a04ac43c80c70a7e08ac2a38100845702342a688790a0607862eb8c850af62a5a063c05509e212140638441011a040676f83351b41031e0468f0b066a36b2046c0c700aa13c40f7808d0a6215aa046c08d0bae12f444b40c78202031c0f0856303c2040402a84f103de14c434c86691182334a0f0c101018e078402a84f10bba14c421641e18b12040604686c70d2a1754062805509e202343638ebb0f16195447e81ef08aa334a062c1ef00aa13c408082fb03c2172c305832f0456031429a873d023601fc0da8d0a8c170784063860b08a63a12305c05509e2121474384431d1d172e08081e1018e015427885cb0a62323a2e5c10103de15ae2528d8c85f7040404681ef00aa13c417d8cd91992334c1978669198a14d408d94d919821a5c06242fb9182078604688bb020307bc02a84f1020237047308e9d065e35f408d81e11b7633e422a84911d8d07ce074809e83c304046e08e9d065e0bec6be41018b9607bc7248d95066a355c08d805509e204040208e87029614cc21d8e84820315ac28085cb1b2a0cd46ab805509e207cc2eb81e119b2182c7428533092612147438d131d1e04042a380e913cd182e2e5845519b1172e19883330b9634f430580411e59182e19883331a7a07bc6c6805509e2182c2e3892e8c170cc41998d3d03de50446c645cb86620ccc69e81ef1b1a046c02a84f10a6601240a5456b8a9a36c478a83311d21153602a84f109a2326c31b883089af1b1c1cf408d811a153473f84d71cc60cc46c844d78e2207849a9808d056237d402a84f10a9a39fc6c883351aa206dc24089370922135c1f38e7109f639a468783a12a351536046805509e2153429885cb1cd1153604681ef094a391218dc561152d07be04681ef06360c6418b8dc11b221534363805509e2175c69e85350f09153602a84f10456031429a8d0119fd07be0f7831d011a36440f7831d0a9a031c2238da08ac7117c449454d863a04ac177860b0d8e1a542a685d519fe1b1c0f985d703c233240b28d8901fe039c4b589690ac625ba2a6c05509e254d42988d9b091a11346d641ef85de023402a84f103de15346a8822b0c1654d436385310d2a35742b585d5852638da2b5c4551989153602a84f10a9a32e429986568a9f0044a17454d80aa13c43c5863705de0c7c43e8cb900aa13c43c585331d8e181c27d947d0fde20342c68ede89af015424b84f083df07bc4518d9483df355c0468e6300aa13c42eb853503de1b1c3c241ef9aae01542788535018a3404689417b92c20d8c4b2408d811a153402a84f102f636841b087110e3e1b3c2a7853311b505ee046854d00aa13c41b087110e3e0cac76f86cf0a9e14cc21d8ec6811b135c04683610e3e07bc0bd835d0c2a54f41ad855d8cd217ea0bdc4d7011a05ec2ae960b0ad635842248cc48ad7135c046817b0aba582c19488dd1b4115766a083291b01135e02a84f109ae15342ae83290622353433486990a62357421d8d608abb135c02a84f10a9a34f41898d8d0cd21a6429886568a9b15346e0832d1a791536194832b1af9135e1b0871f03de08c41ae817b0e221b3c1b0871f03de08c41ae83610e22078479f42fb80aa13c42998ec708763b7a0bdc36100aa13c4984878b1a5a36341878d9480ab05ec02a87110bae1c7c3698aa882231fdc406811084db15ac2db85a915d107a61a08cfc82f715742a6826d1136097c38880550e3e1b3c0f4817b1cda10ec2208e69091239d20bdc71103c201549a980bb007e015438f81ef06ba) (q (ReplayFast.packedGroup 6 0x214c26c40e38656181401a8087045a1e443cb87950f361fdc3b0883d2b42235c05080e301d60c3496e8ef5235e064c35c8d4b034622dc34782c1068e0d1432d86eb106d0c361958196847f13ec49192e520a24b342c28547006a24fa115c22b12361bd407684d10bc6235c24e875b259e5754968422b8c0a0cac37a86b909f608ac22090408457181432e868b109a21544068799045a00142f085850882410a089c00d085a08a4296862f04be13ec0898605065608ac220847d25821ae426e422b801a044c21682290a5a11f4195842d09f6121c24a904925aa065e32e86b9116d044e21682290a6e044c23e92c4822710b411485370882121c23e92d8801b0034089847d22a9044e0068441090e11f48b0400d892a003480084870882400a006c229127210b4296853303d218bc148825f09f6121c00691650882456a006c3ed001a43ec8ab915901da176c2c285250942127c08982bb220e065c2f082b1227e0c9c1fd819f0dda08ac1ee87db0ebd065e40888210b761bb4158913e822719742c286b91b3a044c40b880f102220343a988190ffe2084426830d0b7616f42f185e90c661bac0cb81930d1608fca1583670b01044e32e85851b3a13642f0854b0a92044c4818805104a0c342dd85bd0c661bac0cb883692071d8c11545258b0a03b40438465100a20043b1874b04561782006c903001a110487e400d8a4a183c2c2865d001a18d432e86b90a8e1364406884d0d0e1104376910b0562450249cc42d0a6e457c243844122d108a624382288a4b151c49e44d18dea178c29242298c5e097c21684fb09a208a449c906121c2151c24890e3092a11f47f990db006a161449fc93d25f61e443fb880d224e0c3249ec5850bc6179418687bb09b124e622082288deb03b401a86f511ad1496076808719c2235a114c2290a49134611484d10a4b277c86a44d1892a1344220906089a310b42928d7109a207a4317829104be110427d906f1246438c7f980530c1e181419586b9006a4bec3e48795057620f483d868f0dda0ac485f42298c5e0a4412f842d09f6037c11490d520de41840598ff3006a24e42688d710a4a248c87186050d72348404f92fb0f1a41ec0cf8791213a42fc3cd83b303460cfc6e74939885a553486a8291052643842a9854709225534830853d1552189ca4795ed11fe239c11187b291ff2fcc52d836d17bd08a6059842d045214ac3178291052655342a98aa908cf523caf6815f94de2b7411783792b3d0326064815e8453119c248862f01be097c216849508fa23fc30282291fe24374690809f20f2067c15890bc84530cac30282290f2e1d8446b8fef1fea1e5441e87910fee0cac30284fb093a32047f286b905621a3c3768fea91af00d4681446781be18bc12f906921b2125423e8ff721be00d424e8087013a1d6c3b087f70f2e119c2f192fa89bb08a432e94d283d318bc1488293085a010c49c8071090e097c26e893d11ae07a4220917a83d324fc494852d04be13ec2209115243a488c302832b0cba1a2c426885502121e640f4822d23ce00d4111811b203a029c013493f927e1ae4494493f8882488a46bc25f11ae137249ec53711ad24ee3148aa90c26154249cc42d0c5e097c14989df090e137249bcaa900b2154a26ec4fb223247d490d908d0a6e14b491792290d72181419585470cba1a2c4268855101a1e6426e80050459107620c841d243924b63d982fa925311048f8462f8c5e01f240ec7b30d9d18bea3684870c5e015c02d89250c96207448f892892574d242394929890e51b400e842d02fa18bc2a788d78882422240ed46d00b2236c46b862fa8da016c02c801d0032121c021807d103a423486a906f20c209843178b5f085d18be317861312ed2076a36801d085a121c0be854e8edf1dbc2b4856114322adc1ec8a868edf1dbc49483d9103924a6541857b18ad1dbe3b78a14924f44dc8fa826123252496aa882d4885f10bc5ba857b145d10be2b0842e92474b8429690e68e4f53ec678875a8927248ca36805911b6124c03e442f885e2d9a249d46d00b6121c24985690ac22a44518842f2356486a249d46d1552016c02b801b090e18742498aa516ea2c646518c730e4e315c399838327fa1f9c4229433193d1c9e02b864a892715ec50a8a2f155616dc4928a8304224ca408286c7092655043938a5a924b4bdc9cf826904ea43f2491d46d003a121c216817d00f9248625c89070ac22a3a48fcadd16ba0b6417384b91775246e220904692330cd485f48ef8caa0c22431c3c72482218c4778c1b07b22fda477c8ef07b215ec53249159616245448bc4bb161108be48b84bb045d245e60084c517fd24565598569193d244e2b48ca28ee3021c0cd803301421dc409c490f915a168216fc03305bd242e9e783e68edb043c0cd803302221db409e4909950e29b45188cdb1491241e2b4857b178e30ac5ba8cdb18ad241661293cf1cbd240e220916291ff110482f48fd90a2009c27c80a708e3062c238809491df2fdc2b08bf28313062401348e791ce0ca4188909c91cf42bc18e923c8c832cb45a08b4b0c822d1a431cac115c62b7c5768ae515a2218c57548dd8312061401348ab8166553203cd551008622ac23a84cd096a036403c48dbab022d7c31748d791aa12e4515856916c9235651888cd8ad22dd204cc02b0131) (ReplayFast.packedGroup 6 0x282ea8b8a0b026e28e2583c94d07892bf629f886f0c412ba649290ee8353333420f843f03512b9630a871095c315ec2ba8c0695930b2414a4aaf819602da54bcaaf0b6e16a458f4a8f8f524c6253bc6e5118929ce37283c494e31c840f68ab8949f42bc940903124fe1db49414a498b6e2bf251dc56115050da61b48a3a948f2acc0978b229457047c47746e78dce4ce211bc237298653848ae4a1b8c3617ea4fac18503ea047c1e249dd8e3e1a524d9c1df03e203fa4d0d12d14362a724c3d335265525fe46886e892d332bc6298c3092cb017c12a4961841a06f24aec715076e0d7a4abc6ab09e125461fb82d1263a01744a84819803220624aad13d22460c8482c4953872a51824a8c8cf04b525064a08ffe82774cfc09d451f8a3e2202291c8810a462d4a445cbf711162a1a4a6c6e50bf520660088818928f38fc35685fa928726cc4af836d135d028e0519149088e4542051c45301452506800843d200924fe269893d950231342b28c5089a7134c2b8855f18ad24ee2d68c5a910b22142d385a913dd24e6102896492534f842fd4927824213d2492c5190a36145495e46af8d5e43447a6843f21ad1abe3578457087a3d1a357cf450896431a355c6af0d5617ea0c5c8ad03161682491c2b902aa1914490c7b31e45247e35f86c509e1246e2458542923304443f740d7a632035c16a48e991d2117c2238f2e90f721ec0908674922b121c081490382520d2246dc7cd10a2025244ec89d0d761ae495448af915e40da464c8c9251e111c94448c98876114c94b48ab9ef622ac8eb8f7c915710f421f8f8288bb22ac7dc845d1f6922ae4559297088a4a82455c45d115522be94f929b217e1db494e445d888611747d948ab88964a4a451c40d081e07749ff489da4ca1ad4931486390c640da438c70b0781218e07680e71f69214e1938a62909b08c400f8870906f08c400f81f50fa61c4240cc01b1131205eb048c0890230dbc830480ba872133a3edc329264d1eb623f87a282c305840fa475fa4ca0cd48534753860617ea375c91925451a2e03b85e913bd196e10881048c974e6442f4641865a451a319c8cf04b918be08d80268327064c3d645e980ae12ba2f0c52b29ad176e2ed85e112be04dc4ac45e1826204cc4ba45db92ce26dc097897c8b77291c47f458186520cb4890454b865244622a4ca63171228e22a3d117223a446c3b68ffa8a4b521453144dd83ce077c0de44d783be07c408244a1a65218c224fc8ad0b35124e02c88ab00ed119e3208ac081c7059c3b8401d868e016403b400d803a038c00644198cd22314a1b400f8c0a1f22006c491092a121c00783611a5e0034095842d0086059c20c8d7106de124c313846728525772249c629155217d444e95812a9a4cc2233c3610c4e227c52f88c5125a1584272873f11fd106629e893b0c4e1a44ae687b310161584457436f86520cb48b4435d9bd2089a10cd22b244a1dc480f40e3892a121c0078d2f01c60d844ef954d26ee0d1c0af40e393be007424a8487001e0d84697800d025610b4021954d1bda0d1c10c802502fa038a11fc2e113e9038e071948f116a4e3c11783812b3d038e012802115ba038c45a88c509da04a4181822884330d84aa68347047e08621a3d5ed06ba0d1630986288433086456e423f8c96523c2ff885084330d8423388b501c70e1cacf836e803b121c00783611a5e010ca3695510c62006400d805700b22264af68b5f003a277c32580e315ba24849f8401d803a0f1c249401dab4600340958491092a070ca3680590c622d7c243804300360064aa8889900ae00744ef88a30c96247c6aa8914803b18b42f8842d28da01643188b5f001e0d8469795ed090e1244021801b0032554444c847d092a003409583092a424f3c27c853d0d86103c249812b03860d84431400f9a5e0034095842d001e0a4ca3684870032007400d805700b2249446d8219016605f432584d7047d0c362bd87708583247c451423f892211f429e862d0be213e4115d3cf04530f9ca9042199a66003a0f4c9bf11922ff20c9c3352605003e00784871a5e064c2208926832744d48c8826123e1003e23e800e81c7037caa888a2801f1244007800d01c6064c2439136832700e40cb87970ec2064c2438495250640c4043933281c7003c006844101c5065e30280391c85038e939913523e20cd46e58495205d003e697847d001a10b427d80e3032e07a42958487232649d489b927f25064a0410c8053083200e42c28547021e136c40b800f010e125481841e9890e4a1a0cbc531090a4a1a071c4911252038c220927281c7003421684fb092a038c2958441226a49dc93c902f0072043c04380ed013a04443ad40e3a4fa44f40f49034801b10b43178293001a038c0cb41e9893a13420cbc487032e044c29b844124f9065e8578537250d038e006862f0526097c21684fb01c611f40c98487215e49d489b85330a5a181494192810a8e19742c284d9102e12543cc8e5d2061064e243927e81c70034317829301c6110423e927281c70034317829301c6110489a4113888242aa071c62f04be07a430286f5001a0a4c24a8441205d029e05387cc801b044c006842d045214b429b853303d218bc148825f09f6121c24a822b047e0cac07192c7032e40fa071c32b0c0a038c825904d0d72151c32e85850d16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ca458cac116822d244588b469773159410288b917712c6e2b28c2d194a2c6c4488c3e9abb35744a7807d2a9a271c5e58b5f2aa24c64522cb5d0ac215ec5178a4515053576471894e9ab31e348f44b0b80822c2c4974b659ab22d949084d59889a114c9164d57823a23d2596c2110bae01ea4e3c99d1aae32f44cec631129d20a608d89c685b70b6c5a4898905c62cb216dc82905b60ba45ca4829937a0b744ce455f90524e62062c55f01891f6625784ad28be07740f587d89aaf01e4abd8b81073609c26a8c7790dfd35368468335245d34be1bb837d15010b0e09782c291f7424419a92368e532f5c6978193832623ea37dc6fb0e5135266a4926f087649ea6a4c44708a6499a69bc03d1a6d2b66a48827904c246824abc3f512ad2b4e94f904d0332438a55fcad915a60b9c55f4d4583ea0b1caf64c5f8c622e7a269c4d318bd3506a9493789a7b128403e44d389f6134c25e82e718fb34f463e8ab29a7b157c8b54c5f979a24f417384bc97572eac62f4385806e0e1269bc03500723fb2699c76f2402111c9054d2f8f3a3aac21491212a1e44325c4cb892409334e8468521245d2c0638a870b0d952b6656c8b0097ab1c745ea485190a2196a274c4e9093d2e165ae8f23058218fc2178abf180216dc9644b4f969e334c60f8371150124262b6857512112c2e10685dc922f2c2c48b8b2281e325dc078477b89861d443bd88de84fb2e1413e4a4585b229125eac7170ce92f4e35185fa970b145c28992128e731ce4b03851b246926ae223921a933326ac4cc4a03a59647ec35a91fc935b280c16e82e91359280e50282db17a926ae50182dd05d226aa501cbd305b6280a4ccc999170934b643484b29a57202416a4d27a03600cc8434d25a4ba498c21e925a9a4717ec38a87170c352b6655f82d915b12b4e55f82dd15a50b4ea58805b295e033c1694d1f84a217ea68dcca1129d34668e1831d20f9200e3dc880329b5344e69f80a1010e46d20bac5ab02e92af64bb8abc8f8f032c3e34d0b8406344a054c023015128ae0f68a2a8be752a42f94cd98e76342a41dc97710751f8e4bb87e297df33645f7407980f200320acc159281d25dea938074919f08c4467456f83f215ba287c3a712ed13ae28784ea998f06046634d138c7a3c3a687c71d2b852e661758b989a17188ca1942fd84460bf23a9c32f066242da0c2c1850ea52ba62888ae8924b24948b74d019a0242a4281926a9a0f41b418e91889a07421c889831d23c9098e8bc82632225037625680dc95d3145c5744d0189fe1464858479da42e4794889879d210d0dbe1b794a499eb4c2c60c4aff99ea2bfc1eb83d915d529361ad953d0fa50d5e526821f06ad147e284851f257533fe8f78eab221d33e67d58277226d33de95a82b707761c8a57fcbf707b62bfa67acb2718c60f5460d4ceb98aa0f6c57d4ce987ce21449cb4ce3806a37225b9d5b314c52ad62249266874f564c2bf83a694f7297c55a8a7b16e62ada670c2ab0789222e4458a6d99c2297c1b18a6c99c30db41bc8be299bf44c48f682771f491d4e01187528247048c0fa4cd7920e335c2b68908969f2d3c5164cdb99b62e74188924b0876493a66dcba1089a1104188924699b3007c13182691b09334e1c18cd299af24f425e890719a70dac5344c39987249a421d927497df2fbc00f4ccd87260f9a399c1fd0e664fb2664c87701210f3664a8c3b079a3142662cf9508aa485a661cb4717060f6c5654c57950e15a462b4cc1943215a458c4be9855a0064ab147538ea60f0259bd5fd17d1085e10b8b368607008c15583c106061f325a9c15d0aa9148e5a98523276a220265cc3bb056d32de29d812109a914fe29f854299671cd49e64caf84ee45b2650c0fd01ee07d24a3c94709e1064e0958192993b1bc48878f5704d643d2622d299088a3eea378cc450de209dc13a8f6a9937333421d841e97df38441308d8e97972f2c5f7492b925617ea58fcb1f1ee609847b04c8fa2223aac8ff4c65876e1c8a38cc1830e3206043744c538cd20d7a5ddcc4d08b62eea626cfb508924a4a625c445229130e6226844124cd233e00f88ce8ddf1ccc37793eb28c930aea79852b17612dc601181c103860104444476d8a121db2562cb71158930860f180950fa5001e003808a98330fd43e9802703ea048c1af4aaf8cda2aba606c56515012d6e54c8a9b0b522a825a7cb5b06da2d3a600cb77146e15945c141618bae0582545c5b50b662b3a143c2872901253e89492eb0882253a394c7292b0217ea1c2c03b1fc10dfeaf3838506ee0dfc5454385870a298a356c6ad0c350e260ac84e6870b0e241c28a54854347bc8f991f923c247dc150910e97e7401c7fd4befa43610ec9084bdfa226485c18f91e4979f21b47c5497f8e46195408d897e97971134220920e829b01140a64b218b4e2c825e3d46712ed2eee2208fb2974b116c2208f5c974311042269148973b3cec8a54a35a3fe11547c4437b944628a41bd8a349717482c7c4845723fd14fe2ca853e9713482c221920096e736dc5364b6990a23b0a5b3c03b20a92d9622c92149023186455c436f90220dbc19590e6965308044c04a4d8d560d6a523d471146115265238c1687031aac1af43698a920da41c08ba086d30da45264ae595ca0a52273c4e70aa52c7e13b826b21fd2c3e5ab86df1705) (ReplayFast.packedGroup 6 0xb4e5328a0d1066294a161c07d06ea14fca53804d04561cfc95a80fd08260fc407b84b705860584169848b0a7613542cc84d511a24f3c2e1855f11a90b4e15882d285870134a33932301fa1cfc20983c7294e08ac25b86a529e651ac1b9867705620b4c1ef85c30abe2d1c5188b7f17062b2c5bc872f03f20b0a2afc57b08e711cc504453f86ea0e5435383f50456369c95a853f009a01f4078855f16ba0deca3385870d8a16543d982ad0b2e13549a0861728de170e4ea80a308a610ec13091ac8b2f122c0264595856e122c23c84d511a2242a2c3cd41197d14fe363853f2aa216222afc92304661ecc48d437b86f6512229bc5c312c1149e1f281c2831b0d446128e5f031a32821b9d5cd16be149c1b944739446289c9e58a36885f0df45a6441f98fa2f321bbc9bb12be15944dc4263982e29842b28c0e84670944351422ba8ce01f41159323256a08cc131827191ea108c0db872684c708cc115804100f6016495a814b11ea01f4026827116be0ddc26682630d221b0c35e9551083e38845f7842e883f03f438c85d684c7013411580411d7a4ad40a5807b046609c447a805906ee01e4af6807d01ee03f430584fb2966175c0d693a504c50dde3688537139109c61198631025a47ec22391f0846708ac95a88f5009a01f407e804100f64c8c11983f10bae06b4209870d0e7e2f1a119c22b256a23d4026807d01ee03f4020807b00b2182c0a59323073e0e54353930b04662a5461281af090e14e2115c04d090e0ddc115827100fa013425b92b5099a11ccac3855f2652107c3c189c92aa2582c160931919ad107e5a78595083d157e02680fd0d8a0e541f884130d320ac43c084f585a63bba239c27104560ddc1fa89c92aa2119e361871f0d31107e5a18a5918122fc45a78ed527090dde1158bd1256a272431685f106ee0c240c9889114b10dde03e804d04e208ac4e4862d0be24ad4245847917a20fd4a538da709ea119c1c3841f06ed119e13889c92aa22f4435986c90b124ad42c3872918ca33da1bbd10f2106405c8f791f323f247dc1bb839684574ad4138807d009a2724aa888c70c5a4c6448d86c70d864ca423c848b08ce1354468822a88cf13ecac08da71456098c681843b2112445418e91e684c733fca6082631d5610ec88a427195ae09c41ba946d0a5624da1bbc10f12310dd6026848b2abd09c6318836500863af4abd839b070e09c4531837714462cec1ba91fa870f16048879083066a47f21bbca630c4a52821b2c91b00990b06a6b95cc846f0df41bb836514cd032e4d5922c809b21945e58d5d058201342af836100fa37b49bb865b0c7e3c1406584730e1612043aa859711a21284230838708ce08dc19494248b2f4e1c6ab455f9aba01f42af932918bd157e6ae804d0cb6032c31f8473042237b41f882c1129e4c8c95a86312aa2177439f838f0d8e16242af8c370b2e33544378afd112315ec603437b86f60b9c16e8b8c90cf0cac75542c18582219623e804c90632884519472787e223d410787272729107e5f88a5907062d0a160c41f058234f44a742c180fa0b04ae09551129d1f2e3d985c8858301f45e580df0582253a3c1d1ef0a32420a2cad10f21060c748f0441f80fa165499192b510a2010c1f8954d1bda084445494670bba08bc3c1873f071e157c4a786c7089a107a3c1cad700fa165499192b510a2010c1f88ded0422519c2ee804d133a30dc363894e8f034e6438f455f87e223bc182855f06111dee58a897d09962c4a3b3c64312411c9e0d688308c7f034432d4595873e0e54353804d0b2a01f49919467256a37b4aa682330c7e0e546d38079073e1b1c61b84d28c7f165403c8bca86030c041af4595809a11f44a744b9ab3e2a4c25c8ab284670fd411945879a4e00ec01b8fe68b03160482a832b21250b5e25782d70959152e88b83352115107689b836f24d24a1c9e990ae85835544316861526320b021fec7b30d990e1e141827522cd0dfe53082dd14710dee5fc82d917290cee2a5908c867323ec88f42338b0e2c2c1af412d86fe0dec09683872a6104b6aad8b60809b01f42ca80431bda135c596807d138e165403c804d01e255345af80431bda1e0409682330922527c5ae857b0ede2b648744233aa9a03c40968b5d16be561406f84d309221f2c0be8b850d460f9c2bd85610cee51849e78aa31506296c55583611da104b606793191a5621fc3c1404d80fa16540218ded09ae2cb42ca807d2a9a271c5af958500f237b43c08491009a527c699404daa9a2d7c119887f0922010c03c80df078e0ac43e585f10d463c8ca3086770bc21a641b08395083a05f41af807b100e0bbc026812d085e486c22c9220825b2fcc31f8add122e08bc1fe87e50f8a0ce419d8035033604b439391b8846705543a8877b11be1d9c119839522e91f2e2fd887f0f960e5436882710f6612f23e5c35f05fe0c0467447839e46314c4a94781997a165236bd60b072a2a3a2cac94f0c3a01f4aa689c717962d7cac28ded09ae018c6ae937704221cfc32d94a72652104c06583610d8e1b041e383df07ca12642d29323256a554431685dd09e217c49bc86d70b2a2bf44378781179a0b745dc8bbe8f0330044588b1b0e5e1bcc43288670ef21f2c3c08a2f0f062d44565889116ad28be5178a272aca28923c1c5650f062b1a58dcb7f1636)) (q (ReplayFast.packedGroup 6 0x9fc7c7492392460d2498e49b9a23a48cc13f8f909357249c0a587d302360d7a180c7e3059e07ac180834892f31154224924689532cac58184a916191cd61f883f3042f25e457a8735042d2676660857b0ac228524cbc255190e017425a49798e6a2cdc57a49598b6e16c46538c5b18f235fc4fb495387b62d8a4a3c4c7098a265a346c6ed0d19163e06a858e9283156c2ba8a5a927722441988f62926f14dc2b68afe924f004c6654925a1923fb4af090769243273c4f783d912f9057604a815c91ff145c27f8f1291f726dc5f88b8f1812081c47d466f91fe19ba48dcbf717c62e4c52f8d0b182d115e58a8afb12fa35fc58242a39e962434151845721da066482949198836181430092be922f315464b8c711afe27ba255c3050fda0c1c02c84ab273124367db928d08ae4a923a6d3b90e99242e60585a91809169e2d385b3182924265628b6c91ff1444289929091a31c3446844f798a22c4c1ec8c94877f368c27b83be8e9b1d3495e84ff25d119be9538517251916d633785b50b662bba337caeb0b72306a1dfc3bf077a19bca1648fb8c7a29f2475c1830b39237e49d8c6291b32c9c2d68b1c91ab11e4af842658a22144c8a98fc504ca46a2468c7150e3a251a160c2c104e20dda466c30727321fb245dc48b1dad22c60439108915b4cfc16144f5806e400a269c7150e3a1c844a3441f89ea134a1bbcc29190a30ec9228c8a818b205c20f8377018a132c52f44f589ea45a4199906091233f3c65a92af08964afa2d1c8ad0b4522062dc8aca90df0f649cf486390c603b40778f2a90cb406490280e91f11213e57f84c70ebd17662ec85fa904320846258f5a904310e42288f5c8f3b046c391417b82f6250a3c1d5f92bea57da3bfcf91243e10fc90947779fce03a4846475fab321ddc4bc475583d630820fdc1fb12d51cce10481ff12b110d62db84348e53315c2bd8a3a8e4f29b40f0857b0ac21c261b18a6a8b7716ec55a8fa6850309d41408f5e8e0302e402543718282215a11bc23706e1063e00d818e8de33eac0b290ae86e30dc4a6045e58bca2fea1b5c36b24791bae22f8fbc8daf08843d984668d1f552c10a4689a2323e3c13d91f4842b085464e86f11ea1196e794877f23e918fe523857b1199063e00c818f00bd17960b481671e7914fe34785e50d1110be198925e86e310bc29f436ba50e0c7c89b4237846e0dc452a836b14a10dc61c1837117b5189602f93d68c3316c44fb46178cca1a622e5c2871701170e99585510aa618649c145bb88aa10ec7d445998ebe44c22cbc0590615165647f85690b75161e43484ac8abf31a42d98b208a6f27b46758bf08a474bbc29185152a59148e97795e5121909c61388b5a8a3f2ba449242718aca09c227ac33111d5134e3759140894751dc01343759042213a1b9cbf117d6302c6038ae70e6a1b7c2db873285871c2445d42c189463252151c2a3207606747f642a3833e06648674271991216a4641404d809a02cc03e422b8f3a1ca40c98eab16cd06be36885e12b990636456859e83031c8438986ca82470e1c5018a6280f743a41608a4b05b22a2202cc11f02450136026848700b20fc41518041009a01f49919467256a3af407b80fd04e2177447a814b035e06b40c084130e1a1cfc1cd8cf5152a309429c4059809a121c1518041009a063475e807b00b218c411580f100fa03dc0808b5f1a5629120c6c2a300820dd41b9818d0546010475e807b00b257b403e822b06fe0b0a0c6c22b06e60a8c020807b00b22d7c026807d01ee03f495a88f50c163af4a3380f1072a0fd43538ca119ea06bc54a818d0a710dfe491931886eb4ad40a54373825a0e7c6a442a3809a121c15143658a462204290851e85830b9c51f42a38546013403e80f704560d941b983750582582c36181010d8e4c8c7828d2b0abd0b06151837306ea0d941bf873f09ea08ac16084d289eb08c49d186170e021a62269c5c309790b061b2837305460b021bfc37306ca0a8c11582c109a50dce0268537054601f42c3822b01fa0d9439f841307be50f41ba8101256a0c241b98c9b16222b841bf437385464ad4184804d00fa12dc27a829d19360dcc603857514bd161e1ba85372c160d94151807d04560e5436b855f92122eaa29bc37506ca0a8c026807d01fa03dc11586d116023c8c1ca83f10e7e1b2c2e586a10d4a4c64493886f097a107c16e8621177e15945de437586ca0a8c03e822b294e369c269436585462b5a161c3950b0e44ec6a4842f21d10a8e1ba804d00fa03f407b822b05864ca407882a306ca19dc348855f2c161b0ca338d2b16ba0dec29b93c3157e12dc137857b21d22aec1738a8c8abf0dd403e82c3265208ac2ca822b05860dd403e932905460d942c380f10d22202402684f5096e0ac49ef848b275a3524217855f08e711cc51845879a92530413a80a28a7f28941b18a288a6f08a429b848b0c5a23649c0865685470dd403e82c3009a03f407b83f5054614fc2c386c3118e18b4aa895dd0cae165c43a458786ea14fc03e804d04560b0c99480f70b0e16562ca8b5c8b2f0edc67b45959a92028c2bd827521d1161e115869101e2347c695453f80fa0dd402682c301fa03dc151853e8abf0f9c141827520ce451474f89408a6f060c29b453f8da2369c080937885870dd402682c30d8e246a1b9c57b1936) (ReplayFast.packedGroup 6 0xdda15ec08f056a18a430982bc85b7078448d42d9891e03ac04782d91dce122c266949f011e26cc77394f511ca0b6caa8931905bb465403d42db8d921b1c01188e506c2097c31388c51e5a0adc3de82db0c920ae41538217233619bc21f824e85b7008c2ec86550cd6085c29c874d049e01fc84b837285b3023c3148613091e0af67888ab883530b845c740eb811e037c0d480eb07e20844a7a8393071e0ad41588ee7267a25945d488e91ec622ac15e8d2081d703ac15882b5011e037c4748f6311561ef415e848b08f253ec690875b0ec609e413b87a70fee1fd47e18fdd0ede536c1cb87b90b5a0b7416c8c66857b3d8c30386011f86112495640eb891e03aa137c2bb0f91089e5688ae3141a342c56f40eb8352089c04780eb06f609bc5d4957d1ec624ec197831704f209dc3578a791f4109be773848b293e2afc16d957c81d7023c77395e901d60dc2113c25f011e3b9c7888023096e037cabe88e91ec61ef4245847910fe527c57f82270cee155c2b0857b133a07841378aaa844f3d8c49d8919044e027c3cb819f0ec2235c15e41a9811e06a420382b50c6a55ec1cd4635a67a3b9c7888211053220445254407891e06a40478f1126e20ee63868ab885b70f544a9406f805e01ba15ed2b125b610f496141a9aaf60e62075d3df054e4fca047d44301d6239404782b1057a06a436386c907720fc41ef840707260e3c2558f2d08d22a5416d8f6904ee098418f8f7687730ee4234c46908aa3e321dcc08f05620af438241a9811e03ac31886292a6e17c430983b907e20f7c20483e5071a27743f684f10dd214940d4807f28d62aa227cca6112be0b8c51c44699f16112490743b981d611e4245808f056a18a41dc85f10d2a18c412f839908d22f5c796827d1b4e1ef497d87850f2e14e43f98905072e2f7a234c39914c6369c68643b9811e0ac415e92f4867b41547559086857b4da4267418faa6e550c16840eb96f603ac34f8ba7031e268c1c78a47151d063e34f80eb174e0e4c38240eb811e01d434f8ba7091611e407589a313320fc41ef840707ca0b6c37d867f11221a5434d93c509d22a8c5d4818f04b103ae23c848b011e0ad447482b1115602147b187bd174e1a7c12f8299015608c400f83b907be10241c68a2113ba224448c84f91a424bec17180c1057a03ac07387910f2e1e9c3fb87611a7e1dbc31a95e1011211a40b986e1067a0c7ca628a8b087a3e7219eca6314c22f9460e872d06791dbe7e38fd5087a3efa1dcc3b911221d044ee46fb935a2ce45c382e313350ee65d98b2f0cfe1c420fac1f5077213c234fc08f05622a4a27ccf63006a224448c92fb1a421e443cb80e70f4e1fcc3dc8fd30d3e3efa047c08f288512a62548984887f181497d87910f2e1e6c3f98d4b072e4a221ddc53914a213e2127d291253210fc7dd408f849e01d424584cf091e11e404786312aa21b2451484b503ba07ac0f8930508261bec4d1876f1469023e23c84cf049e023c1c986292a6e184c25a833183d62ae2047c48f049e0adc267828f287211e42458075011e1acc36388c50cb21c1413e8f2d146a33143de833129a9023e14794390c5254dc3a08613096a07ac0f8808f09e20ab41dd932e8e231f0c5d64371842e55f2127cb7b0e22093c51488a50e0a2e9a127cba7091e1c442458ab5056e093c4d1820f0121093e388848b159a133c54694390c8e093c1b84ab5899e11e4388848b091e4c145668ab5015612d255ad4390c8e091c1b8c37115ad2a4e9b484cf16f51c463888b7a951f2ea454a47118e222a3c549838f0726291c5d48ab517162a5654a948a956b1c445478a93071e0e4c5238ba919862e9c54ac57b10611c465bd8a8f0e222a545d48ab517162a8e551948a956b2a3c3888a951752330c5d38aa38af2266254ad57b148d1c4654782990462007c549838d16f62e9c23c84cf015612d40f281dd03d620443884a93974e1d7cabe4a8f94522dea546c4cf148e50e24abd38112ad2a2e7e2831f1f3529d61f38a7507312a26ac08b5f0c5121961f282b71aca083c2e3870f260a0b54048486390c6219253ec26b04c23d7a53ac94d13aa0bfc1e247d9a9ee1f62535ca3b1205299e9e2862894a706740cf8ff294a354742a14a4b87e20e343888298948f133c5148479132d29165608b4716964e9c59e4a3f9516242251dc7e309da0d2251bca0d0afa2baa1a4c349059d28ce4f58a010b5a27da142c28504f23d82518d22b209a039c7ec4a2f953a259c1758a80906b199c33486912b1d1d7e59788350ebd28ae27d807f26f902460e0939b0121271e77389c71dc128a626784792635289e4dd8bf705d6305a1b8c14306e128966048eff17e128861a794fe93b312bc25680d91869074e57b8cb313b20ba40e943bf8a6e085c1df8364942b11b49c04a03a86e27b24d2cbc90eae15944d244e589ca17ea4f6c3810731240e16781e503d6240a180d573060127a6118801e91f7245c4f488fb18a2324417589ea91f74d8c47d49e998d627a46278d7f191923ee53a8a811d2e2a6240bc81711f515c612482470bf64f8442b424b834e1d5c2b88bc883130e641a7824b049a0f9c2fd8b0727c206224eac1e3076a0d7a4e3c14102862da24c0cb010789252e16887e3059e1c7438b83490236252a46fcc690abe237c4c08b99164509fea519119245a))) (q (q (ReplayFast.packedGroup 6 0x5334003408f800e1254243847d092256bc02482cb053250c4998866f09264c142a9808f13490b6635589aa85970adc02494cd05963bac16c8141260e154c4d282f5848e215a16cc2b7028a0e24118801f0426153416389a48597517c2568f23015508764428a3283eb215c12e41d39f1e446490d922b23d2489480f9229005e014410e40eb9f2a1ad47c9408f91322f5441d4007811e001c054c2930099001e04780070099028e15381d2800f023c14682cb000e0fc41c9869501461adc05482b108123bbc3c040a9800e0b2c1c9869b014602cc108808f00e61a542fc828d06e650dc9b8870f26320bd432a8021028a22ec42840a3811e001c14682cb07261a6c1b994311176253a003c2cb011e0a3412f834303ea02bc05482b11dde551400380250bf2564434a869907221b1435f84fb0b8e1c644b088792b9a55544a78ca1009e5764051400783ea0d0c16580af01525514047828d05623bbc07586c5000e135c0be87810d31001e439820d032201c403980df04be03dc245847912c2236c095811710fa013ca89800704ca027c288914e81530834057808f00e201cc146802316e202a439e8567022e14d401089ed09161a64a9c86c52a8a4f6c3c041f5929e0b2c20d83e707420d0c047828d05623bbc15a83c700e6097c25b80fd01ee07d423c84cd28ee0d4411185f902aa0ed434c84fb1392028caec8d0705b20aec68c435187ce0fcc14683510f9a1b1435f89630d4615aa20dc3430166008c047834300e60b2c15b80eb07221b1435f894f01fa03dc24584cd03ea1bec4648735042e0a9c15595cb0f02548c65b869881d7023c146839914061a541fa86ab03b6553407584cd0e821e021a1c343129d0d4634a93c50cc629d21a1c9c914521c1218bc7e3059e079453942d3842e0a9c3af42cb929e023c27c807101f603f416982cb07ca0d42165c08f059613e407d80fd01ee0b4c1c6831707be0adc37d82f50556195218bc2d309f2023c07b80fd00e60fc42b1839305960e3418b840909560d0a18bc0fb01ee03f403983f10ac61bec18b4343997e298c24585430a3e1ba217ac02319920ada169c2d3072255ea169c2d30dca0f8c04784f901fa03ec038807305ea088ca22841a85eb023c27c82d301fa03ec0388073096e0bd465f83430837122c469434382aa0d0c44f88ed1a1623e217ac08f09f20e6416986e5056203dc07e80fb00e201cc146825f035a0bd439087250e36007c0278e790d4611e404a841b004a05540a582bb09f657646c1441b8bf602dc31a42f5811e0b2c27c82d30dca0ac40d687850732064407b80fd01f601c406f841b051a097c3c587df09f63c8cae689c9014613940aa809f2bb20bd415d900a8f0b0e6407b80fb00e612dc23c8095123615ec0f0889f0d4a548a372c2d3011e13e407e80fb00e20d462458b7085a7023c27c80f701fa03ec03981f505a60f1c15883e707e61b943c28351197d1e161f980fb00e612dc3c683b5876a230a372c2d307ce0fcc158808f09f201cc07d80fd01ee07d4165828d0dca1e1465f46e587ce0fcc15883c701f601cc25b8227076a21dc65087c3023e1b923e1c4b7078e089c1da83e705620f145398d22876b05544788e8b11f10d461a883b519411e3643b8ca108f21d523c2c2232ace0164372c47911b50b4e04784f901f603f407b82cb051a008c15b8cc905a60e4437286fb856e008c37d46e5804603ec15b8cc9004615f41e087170dca2f4a2bec21711910b4e07d82b7053a008c03980fd01ee07d425b839907ea32843e9835105560b0c5318b730afa0b4a37dc6fb004254e402c46fb8f9a0aac18241f5828a045c2b1957f00421c8438981f52a7113e64e4808f0df61e14337838d2c1a0fc416580ab0f1a10244778cbf14c615fc27c478d899e11e425a81dd03d60ee42094785811e19bc0208145289a359402b870f11a91dbea26872d836206b42eb46fb85961c144e442cb8596253a374c57f0c410b2e047828d05960ac4370ceef10150b2e047828d059600fc15983491dde19ba165c2cb129d1ab666a85248597023c15b82a9051a50e44bb82cb10fe133c1fb8073263201c407e80f70f9a1c5c43d88088d3f4a54952843d25190b2e15b82a9051a25dc34f870f0d5a01cc03880fd0f9a4dc416546ad851a202a34fc28d28724c64267466f802a474220dc9190836454c2fe91508cd74a3420b914289cb1ab427242cb80421c7415b82cb18320e6232ac41310e2548216ccd3705b118d60208dbb2992046c33a46138b1e12ca137c05304dd17662628a968b1316244de84c7182d162626484c51375130e88e95d9242510fe26890de880f0fcc182439ba51657648a0437798de4f245a943738176219218bc2c30a4907d61f383f303e90b663f887910f4e249418e9249237e57848134227844e2bb215ed55f15ad099601b84290fea1d8c3cc809d29f6179c45840eb819e25dc146807300e23bbc1cc82a91831023e234808f2ade0b6415a80eb096e023c4d9848b08f20af478888e505623bbc26686c91e5a1ef454486c10d8e1acc77383172aa216241b98211071e0f7c255863f1ed22c7c13b82611eee09943c64373872a25741af897f07cd0c5e36486c706c20e4431383930c92162418b815509860dc61708c48862f0f1c2fd890f129a19ac29c874d117e24f416d82c125ee) (ReplayFast.packedGroup 6 0x121c055808f0e0a06244ef86b301ba01d405a842b0a7a19cc093818e816b001c03080e9011e0aac3828739056a0ac423e84870312277c98b80eb07ce02d425740eb93be126c1d083e3279e03ac3bd821d1ca2131c645418984a648ac846922f203e44640cd8d131bae209a06ec1930b12094c131408f800e11f407482b100c20ae49b484cf13be023c0e991b6811f001c03080e905560ac423e9369099e277c047842b01ba14f444d8a3a81bb001c03080e9085602ac03a887f08fa0ac466a8a6b16de239412480dd0bf613b4491410b98262fd45f08a5d1a162e42075d1b910c2489a06ec2b1120609240c485fb03ba555c33a408f86c2023c8db908d245e489488c81f30216353415c8816811f0f1c12582b926d2037407583e30432335461288eb11f6023c290850721c108660f48a250b66289a075c3c707ce4f3c15c936901ba03ac2af88df18d22c8c31d8b0881d7115c4ac891681d3001c23e82ab015601842438495159a03a421582cb1aaa03ac427868b043103ae20f80eb24090b2e15b82d309f614f416f89df09620b2c4d142df883e40dca55929f253642fc1868aea81d310b416f8d5501d2213c10c42df856e0b4c431834f13be12c412542cb965e0e4445642ab8922001a131d119245e07cc6ac40e981d2481210dc05b2c0108664319111241a421419a897484274c6c4cb40eb81d62bba0f9ccd32455062615882b50492091c2fd88d307ce15c49f082cd094502ae055839e81d34234917922b01d6148458b40e189622762055c00709221254243847d00c201d407083990d5602ac0f982b101d20f8c4f0835f184a23ac0c48299008619bc03b830b0bd219649fa821325be4ecc19c8443203a46cc90c908905be4872109d08d2456489480f8d4d0eda48a2074c1f3056202ac003807507321aac070825f09221254243847d00c20f9c1d089d504260a4c31495370c1212b410c89e32766098c340854b0cfe19e4155821b01d10866846922f1f1e48ac80f9119236e334c6a682190c0a01a4690421387ea0a6402180770426175a0f9c0ab01c2097c0038491092a121c23e806106c22b346aa82cb052654dc25681f28597124424a8acd090e11f414c804300ee17a4165418f8b1e21a43d140ab800e01d41cc86ab01c2124424a847d00c20d0c15880ab07c627841af8c2511d6063c0c48298831f010c18092f481570e641f380ab031e4bd2055c0750d560a64021807726160c0417f80ab14350d0e0038491092a121c23e8061159a0d0c021829300ee0adc2f482d313be107c95094ab14c6187c576434380c2001c2488acd092a121c23e8075068618a415b85f10b0e0b4c431834f13c60aac1a8867f18890d464da84bb13790d3e20f94ab12e90d0e0708298859735542548b8913be03aa155c9e5097628120f9c4a903e6218c9009205240612744bd41f381d6278c13186ed0cf6408488e81f31f21098e91184451f2903ae91786ed24550386003849500c208c4146828f07324bfc12280e080bb12b4257805d2ac5038697a819314c603ac2bf845f12be28e4530902308b603843d8425384a600cc01c900284a7418401a8ff281d33de480680e9236d094652994aa83a74894846922f0216446206ed2d722ca4774972810b21c5034e7c880e92041023e87392e10a124b92030c0070922012403082cb09f614b40478141009a0e7c1ca83f50d4e034c24386c908fa1254475955111c618b427885f3095a4e044d189df07c632e40e940d3800e0b2c2968061011e0e54995839f0d4e01340a084fb009212447918b0108fa121c24a80d3175218fa069c04d1cd6429403a867503a617ec4d1825310ad023e00380610092023c06986c1072a0514497811711c60d7a069c08f00c2001c165852d009201d4a5f8f23160211f41ca8145125e153c10986a70042045c2a6867506be121c2fd825101b9023e1cf8061800e125423e808f051e01242438293092201d4ad794cd00c20ac44a580d311d605041f181890d820e4446294450e0a573427d80750556163c4ef81d283130e6431495370e82255a069c28f028a24bc1f3811701a64f844624061800e01d404794cd2b5e125423e828f0092121c149861d09220d8415b818911d60504983930500c21b243608391118a2ec4155829f11de0c1433886391306182c0fb89a50e5228f4131834307ae218c9019207241216144fc4343994a158465842ab89f619d438b85f30f46277c4d281d280c318a406985f100c20aac50f4189851e0a4c03a8145125e045c06986c1118a189c33a894d0303085c5dd40d387325254314408f800e012404780d30236051414f83e30ede5624a2240d3811e0ac40038495090e11f402484912b5e0b2c27d8189028206b40d881810532034c0e983892b9a0d0a0c0c075266217740c08a7081a701d4118801f00be009c04a81eb01a6154c4d24189856201d4a18814507ce0a6408c89810311023e00384910092121c24a95af011e11f44979307069e0d441b9829886a30a342a983431f1e486c225922c869f24bc08d834f05324cc42a989a511321c74791850e869f0d3c6728553060a19c44c189a4811f023c0038495090e11f4024849106a20b2a1c4c39926562aa21a8c35106e751342f489df01950d4627d81d306a2051498284af13bd0d461c483439552277c79184ac8597)) (q (ReplayFast.packedGroup 6 0x27c416856d0b4a11e40c583a11cbe0d3c334853904e1027e31c863d0c764c642668a40811b0234026829105264d1404895dd044a020400780fb291e189c0388073091611e40c583a11cbe0d3c33487a90a721d3498c82d90b621604603408d81020134048948f1115020600784cd009a0a4c1488091001e03f407b80fb00e201cc12f80df0102027c046822104be032493395d9118a13fc33392768193088436186bd0c4e097c21d804f231e23142b586690cce0ae4154923b24d6352c01387a10a9a2054680858c813f023404f91c70876471204fc26f0bc6181c816918f24ce47bc0428240811b44d421d91328103003c0268293052203ec12f80df01920234040809f221e3ff487a91352266440c01b81f6813f08a41378ce32021023606f804d04be03ec04680fd01ee0704114826f1be640448e4854d013e19043e6819109f656e2137cd21202e40b4804902f007a183c13741c181fa03dc0268d8f221e43d4881854d057605543e6408d8382443c7fe90f5226a440c04681f7a9f6183c029875d1d6d07060fb82291a420702114c6050c0e49c20fbd1c920e64fdc8e241c1a05a40d49fb8fe8826b03a491f892f2822171ca4f40c9809a0a4c14880910c4e003c245834f044203f407d84b7291e01c403982b10382032498c8cc90606548409a86732b9a14e43a68c6f03c303a427c4135abba48fc11c82170596089a064c091009a0a4c3d4400f81220134149829101665534af684d7291e03240fb800f112e119c61c859519b619a442f400f809a0a4c04881350192523c039800f04520dbc0f0941119b508a625c8add06f230e20f0c36f28220daa007c135045e02440268293052202ccaa695ed291e097c0f08c1717ee2ffc536928723ea49d48c9913720620b842198431006a003a0f0c091016655345af81e0819302440268293052202ccaa695ed291e2d7c1d18229019223dc2b088f2845301341498291012204d405983a32a9a13ecaf68ded291e189c12f817d04520d3c15884d50607253418144d5842e0da4117839a845302cc0268291012204d46f6954d16be0e8c0be84d5291e189c77783430f8e20a4583822889ab189c24088c5269224ac010823909a90e8e31387b303ef523c30e816f047d04d605980d1009a02441498ded2a9a135c082820d026a07dc3d495c083ef009436181f70e3e23120fbc025106a21a209ac04d00e601c46ed802701a204140fb8091291e187411f40c9819204d211fc3a3047e25242bd88b2847f008c1e381550c7a08fa1d1c3a3123911c602795d91b3d024602680730122124c1ddcaa92b0218a20c3d1ef2bb2443a048cad708f2122c02680f7099a003407d85ff00e201cc04881870bfe51e41dd815d1511061e2388187004d0246245804d01ee229c266800d01fa03ec03982b10122191232ad1392bb249b2322ca710ac6557a320d5d90c0a4714690902c8483183c12043bb8d2a0eea2b3d2172bb24482251c4a3121110d621a8acb17062dd42718566886b10d42db85ab16ee138c5be4435958e2b3c27184348c6b1d3c59745058a0a0e5a317c4fb2bb1187e22a861e82530794094461f88763f32305c42f020518267888ee7041a2abc76145f98e2e0abc9d4459384da164a120c2bb00a609022d8c5b1192117de27e851325c1177653e8f708baf02cc9a745b3800e125448a41a997e206a460445b1ab1a3142286d0af24d2143494045a795ca0a6a2ccc8e7110d112e3c18f6306562242142c2850895164e5cb8c1d05c22ff22b8c3f11dce4cf44b240a5814a3c422afd0a301fd082634e820884031a742af820113a504a60f581290b1d159e2d885b716f107ee0fc81fa8abf1a741048a868a97292462e4509979e21b47ad82611edd12ee25d92108277369c09d44f9980e1efc52c44ed848a50e2272c1f7037a201a104c2091271101e20388ee89a706b40a244bb8a324232255c5cd0ba2174c63944a98d120a061408cf8894728fc4408b82893b146427f8d6c88af4e2c1f3444b995e3f72221c15d16bd10be24380068837233c12e418580420614156441989fe418a204c0eb024e298a155c0e71fe5034e51882ab01a5098e0a594c904c50f0e8a19243062249821dac20911710e863aa95ec85ff0bfc2d38c1b0b5a30421cfd2c91fb2112c97141ab83ce06aa1b9c8211e310da69d280e880bb4c6c02e42338c8a08ca1aec9771a550d6e012892886a3088c317434f844217ea181c30307850d0e03988da8673088c20c4333843e20da186c223109906ae0ec81aa86172e845ce430187ae1bba0cac1950abe236217fc90b180d0a96152824d0bf505760f181eb02b90b7e35581f2833b0b2c0cf819d1fd10b4e01a835c838322240e0414382860504013425184a22b4a165d0a724c2066c81542ab81de03b479b4263822e155210cc369271e0b8c9ce41f38eaa0d6a0e9c16702d23d220e8c2050e65064e404931c81d3064c07481d10c82416a0e8c327064a41a20c9c5990ea644f41999058831f1c342694127824e53ac193832b228106268b292e5209a17dc96e40eb81d656f20bfc287275e0852093d4eb085e44da075c6b90d764b9a074c32906460cac86240dd8fee119205ad23f0b26085c44e8a6280b3016418240ab8e761014a7687e503a23542047c17f0129018603080e9056a0ac4003847d0556) (q (ReplayFast.packedGroup 6 0x15da154c2b305460ac41108231003e0aa4248847d085a121ca678d7102fa118cac281590aed0aa615882a3009a0a3421182b300e20884154834f04923324161869906a6171c1068b7086a708c400f800f042e0f041a98d1a85870a8c158800f11910aa615882a3009a0a342118073001e0884333866305860aa45a98729139213546a442c38cc619a42f882b105460134146842300e201cc0078221199209741e095950926122ca4f857c85470b0c15182210566040c78889b3099a299c43f86c3070a1b5c3168ac90ad50e16313843d08890a8e1c282c304e20a6c15884230566040c77384870916527c251807f054624342028ace870b0b0c138829b0562108c15981030442271c24384e7070a3d8cabe8ba706460dea1c2c2dd0709139e1538cb32af90e9e1388b8085870acc305415f800e0d62053c0a710a105660ac85ff009a01c405984b72a9a135c2f1800f06b2155c38687150d5218cc067883a82b3057c2ff804d00e602cc25b954d1bda178c00783a709ce08bc30c817d02b21b6461587cd0612051438586c519c233341614619885a057a273c15f085a178c02680730bfe0e9c1cc84b7016655342738850874f02cc25b954d16be0e9a0afc0070c3217fc026948f02be12dc0078b9e8c3322d42bf84b88bff369c2f1c4b90ad23b642628c748bbb08e41a84595892a001a2bbc2511339157e22d84591f5914a685c844f2185142e89b95d924d110fe32184ac8767268c003840c8347068c869845508a60eca0d1c487087e068c7a7845b21cd10fe878848708b2439a1d9cf4f034643c219fc25f0099068e19f81a321a50cfe19f90e7001a01e424d825f20d2424c24a847d087e3fda19fc1a3090e434a0d1c00f0866097c148829320d2424c83890b704761e443cd933121b2014c3078d4b03463adc15c833f068241fc13b82ad07660864ae986348a0b0c4413b44718562104a20bc335082d0e8e6b393f71e0d09be9098417223909860f281dd037907b654b8bae836b16dc30c41ab8aee324207cc1e5035503d671e850b1c5d03260da80970192367c00f826101f2013c07a852911fe57620dac0c9009e03d40da85171c7906d604b80c91b3e03d471e8097019233b470680c9009e0c7c0a6841681f3025c0648ced009e03d40a68d9f01f238f47068e330a3a228207cc0f5036a3c6c04b80c9029a013c022847109f6142c07c41b58192013c0a680971b3e03d400f823b0f2e1fcc02284710a0a13ec28e94c91e25053612f804d0bbd03260a681b503e2077c24480c8836b0fdc1f8814d13461094668414d829a06d407a872503e21c4c0ef87210d961224149847f0abe1e8c4ef8ce708923b2a0dac0f52966053656b81ed0e4214b41d140f581ea0fd41f8823701ea52fc05983f707e2268c70841478e4e1ca207ac25f012e533c0278d9f0c5e0fd41f880f5028e1b1c1cc414784de36ec03f80af0cdd03d600f8231029a06d414a8045028e19bc00780f4829b533c027825f012e11c40a684550a2233ba0a6c14d001e19bc656414daa12007a07cd4c91e1903d607c80f5029a27a41ac403b807636ca2c6c9c500b60d6227fc5190a22423a114c22906520c4484c84ff213d134e4f5939f139d046608c84d28b033ebc18f8f968abb16cc14d4121824223f22aac11b0efa51122a6c54d2a322b022a6c12f2aa513e639f838f2bc51396a06885a81271974049428b80da080c39d86230516070226ac3fb1191118e4688550888b560431f443d84e2185410a41258da2049213dc27b001e476c21e8453239d09ee7bf827b090e11548e7427b84f63dfa21ec48723b2003c22c91da84f7116c8ec42798c0a00bc195827b045909de13b925904f2116492a4431801a343c03a80410cde184a13bc27924aa49448f58439249a09dc2228fa284ef09dc8c5912f04c209e492a800d092a11f424d902909a2494a13cd1eb04ee462c8978261090e4934aec848b0a22495a13bd12f23d609dc92c82790c0210c49268487092a4954814847d0dea494a218c27724b210f49284277a3d610c481488c704ee3e8a218c431118e3e8a218c495249a11442184277a25e09dc0738463249a179c228879724aa1d8423c88d724a5118e243845b24a910ce007807c8863123c92a4419851a0132202c40507b60f6459f440595820f5c56143a38aaa2aa21d0c69d08090e160268d2886b30a5c0264303806a537472e42d984be5544138c25f009a0a1a137c9e90531098e439804c848301048ea423f88c60a5a091c6d1024508a61148519083108a68a6850320b9089699f949d289d08162ee935483ef1a9ca0e41c185ce0e0c202416f809a040a064c04d020d02de026934e813f01240034091aa7a15741ac408f9a6e0e12007c04d0122523c007800d2a8a201c26680d1085a0a4c30e823f096634b434887a8811b0b844e6874681031c2452d400f801e03ec0268091291e189c039808102de201c439848b08f21394046820b040a158454186a504c61b641a784428103020400784b7009a0244a4782910c3a023406481c103ee027c416823f0b4a03f407b80fb009a0244313807100e611e40c58a1716e221cc1588443011e15b405b827083ef0134a478a6e838315ec04640c9811a003c07d804d0122189c148807100e60a4c30e857b268a03242b08aa6819357749a28225096e) (ReplayFast.packedGroup 6 0x41e12f85e720b5037685e90b9093643048428007214e416c043860704ea0c0c2f395d90f2216bc06e40f5a172430484280df014e41d407a848f08f23fac0e190bd006e53ec3ad87a70fee1ee4a6d858303da285c1708007084615ec9c940f5a17242fc07a800f0a5103d685f84511e850326191830f064a415a04dd01f211a48ac19a860501361fd472c921108fa48940b287708137066c19a87750ec61e6404d813900ce065a050c2a7077a0794272408b8d8e54da027c621141204dc511401fa8e606e450c4019803e121c00c401f83e2077c00f8107020a003c02781591e02111c765404f80321c940f887ac803f007c1f883f70e09007e00f86b3009d00ee1498078803f022c6a38d850076384400f8e3d1abe383418e80a10d8e298a050c0191c7211642438e28803f36140458d47066a181401d8e1107ea0fc428d801f1c7202840cb87970f2a024c3b9883d1c5e378c706810d299621ac3598ccf05260e72050c01904be01e42ef401f9b0a022c6a383350c0a00e400f82670daa1e54049883d1c5e53946f18e0c811702840458e3c8143533c00c408b9b0a03240458e391a0a0a7c7068019063e197c35a8459116e38a428984851c65022e01d8e11053e38340648d050032013c35986c71c7a0c7c32f88b709f65332027c03b296a384201dc03b009e0d84a59404f87ea0fc411b8d8506c2006400f823107ea0fc414a842d299e14c4a6f8d471c66222c1948167297100ee1fa953a80330064229804e803300ec09e808b0032381c0508d3107ee0fcca7b8eed1d3205346dc95130dea33cc181401981ea02841fb83f329ee00647448d110586013c1fb83f1029a364c30395d906061bd4746848b0e2216e4749401983760b0c00f823107e6077c1fb952100320ecc003944d052903d615b80a1812e079a045c13d007637bc1fb83f329ee3894027808b0192341401b808701ea064405087610f2e013c0a682da81eb001c70b808b003e384414f8bd91c19022e003822101ea022a110c3f707e653dc712804f011636145f78607060504f609e829d007625c4045413d853a00ec06482b681eb08846a3403b827a090401d804f07ee0fc4045809705860ac44d4800701ea089c6f1825b034e57642a08dbd0902122c5e4860304ca131c6d4425b8116013c2138d3906ca096c2458d2101da0e8a113c3f707e21c441fa899f1352022c04b804f07e61c4c0ef942305962cbc0c884dd0c0e5764342830309023bc207acd5f0116025c1618075009e0fd41fb83f1134626a44cf80070596576427d8693118a199c24e403b8482351c113804f07e60fc46f18d5f1c5e03d471e810f0c060bdca68803a85ef0cd46c24227809e38346c2831d044e3aaa16dc5e71b09090609e8241056237bc0648d05009e3614303814d006e4bec3cb8761074a06446e84241800e0fd41f880c905860fdc4cf89a3029a0a7c027801f04620a5416595d909f60902165c01f1b160d046c742c3801e26ca09ec04f027a0bdc78b8db9029a08ee28895d8827b007c0278e391b7208ec3cb87731aee0b0c1f983f105963c846af8e5b021a0c741f3804f006e0644113813c8597013c6dc93f71aed0b0e69881e78192022a0ddc3f303be079c1f881bb042d096e6a193f71c150956007807684a302bc0668960849f163c257418f831e2d4a113c519009d08860cc8e16823f0c14ab388cd023e22a2104c0e113bd08060268f3c83ff507c995830881271e5441e879700720cd432e8d4f0125070610181c083f70fcc4fa41f58be213a2047c425011d07ce1648be883c30824100419d83fe07ea0c9c25b0be2087c0c98254830b0f1c1df40ab85ce02aa00ec00f003905fe12f817e82fb54f40f94171ab720dda0afc3f71a8904d61b095490b65042e05382b6819b21cc77340b58da21022053c17d05620acc053834f1dce3c44243848b08f210bca4f80b51b4e0d5c48285390e9a01fc0f040b58562029c1a7842f0846122c1598ee7293e11e424384cd096e05f411080b5002200a4380807f09f614e499f923f019a157414a86150bf618a412e86590d660a9c10b824f29aa3cb205ac4231dce527c09a80b5019b0b2c11b82a7279e089c48d810b06f616ac8fc40b588463b9ca4f8f110442097c2ae82950c2a3bac314890f16be02d406682da816b09740fa82a714a2085c17f8a2b0cd5029e15982b102fa003c026807300e2029c2668487091610bc07e80f702be2dc4368842304623bac3a0801f016a158c074819c816b0ac4211800f0da2013403982211eca09341868cc9016a0cca053c04d00e201cc00782b3056205f41108ded2a9a029c355959505fa30940b880070da23d9420494f72b0a05620b8c491085a527c497853c814f0accaa68ded009a003c158817d070a0d640af847d092210b4a4f80a707323c8c580837f02e205640c28bb11aae0b0a0c2c17102b2003c4ce86a304a2061447a40a780e6003c11080a726e24ddc386870b0e1e186c0c243858832016c00786d108120564a2f8353aac657021a7c2b302050b2e10b8a45046e337a0ceca6317ce067451b42c3883e094411342a9a8fe0a6a151d2f90bf60934184419d833a0b2c8198199216505f6151800f009a05f414682a90cca4e3434a417d85660a8c00782b10442057c248847d085a121ca678d7109ae05f4ac284630bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x576408e8d3a830706841e48199033e35ca099c1a107de0f2404c80370b9a064409984cd08f2122c0e182b107a6060c0de820f26d20fa45e48e2687a706841f7848b03860f1c09984cd08421c1c2e785cd194e27dc5cc852718b504ce1e985cf0b9a174c63c84ab03420fbc04c842508ee04cc271853a826717342e981a107a60fbc23b809918da04cc2888d72826717342e98c6d152204cc5ff43d38b9e17342e98c79030612ac04485c50b3a138ca6b41a1811221e41f883f3034202241e986170b350f4e24583ee83430fcc1f883ef0132109404484210e0e17442e685350a5e4f3c2cd859d11d61c5438581d903c606842558b19194630f426683d313e2327c5cc80071ded0fce04485cf0b9a37ec2e88c99155a15fcae68ca887e317341f885d307ea31b42e985cd2bad0fc604483f108da37ea1f8c3f107e60fd42e785cd0aa257342a9871503c6167c2b98c8a87eb0fc404485cf0b9a14bc1f995cd0aa2154c38a81e30b3e573a1f9d5bb2b7d0fc623b83ef813210ec1a543ed88a602621f0c5cf0b9a3ba46b1878f1dc904766da811d1b4902661f6847d07da0f2404c848707c1026604494cf0132121c3294099890e18ac1f7842d01310fbe04484fb0a62047426043ed87de0fb46e983c91d4e56843fe874504d23a821f6c3ed1d7e238c7508291089233721f7c4790c190fb61e4860d08f256aa1f4d5a10ff64efa08ac661022a13821e4c3f1090e0fa21dfc47b1d4d0ace07f82b90b610a0e2e985cd0956138c63642698ba61744a20411d810e174c2e7952b0b9e1734ace408981120efc159811d090e0fa423e83e104d202662f780872b421fec04c42698b9e1734216849109f6568426088010e96208cad385bd0796066c2968652823b0acc08e8007079218341ff82830b160fb412f826911c612fa141c3c9023a183400383ff05660a0c1f6d5d907d90f261f9800705660efc1e48e6708f23a9cad083ef10090f261f98007023a0acc1df8603006e11e421487ef0fee568473780370c0611e421487ef0fea1fdc3cc95a1079236921f9c08907e3345c21d8d1c823b0efc28b860d091602241df82b30a2e345c27d8eb90a42141c6ad811d1d650f761fd83dc87df1e646cc83c98c0a09d472e411d823a183423c8ea7010e56844028763013236ec66e42b3877e18ac6c3848b090e10bc71a8e1d1c2614744334089877e0acc2478483092e12541f783e10c1a1304044851d0fee1fbc1cb83ec877f0f242438ec51b7e0efc779848b091e3c7469a95a10fee1fbc288882a877f11e41e4427b846e08f40964085810a021c13d431b8af60c6a1dec82d111508a61148d00874b0e94229861e874b0e9422484471f850e9637592ac815f2eac4c882b9015d0a2e4e589c313de27ac2db8a1c841723149c640ff84d602be06780af009a3bec1d280ff041652b4173857b1542284c54f84c510dd082e10583f919222a6c27b82e7277a1f9c422838305ce0a2c66c8231287231b21d2c0af16da15ec516420b8416080c54d43a38892486a147c3a314d20d8c52c40cd8b660a52057c26b019e0554147820d015e03349cb83b3091625821d1c37906da2f72147c26b0746091c1248ad7019e03fc1fc8155051e003c03984190166042c1f393dd054e2374366938b0bf50a3e13583a315ae033c07f83f90aba0a3c1d280b302160f9c3d493dc874b033c41d805501663b9c22b810a874709ac06780a7059d0df6057810a84d7290c2bd8bbe81ff0e9454080ff0afe2f0a07fc3a3291e01341d1873f287a0e945c78a810746523c598837d0e7e2f04108826b012e4ca420a841301fe3c445cd857101a204f45db86c10c76155c5de83df178a1f045d1426b874a2e3c5408ad5025e01fc1d1948f1662084420a80b30ae23f9c792826b1fc50e961d180cf074a523c026881a87670bdc020804501fd0e966498a80874731441cec57b1501071ea098296823f255408f81a3063a09da08fc31f038d006600c811e82430064090439980321cb21c2c01908c50dfe00c860886ef00642d34059803201621b2c0190f390d7600c8624869f006423343338032165a192c0190dad0c8e00c8780861f0064650416180320582186c019123d017e00c805e85fb006444942f780321eaa17ac0190e450b6e00c871e8597006433642c98032195a161c0190c6d0a7e00c856a84cf0064278426584ca15d42b48c8484cb2a942ad8a9a84b7117ca0242418342138c9694227809a510a110c04d042904de2e485230a6e04da02ac019059201520cac1951ca231a463b41f1a46209ba0f3c947132a13245bf41df85ea17ca0d2ccf1034906ee0508216837311b425a414d8a2e14640d1413d84be01345d441398236225209bc137089210ec7d84137a51211547d940f582020d744d140dd81ba03d424590be81eb03d485c84392175041e007810281eb124406ec0dd01ea421406e84951fd6041c8618139096e040c4ef849b08fa42f421f862d04be04da09cc4951fd64214243847d00f2003485f90bd04be126c09bc4d120b5041e06e848708b242fa07ac487217d03b624d84d081bb430484280f501ba42fc4ef8107090611b47f581c301da176449981b51401041e07a80dd217e277c24d90b9210a42f424c82b320ea320440287af0f321ee415d906b020e038206ec0f5091e11e426780dd1fd5) (ReplayFast.packedGroup 6 0x42342959229021e14c491584fb04be00049168601005a47d4031831d23d219a4a1b839103fe08944ce812f142d018e000922d0c02032c8468039012648bc5e5852b2452043c298922b09f64c9c36a95010f22026c406847f244a16142b484da805b059c3ed4001812648bc5e580cb211a02fc8fa8115005a3e3c006800f052201d48be80010cd20d2a016c0cb211a045405f91f500c600b4049922f0cd2553c14a86150bf50456065908d179601e405f91f502ce0cec2548a22817f2f2c01d81628127024c5da833f0126032c846851b0229024e0b180bf007648b435a804d0196423488c833514c6181428d825f0722065c3ca8093107a48a4a659336817f058c02191190c0a032c84683350072146c33b91f502461ae40b38079029e13ac148801d017d0d0601587430eb6276c03f42f98da2214a121c45f1f1d032e12180ca84f314cca6642439796533c084816387463e3a086c60506561ae4a6982788213003c21840bfa66e48a2016d1e906260434095825f1f1e058c88c802d2422181c25d9326805b47a47c79119005a0c4c086825f298e44640b187730e921454248922a80030d84118829523d20d04189810d04be446401c8847245e0004216852b245233f49b680be80030d04189810d02564844a1087910f2e1e6c084877305f217ac12184bb02ce00021e4c1d30de10efe46a84b2841304f4104827e876747748b2904d15b64b8a1ccc0b3020d06a614782e103520d9c60f42198846574c4518218872f275c2bf8c4686ff17a463d4333895a10fc10287b30f510b861998a9d05c22a02199c0ff145d0bd617a883901ce409418f8ffc85eb16047ab41398bb61e2417589a0813704e480f4099817644642e384fb032254fc17a922f0a86026c23e8f8f009a097c04c42f5a03e423488c8039245613ec15891b71a7e1d6c3b187f70fea0e5c908847d0a564894ae49228859301347c742819556158455b425784ce0edc17a415b841a234a0abc32b0a0902960ad8157014908ee2fb92dd0a024b92109d45f0fb10816a9b84ac839355442564047808e122400685e904a9066e1ec9618822700cc0cd81c881db044c857848701da08147a040ed842642d4841804d04be03b4854823b089e42ba109d0830502013412f821304ad0a06076825f00f1095e857823b89164164859823b2151084e22690a881db121c24a847d215e3fa48568213001a03b482c4213a16a1164857420588aa42a201bc03704be0134102838f1bb90816140825f006e04f4109820504ae1cfc46783df1429095e1408037027a097c10286430e7e104c0ee84b308f2084a102c25f006e04f4140821304ae11e4a2f4037806e097c02688e3042906e616481b9270100de199803705020814a2f80db11a9081612f8037020201d4140842f040a0d2e23e85868667097caa8420584be01341c788130a12113410240378502097c02680d104221e7a018c037006200f4793430f936225d44dd8833137d0c0e1089357220204dc15785f912a10a06181825f009a1cfc1878f0513be0a02187c25f000e12540b789df294623941024303885e1cfc16dcf05099d0aaeaf68236853f01b479e4283814e4ea2134c5f10cca175412e41378166022e0078f1101161c7455c408b801e022c2d987a8813b02c41bf408b801e1c5c38781332a6e2444308871d0f6617ec333809d026e022c23b848d1df63b9c111c5a30f9504de03f820d0765027606880cf053d022ea9b800f0e2e1c3c09989110c22121c04580b30bf6199c3d9870f1e0a1c5c77389610b3e04dc1f382b12715021606f80850139083eae686672979075e27f8515210d075602b84b4839f25e4ab641998332115422490c681df1ddc07782aa839304443ad93be836b223c0da89fb0b5628020d0c041289a0e640a241999e8a10ec7a3418384460c3c07b80fd10ee0cca09cc19b211904ce164862c810324fc4458379051e156404040e5802632ea004c00901c904c600481d6823b0d445264115a11a484420b9118820b017414c4099a45e446480f92250c0a0c0a044c103020a03440ac406b8da22b5a005c2db0bf50026004800b06950026005800908761832005c48f00d50026004808900d62cd4244852b0795002621d806b001213f4281811d0016045404c8489091a3ae2004c0090017203c3a2843b00d612541348dd30892111c66e88c71d7d002621d806b0112174c2e785d12b16136c26c800b001217b42f584370ff21ffc235811d299e0efc306411d80d6356c2448652813301ac044841102721302035c3ef091604c42e685cf023a04cc58e83ef0ba631e404c806b099a27dc65381a1084a060c4a282b118d238d47028ee905c6200a098c11d0b9e17340358133163a06640988aac833301ac08e83ef08ee068409984fb032a35ca035c099023a173c2e683ef0ba631e426689f70392075438386fd194e01acaec81a11a76173c2e68133023a2c741e4819903361c0c37e83ed039e210c41f86f31955073e2e785cd023a108438386fd0c9a329a08ec3ef091604742e985cd02660fbc2668b0903062a4406f81a10792026401b80890cee1c0c0e786fd08f2029c0428c7f013a15bc3ad82830fee56841f0411d87de133c03a8099084a11b40038089041e13ec2e0811d0bf6097c026843c841f1a64a6b86650b3504760d080990792)) (q (ReplayFast.packedGroup 6 0x22625b8088827f0064250413580860952098c73b038103e619185fa819f10d425140ab840602aa052c40706aa095a04fc315065a415a047c1a304ee0c4c08f4045836a13240f6403da566459496e813f21c500c62a780130bb9007e26483c8802f133c0cb40138082004c0248468802b26345aa82eb16b1004e04f8015002e004c01e9551006218c200bc0410092004c00b8631025a1e0a00bc013007a010400b801511c657b403681eb01e9005602080490749004e02280110026005400b803d00820a5414d86150c52029415b801f118a023c067887509f20f9a067c03d00820a5414d86150c5200440098015002e011405288c5011e0adc00f94fd07cd023e1228017002a0044151808f14e5029612282b12a4229dc15183c1011f078c11e405599220bac628403d813e00f40678041055100f606780410536004414a861504ba012402280552832022c01e40558082033c14d8011052a185412e8045011e12dc08189df0b124da402a80a506d1023e00a8305019e010414d801f00220a5430a825d0572097c0248045011e0a749b4808b099e03e432d92f10262039c09a41319f3e3f0418885e70f221e9c3dc8fd1090257642da8fd881f3133c1b981311f3e3ccc07c8faa826304c409ad5b1207104c6690860724d2492c07cc311057d023e02080cf0536004414a861504ba0124022808f26d2022c2678f808117040c0458282811f033c020829b003e004414a861504ba0114163808f021607141f3408f819e010414d8011052a185412e82c71076015400a8305003e097c0248017014a574c1b4821703d201fc27d839b091611e40fa826d011d0296020829b002e21fc14a8ac9003e18541f3873f0149033e00880cf013e010407c8b812ba64ca4a4182b103ba064c1678a9481f31a3c6ee40cf872a08dc02080490b75007e0208049008a005c00980110286045400f80cf1dce57a4106800706ee02bc2ba807a803f012408a80f90262007a08ac007270d03e607c8114826301240038041052a09149c38017002600440a1824a822b007c00b80130022050c0208049008a040c0858f1107c606dc003829b1aa604dc11e834f143e19cc3a682b301a315ec170401f802e004c00881430082012402280d102163c4477395e9041a0f8c1bd8007003e112c1ae8346803f005c00a801110ea007c34c40d1802e004c008814301a1033e00b80130022050c06780d1988e15d405740cf802201040248045019e0adc0038115052a2b2416380d0819f012400382b1019d04564d1829b052a185412e40d18082012446a9442819f0044020829b052a185412e9369009200f62679442806b1b1c53340318e7e1ac4a7e8697076e0d92014c15706d50096012803d006a40e2012c4f52295000e01980250062533c0128003090e00c2001c003004a00c4014931680070094018849b006613ec2968533019e00bc01a8f391e6a3cdc32e800308fa3cc2001c0050006161426f87bb08c9033e01280cf174a3d7a067c02b08b6400a018c0310f7a3d6c0158ffe804b033c3378024815b57441a7938c804b00a406780750b1e0094056803311aa190c0a5870f0e3a01d440e40cf899a0092056c42f0049023e1e1866a804b00a404780ad01a2033c0128033005256b40a240cf8052023c05680d1001e053a056c0ad00ea12cc0a7870f0c8602a449640ad81b201da047c0330052023c068807f041a0bda047c03300524752019c08f00664bb4014847d090e094c0568115019502b6047803325da121c129847d0bd2032a019cd371ffe00cc82e40a584ce4e3419286ce80db0294af640598dbe0bc41e883ae803f17c412c8380803308441128019003e03e40ff8059291e01341c794f5078e0f7c0368037085e0002036cacb16ae2c3c5a881f907d605cc0e3815310361f5c05e81308033090c02c801903fe007c1c680f90afe30cc592815303f204bc1ed80b302160f7c62186df038e1f543bc813480b30164a3a81fe80b31cfca7a838f291e013405681ff003e2d1c5f180370c4601b47c98303102605b45c940198032007c60d401983fe006400f951e803302b40ff80f9003e53d41ef873f04220e3c00c948f009a01645798acf15f20bc401b806d1f090166a47812f053e2e0a00cc019019e016214fd48f009a00dc311806d053e3e4c04f892f0b222402056c01f1962007c60b81ff01f2007c164831d01590a7e01b829e863b53d41ef838f291e013407c801f0a9231045bf8c31006e01b41788f3d1f0a027c49742c987b62c8a07cc3e506f902b600f821105920f7c209810b0a921c2c05680dd01f224bc1e042c9803e090c1c68968848702cc16441ff83fe02cc00f8243071a0b2621780b6848702cc08583df14f5007e0ff85250af607fc00f82430d6e12e49e58736848702cc08583df0af615e453f401f816607fc08583e5003d089625b80b3011107fe217948f009a175a0e3c173288d065e4ef800082c7071c03e414f8ece12ca074c0e90b11026e04d847d092a121c02185e9021601da094c5e9022b561403b409b81960034243809b2541032e0ac89de817f010c998850e8137111c94940998b0e12bc33386690251024e0118873293d018e06e923906520c4c892402d899e11bc25a400180020e8c1644001800248b4121802d085a2f2a016d1190196024c9178bcb0132) (q (ReplayFast.packedGroup 6 0x3140688273000e124424a934d016e0394074805f00c2533c05182b10fc60b3c3348261062e0f9a051c2b708ba070c05140e980be1b6a072c0c50001038614289b881a302dc2c880cf80be0182062c4b7016e001c23e89df03ce03840e4813c816f01342d940b58a86147c07f40a1833a07445944081800e01ee040807b014204f42198468814301ec47189c880f711e4247805f01e221fc05080a7009a3c442ab807b11c60e9203dceef2bda241c03d40a181f2268a040c479091e017c04080a1099a4c6c4d140a1899e013478883a5151218fa040c04d08d1017e01a804f800e00d401e8393009a006423e8487009e00dc10481c9002d013e01a801900ea00f41c984870e7e3594248849508fa01340f3804f0856020402f95af0472063c31f4081809a01d431f808101a63f640b2895a81031cfc6b28545019e2ec40ed847102b9017e7a480ef29dd013e39f8d6500fe013c25190e2807b00d4003847d085e006401e804d0c6208245c0403d807a00d4003842f0032017c4ef801900ea2aa41c2813b09de56bc356405f806a001c23e842f03f500f601a800708fa10bc00c8017040a00f41c6837f020a005a01ec019009a00f202ed3b3000100d602e85f10bea00d402f88690142574c39f948301020f7c0ee81b8814300d4050408b90d22354696405f80ba017c0e2801713be4e1c2fa85f10142574ca4182b1006e022c1ef81dd263a4d34239857b1665028602686310b95017e2679329009a10f45c0405d806a0174316804d0749017601a8487092a05bc03a862d01020e9a01ac035265201d402e4035a70e028405a805f006a02dc06282db099e102c07b82fd0579031605b80a100be00d405a84cd018902de02f80b7129d03160d082bc80bf028405a80b7052e016c15a82b108fa121c02180771e0a1f1c02f40b7814202dc05fc47d090e081400640b7816a0284007800b006a06847ba40b5881a076c1dd840f0e1a108c05080bf0846028401a80b706b2016ca268ed701d202d205bc40f0e1e10340ee842311a90286154954f00bb0204005805c8117217ca3040358916013401a800b129d020639f81c0806b122c24b8481006a020403a805d01160b5c065408b86de1492040c0b7291e029c78287c700e6017e386850e806b122c24b8007006a02dca478f052a9a0ee201ac48b006a001c24b85c70a6a50c4081807500ba354c5bd405d8e7e0bea01ac03500fd00f61048202806b06dc9e0873f15ad008e27f81d72425002e01a825f14ce189c35e86c30672008c158808b00ea2314496800b0cce01742168291012200f423c848b093e1b842a8805f270e068429181a701420a8404082fe814319540d484c280bf10b412f819500fe017c11484c301a2099202fc07f03e2017c13589b705c6302202fc07f0a4500f6148842d0562189c12f80a100be4d4c0ee807f059e192416b8a0708c212040ca80c50b1200f42ba8174818b08a466d865480bf0a4421682b10c4e0f9c18b835b28d2017a050d387052210b40d095cd014102e62c4816c8143017ca1c801713be16644a08a2480bf2f2c5978229034d017653386c30c4e1af40458075001618e446286670cca00d401183c706720a542a880b9018a4e1c02f81e3035a017202fc03514ce1af436180230116189c03a892d052a0ce446286670aa202e433280c5022a4e1c0058639056a0f1c02f81db036201761ab80e513be191c02e847d014103961e4859914c229545cc895e80bf06f402f80e50026052c11a811704d104562489442818b01d449682b5056204541f3935303b203142408222818b01fc2cf81950189045603a86e70f96065403f80c581a6176c85080ed21c6419418880c48173299c361808b00ea0ce401a8627125a11e405c80f9a636133a05cc487014201fc23481991342176c17181b48143045479684690b76073c1888b2e8117299c3618023056a189c007956f0116244426680f88047299c36186270046002c050800f026e55ba050ca670d86189c35e8023001618e44628667006a24b41d483390c3a078405c864b099e005c4ef80a1248228940c080bb056e2b24775800d0cde02440df8013029506fe566850d0b4a0ef4537418180fe085c09c80dc817300d453386c3067208443138023001624b41d4864701720adc0c0842d26620ab4663807f126e082a0c0ca670d86189c011800b0c8e00d419c8211118a199449683a9052a06041e095cb198e078c03f87cb032a0d5c20d8011262e082c3af877e830300d414a8a670d86008c313892d0672084405c82b70016191c1d481812a42084c0f98927091608f423481bf0ebe082a05cc48f0176120c05c807f0131084601188c50cce5732105c0dd00c604e44a08c8e8303121ca678491159a0602101c1e7000107fe350867483f7517caf541f983f2131c2648ab283f325b4262896a83eb1b8c10541a18cde06820f6c54917da2bb44de93e5183907a603b81d5099d058643b81fb02c1011e23f8046838f01ec55f812f06f50716211804d27cd047e31e8882813f19dc35c82f880530dac014909a811f047c047832b013d05d66028ae7180e302c36e873102e9070643f86d2809f153402741b5941609aa0d1c2ab0259065e52f8a0d0b6e29920c9c2c105fd05b65978000805f00bc3464157985e0db455840ab870602aa0a7c3cf038d) (ReplayFast.packedGroup 6 0x13ecad78495000e533c0848c4d007e049c017403f8d7200fc000404981361172017cfab226e4a1c940802f2505011e7da914124be4a8c94e865d021900fe19383fb0a7e21543e787dd07160f740b480a28033007401f8047000e533c10f80490da21ea430a8109262e238cad785332b9a00640008fcb073204640c6805102360504014826c80a305140ef95831349011ea67804928f6001c023852d15524cac2aa80a0808f51eca67806a807f00e400e94cf007e001c3688297170100fe003803f008e0ac4083800100924d34a67894b01d1011e1e3812b012e56a40d98ea500522b045a3935b169500fe003803f008e0a5201fc107034201da01cc25f009a001c254402580260d4200ec227007200fc9348051004a03040008b2f129e07bc8a5832906560c4486592b72496004c00e9308807f00fc028403980a200e4934803f8526253a01cc94f06c2014401292ab000207bc8d2860f00a600e4207840d00d2086201cd14b016207bc8d28361270e097c060800107be00e40d090ca80730ca401c81ed0f920b8c15d830e804b01bc12f802522960ae495580c1000e49a4061858d007e19bc0588291069246941578d4b25161e6c3c888ca818711247e04025800e0092037c04d00a357fc7e04025a29600049348275004a40e415c92ab0182253c11380b125f61e443cb87930f361d643db8d4b234a0a441228fc100a2039c03782ed06da0de44d740b18c0a02c2060d443001e253a058c00b256d022600780cc8107003c0268083014e001c2438d7b0da211e42458ad70a72150c0448d568107030c06086990d421994026807300e2122c23c800f000e35ec3b5818b014e0224058948f090e03dc07e820f02c2020a060c0c308f2013400780071af6029c038807301f603dc07e86910182013405380f701fa11e400780071af6122c04482fd1509020e1f382170d3e349444580830a9616ac2db8156818711e4026800f000e35ec053848701ee03f434d848b01120bf4aaf40c188860482058c479009a003c0038d7b014e01cc07d86a70eaa05f43348182815f001c1ac40ab801a003c1bf40a18da203ac0148a62812700041e487568107020c5718a0d06da2b7a041c08314220d8c507408386f20d9c578407b8016020203bc007052901a6386949880bb001c02e4067832e52e40fa94f880cb15b4132405d80ba059407640619346000202cc47d0016016202ec05d1f5611047d4405d890e002c03d863080b307244ef4055821e044a019cb6f00b900ae54d803300c2314403483cd192a01dc0c88c3b13d601549b084c90256301c20187e10fa224c449a80ab16da00ac0e680c1018601641358c6d09da30a2015c4030fc21f443f487690dbe081c9f180f30056019403382f30682069404183b080cf525c1d68177034900ce603806118a227ac02a80691876325420187e10fa20f3403b80bb0066019c19083ad053a024a033c6df060100ce1bc84030fc21f443f287c50f4a1de436f8207060203b449889350d0600cc1788067185205441c886ff16d900cea4b8337039605dc0bc86ff02d600cc97d806529c5019e17782f1063e30a4353839106be2db41188067051101de9b089eb00c231440348c3b1626301c03b8c29153601fc1bc812f01da0e445b684c9015501de03b8a9a812727ac1039361002e13249b4811f04d501a69b0806118a227ac02a806904d6301c06084c90e76238454d406993d6018402a9419002d0186452806909e622941fc8a810142024c034826500fe018409787be80c34d841fc8a81015e0e4c2b2806116d502be1fc8a8101da02bc2b284bd1a5e300a057c0ed07f22a04057826b02920312057c0ed07f22a0405887b5015e03162b28c2706ce300a058c0c105c6132c3b4816901e502be27c82e30c7a217411884a52bb901a6452807f01260fe454080a126c202bc5898c07025e02c40768d2f06ce2db46149345029208c413581ab00d213243b240b1825e0e4c0308b6c81270fe454088a5014227ac4be89ef00fe176c4db809301ba02c44f383df05160e3c4c340b187f23032057c3f90739024e4be83db136d01860308067040101de0b9837903fa0f540a982f1069a100437b86f92a0a053a030c037015d013e06c826101aa050a00cc2810af6244a008c2b12ad1001e0498007009e4c5c008801908fa01dc030800b085e1a6434d866507220c3405889df096255e2058c0930032013c34d86990cca0c3403083910d8a001c24894d700ea11f43b5849f262e004403b800b085e0d8403a829908360b341c28fd7073e065472384fd0325013e03b8093000e0184005804f085e006403a80b10f6611f421f8299002e092438240b18126001c295804f071101de00380931ae2006403a842d085e018423e837f070a005c021828d009e01dc249805714062af44d24093819e00662178018811302c4038807304c603dc049815b05860d0a00cc595014e0184003810b092211f40818019011205640ee84ae80331f1c0818073051a3bbc0388ded2a9a041c00c8001018a533c1a895af07122ec47918b010e5207fc35185fb06e20552062c25f01be0ecc4b083e7279e285c2c9825f01be02dc4b0812f0af655aa05bd0611fe6439456d907a81473ccc0cf8fd880c302dc051800704360344062842f04fe017c03085e10b8618fa051c42f009a)))) (q (q (ReplayFast.packedGroup 6 0xba462c405780d20bac561403b80d2019c03581730e7607f420082f10755003e01d800b001d00ee054800d003a0dbc0a68eab001a007402b836f007645a202bc00d083900ee28b86030d7210948d8803b08521fd43cc80570cb2025400740578c62097c116830a8077180c063400d80f2003401d842d026a02fc02b862700ca1a4406c84750f5212ca06cc0bf085a04d400680790c4e0194348803b0f520752069c2c7107500be0178162806300bc01840d1805e05ea049c02f0125022e01783be805700bc0154039805e00e404540cf805e07e2066c02f03d1005e0178016802b00bc00a402d805e00b2065c02f027103260178396818b00bc46a40c3805e03d2060c02f2b6902e601784d2816f00bc63d40b5805e0e82059c02f03c102c6017821c815f00bc33740ad8072184a055c02f1061029e017948a814b00e42c740a3805e079a050c02f1449027e0178920813b00bc4a1409b805e221204cc02f188d025e0178b6e812b00e4462408f80721eca046c0391119022601c887e810f00bc0d34085805e2cba041c02f2b4901f6017875680ef00bc5e44075805e277a039c02f099d01c6017896680df00bc4dd406d805e264a035c02f131501a6017897280cf00bc4c74065807217ea031c02f134d018601789fe80b300bc4f94055805e27f2029c02f13290146017896a809f00bc4b7404b805e2702022c02f13a1010e01789d2807f00bc5004039805e01d2019c02f289900a61478a81183e0d9c5f8401b805e006a013c26500ca0c6a007c00f00f9007e12d8fc9088e3f6a00dc9df08fa12dc1bf801f085611f425b89df096201d400384ad0b0e093c6ed84af05b2006c11a81e503ba0ddc0f3401f803e11f425b800709225334216801913be00a401987170c8650a42cd87a9000e009c154803e806712dc85240298cd210fc45e401f892a11f4003801f0922533400c8527094a12dc4ef85890962092c1c3401f8922125423e8075096e277c02784ae8033121c00c847d0052007c05585890032007c30e847d006600a4013803900ea001c3d483c9095a298452f8a5712be019c1da40398072001c1e48a22803f001c014827102c60a6c4c48b49003e288a00cc47d005200640079585045d00ce0038035092a124401980290086012c23e84870a5613ec0e18589017206ec45740338052010c23e8487008a001c00581c9006a00ca022c2b1000e00d4243847d009614ac0218075092a001c21582df008a0dfc11f842b0436240c4ef8060808b121c23e804b0a5613ec24884950052001c02282370abe293a025c043005210b4022847d090e01d42488495000e1a642f0876b093e0404143898916962d0c5a285ad01a50116003800b0535010e0538495056e11f4021800e8053001c025804500c611f401480190b32010e00c93e7008604a40654029800e012c0148051085a121c2cc829b050e079a028c04b000e023c23e84870856166403a809913bd012ea678029000e48fc2128487000a012c01781a08097001c368923f27ce0a6c0bf81e68053012c23e94cd090e533c0848007005248fc9f380750666277a025c487000e023c2cc80450016018c03c93e700b101260318045819203b41978319224500fe0f3804501c100c69b084c5005500be00c802f001e02cc08181590c8e0a0a017c019016605bc081807100e637b40838007014e02bc0178d7b27a201241a9402f801e006405980cb020500961538c231305002609783cf0011003e0598019020600640128039000a007406f8043001e124400380a7262e11f405b84fb006200bc827928523be0ca415f402f8032009400e80050922001c23e8039001e037c05380b700864c5c27d803104a600bc3f84031a00645948b0913700aa458c6b8836f01c500be00c80250072003c00280df003a029c05b847d000e124412987910f2e1fdc3b08085209a4124818901329b616148258d71024a4142012c025001e0064975402581660092013c0071aa5009608180198106001c0288019291e0aa200cc051000e020caa78019001604dc01280a7090e354c059808902163b9c01783e708f229dc1e2803f105200c4052804b058a1c340138d090611014600c8007010618c425388e3027e0144036823680a3121c04180070b7500662478025000e121c0418f110032014402f812d046e09ec5d38751005e00c435781c7050608cc1fe4051800e121c04187828093001c152402f805e009200cc00700310096003808300920a6c003808300922b5c0288479014e02cc773803f1e22002c30e80ad05064ca424384b709161684012819500fe201c0c280b50a3e4d84046863d105a39ea028c007026e5182012c0070106553c1068251059600941ab837680932b5c023c487010100fe4608094805f020c04e401981060a6a002c019003a00e40028279005e00fc0238495206d011e3768495209900fe0178279000a001ca678097024e00fc37694cd250656bc27d86b9031100fea67809b253e144cad78046805f09e400394cf25464b9424a905108fa067c96c8087024e0b4c8b4400584f2533ca6684952b5e13ec23e802f25464b9482892e125b2067c2c285bf103e20940888763000a1e1a017c47d2b5e1254a668007299e00bc075804909f6027c92f9283250a4a04818927f0bfa19740cf85850d0e0dd42df402fa99a) (ReplayFast.packedGroup 5 0x142a00fc075019e50e42bd8076800300dc0004009800e0024471804d008e000410a80a28023005c0088009003e011c000401f800e09c40514011800e0a6c0038297002e518436880110d4e0934010807300ca022c33481eb2b290046010805f0916001c14b805b006602bc060801728c24e343689587003e012406281e504c2004200fc007002e022402f848b005e0a5c02d803304be4e3400f8023030e09bc19e80291116059c0a382412971007e02f8007052e1b44042824900ca023c333801e8043001c017894e803f148c0504017807a001c010802d052e005c6308247004a01d4039894f016e007a016c017004251e41a2803d18c22ae40f5883a802f005c0169479068a0cc401c402d8042001c14b82a9000e016c017803316ca122c76b8122804355ec0038631009a008402f885923f6117c7c34021807a032200ac015006a00842bd804e8043008402f809d01a20de41b3804a8043001c016800b00421ea40fb402d800e00244718101002e57b40f580388043001c00587a909f21a9c68480151b4e0084016801700ea01cc03e800f03a500b600387a9005a12b42598481090611f423682610a86147c04d809f010e00c405c402d8916121c2a180268043001c0098033023a008401d80d5005a02b201dc07500e600160028425288500d6359803d0105005600a80610afe014200ac055002a014c004862300be00d432884b7006f006c5e5403580aa010c42587eb0262014200ac007002a009403a8073006a002c3d480372886003c40c8032806f109400680050792014201ac0070da20a5c4a7801f0492023c2164015800e00d43688015129e006c017801e806b00d430e803f00be015439780630c7a010c03b864f10961fac44580b4806b0154031863d000e1a9c01a861d00161ea427c86cf00ee1cac00b864f0116210405e81eb26ba57bcaf64035800e1b4468a8077002a272400d8000804b191c06d808a802b121c03d8025090e01cc0039369006a0052012c0070562574c021803f090e11e4245938d01020a5c01286670cd201bc2cd83d707861a44058402581a6005603b89c88013002416e8037015615ec0534009800e002402683a5035e09c431f400991c6002439f935303ba0b5438b81328013238c01280090e3a184400a8091011e08dc03f80cb01d900563d480098132009404b88e305a20b5414e82a703d657b40d18221269a32cc00a805700760024175950a804b016447180250f520b4416a81e503ba07ac0af8237009a026404b81010ad20c1c5af80bb008a0bd4036405991c60404061869903d602340d1804d00ba0262022c067008a0b9c02c406785ca)) (q (ReplayFast.packedGroup 3 0x2a0401580711542066c33e8a131bfe2d6a006c0130e01000e31380650cb2121c2478479091601cc005825f0d66001c06680030ace01041c3833d04565354a148546800b0004039802500be0072000c011001e003400080170012189c003800b000a00eca2183c909220064a14823b0a7a0b82002c05f001e0034000801700220024003800b000a024c1e484b1090211f461b851f05c1003e006801b288500360008011118e017c0068015001e01d4263943900ed003e00880170012002c003805f118e00043d4800f0026035c00ec0770af601f2006c01100be005c004800d118e0004005825f000e007c00e92870a2e) (q (ReplayFast.packedGroup 1 0x224002827d00060034007801314a202940624013816600ac9b08651109220bc9a3802719f605c42d48dff0af62a62007c27d000e57442f28543153a) (ReplayFast.packedGroup 0 0x17000e004430e800900161ea4ae88001096e01cc245848700be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31354 : (runProg 6 (evenMask 217) (s31354,get4 s31354 0) p31354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h99 h100 h102 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u118 (R u102 (R u86 Z2789 86) 102) 118)
  have u120 := (R u118 (R u102 (R u86 Z2795 86) 102) 118)
  have u114 := (R u118 (R u102 (R u86 Z2798 86) 102) 118)
  have u126 := (R u118 (R u102 (R u86 Z2799 86) 102) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R (R Z6908 u82 82) u99 99),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R (R Z4900 u112 112) u126 126),(R (R Z7513 u88 88) u99 99),(R u15 Z763 15)⟩,⟨Z1629,(R (R Z5563 u90 90) u120 120),Z1629,Z1629⟩,⟨(R u49 Z2545 49),Z6322,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3998,(R Z7082 u88 88),Z194⟩,⟨Z987,(R Z5005 u76 76),Z7667,Z987⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5835 u120 120),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z2980,Z6494,Z2980,Z2980⟩⟩,⟨⟨Z401,Z4438,(R Z7185 u82 82),Z401⟩,⟨Z1277,(R Z5145 u120 120),Z1277,Z1277⟩,⟨(R u44 Z2139 44),Z6038,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3238 63),Z6642,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4764 u112 112),(R Z7317 u88 88),(R u79 Z647 79)⟩,⟨Z1410,(R Z5308 u112 112),Z1410,Z1410⟩,⟨(R u44 Z2265 44),(R Z6172 u82 82),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3456,Z6786,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R Z6955 u88 88),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4922 u76 76),(R (R Z7536 u88 88) u99 99),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5604 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,(R (R Z6366 u88 88) u99 99),Z2665,Z2665⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4070 u76 76),Z7103,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1045 u22 22),(R (R Z5041 u76 76) u126 126),Z7715,(R Z1045 u22 22)⟩,⟨Z1981,(R Z5858 u112 112),Z1981,Z1981⟩,⟨(R u127 Z3045 127),(R Z6535 u99 99),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4546,(R (R Z7214 u82 82) u88 88),(R u65 Z447 65)⟩,⟨Z1298,(R Z5186 u126 126),Z1298,Z1298⟩,⟨Z2155,Z6070,Z2155,Z2155⟩,⟨(R u127 Z3259 127),Z6706,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z692,Z4802,Z7350,Z692⟩,⟨Z1447,Z5441,Z1447,Z1447⟩,⟨Z2345,(R (R Z6200 u82 82) u99 99),Z2345,Z2345⟩,⟨Z3505,Z6815,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R Z7003 u99 99),(R u65 Z63 65)⟩,⟨Z940,(R Z4958 u76 76),Z7581,Z940⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R Z5702 u112 112) u120 120),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u63 Z2826 63),(R Z6400 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4122,Z7124,(R u15 Z308 15)⟩,⟨Z1136,(R Z5059 u90 90),(R Z7770 u99 99),Z1136⟩,⟨Z2039,Z5956,Z2039,Z2039⟩,⟨Z3106,Z6560,Z3106,Z3106⟩⟩,⟨⟨Z492,(R Z4690 u126 126),(R Z7241 u82 82),Z492⟩,⟨Z1343,(R Z5227 u90 90),Z1343,Z1343⟩,⟨Z2187,Z6108,Z2187,Z2187⟩,⟨(R (R (R Z3316 u112 112) u120 120) u126 126),Z6736,(R (R (R Z3316 u112 112) u120 120) u126 126),(R (R (R Z3316 u112 112) u120 120) u126 126)⟩⟩,⟨⟨Z721,Z4827,Z7416,Z721⟩,⟨Z1496,(R Z5491 u120 120),Z1496,Z1496⟩,⟨(R u102 Z2379 102),(R Z6232 u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3560,Z6841,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3874,(R Z7046 u82 82),(R Z139 u99 99)⟩,⟨Z971,(R (R (R Z4976 u76 76) u90 90) u120 120),Z7639,Z971⟩,⟨Z1871,(R Z5748 u112 112),Z1871,Z1871⟩,⟨(R u49 Z2932 49),Z6448,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z354,Z4234,Z7152,Z354⟩,⟨Z1191,(R Z5103 u90 90),Z7822,Z1191⟩,⟨Z2109,(R Z5994 u99 99),Z2109,Z2109⟩,⟨(R u63 Z3140 63),Z6602,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4738 u76 76),(R Z7265 u82 82),(R Z562 u76 76)⟩,⟨Z1394,Z5266,Z1394,Z1394⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6136 u99 99),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3378,(R Z6760 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),(R Z4880 u120 120),(R Z7489 u88 88),(R u79 Z746 79)⟩,⟨Z1529,(R Z5516 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z6268,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3614,(R Z6884 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,Z6920,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R Z4904 u76 76),(R Z7518 u88 88),(R u15 Z767 15)⟩,⟨Z1645,(R (R Z5569 u90 90) u120 120),Z1645,Z1645⟩,⟨Z2594,Z6340,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z213 1),Z4022,(R (R Z7086 u88 88) u99 99),(R u1 Z213 1)⟩,⟨Z991,(R (R Z5009 u76 76) u120 120),(R Z7688 u99 99),Z991⟩,⟨(R u102 Z1963 102),(R Z5842 u126 126),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2988,Z6502,Z2988,Z2988⟩⟩,⟨⟨(R Z405 u88 88),(R Z4458 u120 120),(R Z7194 u82 82),(R Z405 u88 88)⟩,⟨(R Z1285 u90 90),(R Z5168 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2143,Z6050,Z2143,Z2143⟩,⟨(R u63 Z3247 63),Z6651,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4770 u90 90),Z7322,(R u79 Z658 79)⟩,⟨Z1414,(R Z5418 u90 90),Z1414,Z1414⟩,⟨Z2302,(R (R Z6180 u82 82) u88 88),Z2302,Z2302⟩,⟨Z3463,(R Z6795 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z6970,Z35⟩,⟨(R Z886 u22 22),(R Z4926 u76 76),(R Z7546 u88 88),(R Z886 u22 22)⟩,⟨(R Z1737 u38 38),(R Z5634 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R (R Z2694 u100 100) u114 114) u120 120),(R Z6374 u88 88),(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4098 u76 76),Z7108,(R u86 Z281 86)⟩,⟨(R u86 Z1052 86),(R Z5045 u76 76),Z7731,(R u86 Z1052 86)⟩,⟨Z2002,(R Z5864 u112 112),Z2002,Z2002⟩,⟨(R u127 Z3056 127),Z6540,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,(R Z4636 u112 112),(R (R Z7218 u82 82) u99 99),Z455⟩,⟨Z1302,(R Z5190 u120 120),Z1302,Z1302⟩,⟨Z2169,Z6078,Z2169,Z2169⟩,⟨(R u127 Z3263 127),Z6719,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z697,(R Z4810 u120 120),Z7361,Z697⟩,⟨Z1467,(R Z5453 u126 126),Z1467,Z1467⟩,⟨Z2351,(R Z6206 u82 82),Z2351,Z2351⟩,⟨Z3519,(R Z6820 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,Z7009,(R u65 Z70 65)⟩,⟨Z950,(R (R Z4962 u76 76) u112 112),Z7589,Z950⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5728 u112 112),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R (R Z2855 u117 117) u120 120),Z6408,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z4146,Z7129,(R u15 Z320 15)⟩,⟨Z1168,Z5068,(R Z7778 u99 99),Z1168⟩,⟨(R u36 Z2049 36),(R Z5964 u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3115,(R Z6572 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4710 u112 112) u120 120),(R (R Z7248 u82 82) u99 99),(R (R Z508 u76 76) u90 90)⟩,⟨Z1355,(R (R Z5232 u90 90) u120 120),Z1355,Z1355⟩,⟨(R u44 Z2192 44),(R Z6116 u88 88),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3323,Z6741,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z730 15),Z4838,Z7433,(R u15 Z730 15)⟩,⟨Z1501,(R Z5496 u120 120),Z1501,Z1501⟩,⟨(R (R Z2397 u112 112) u126 126),Z6242,(R (R Z2397 u112 112) u126 126),(R (R Z2397 u112 112) u126 126)⟩,⟨Z3574,(R Z6849 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3879,(R Z7052 u82 82),(R u36 Z159 36)⟩,⟨Z975,(R Z4984 u76 76),Z7645,Z975⟩,⟨(R Z1896 u38 38),Z5817,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2947 113),Z6456,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z366,(R Z4354 u112 112),Z7159,Z366⟩,⟨Z1201,(R Z5110 u90 90),Z7839,Z1201⟩,⟨Z2115,Z6003,Z2115,Z2115⟩,⟨(R (R Z3175 u117 117) u126 126),Z6615,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4745 u76 76),(R Z7277 u82 82),(R u44 Z585 44)⟩,⟨Z1398,(R Z5289 u120 120),Z1398,Z1398⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6143,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3397,Z6766,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z750 79),Z4884,(R Z7494 u88 88),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5521 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6282,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3618,Z6889,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,Z6934,(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R Z4910 u76 76),(R Z7524 u88 88),(R u79 Z792 79)⟩,⟨Z1655,(R (R Z5577 u90 90) u112 112),Z1655,Z1655⟩,⟨(R u113 Z2621 113),(R Z6354 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4036 u112 112),(R Z7092 u88 88),(R u65 Z237 65)⟩,⟨Z1006,(R (R Z5032 u76 76) u112 112),Z7696,Z1006⟩,⟨(R u118 (R u102 Z1967 102) 118),(R (R Z5847 u112 112) u120 120),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨Z2994,Z6512,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z421 1),(R Z4498 u112 112),(R (R Z7204 u82 82) u88 88),(R u1 Z421 1)⟩,⟨Z1290,Z5173,Z1290,Z1290⟩,⟨(R u44 Z2147 44),Z6058,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3251 127),Z6664,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,Z4777,(R Z7334 u99 99),Z671⟩,⟨Z1429,(R Z5426 u90 90),Z1429,Z1429⟩,⟨Z2321,(R Z6188 u82 82),Z2321,Z2321⟩,⟨Z3488,(R Z6802 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z6975,(R u1 Z39 1)⟩,⟨Z917,(R (R Z4933 u76 76) u112 112),(R Z7553 u88 88),Z917⟩,⟨(R u36 Z1771 36),(R (R Z5647 u112 112) u120 120),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R (R Z2699 u100 100) u114 114) u120 120),(R Z6380 u88 88),(R (R (R Z2699 u100 100) u114 114) u120 120),(R (R (R Z2699 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4108 u76 76) u112 112),Z7112,(R u102 Z288 102)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z5050 u76 76) u126 126),Z7744,(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2027,(R (R (R Z5870 u112 112) u120 120) u126 126),Z2027,Z2027⟩,⟨(R u127 Z3063 127),Z6546,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,(R Z4657 u112 112),(R Z7227 u82 82),Z472⟩,⟨Z1306,Z5215,Z1306,Z1306⟩,⟨Z2179,Z6090,Z2179,Z2179⟩,⟨(R u63 Z3267 63),Z6723,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z709,(R Z4814 u90 90),Z7380,Z709⟩,⟨Z1471,(R Z5461 u120 120),Z1471,Z1471⟩,⟨Z2358,(R Z6212 u82 82),Z2358,Z2358⟩,⟨Z3536,Z6829,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,Z7021,(R u1 Z92 1)⟩,⟨Z961,(R (R Z4966 u76 76) u90 90),(R Z7604 u99 99),Z961⟩,⟨(R u36 Z1831 36),(R Z5734 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2882 u54 54),Z6420,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u79 Z335 79),Z4182,Z7134,(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),(R Z5088 u90 90),(R Z7793 u99 99),(R Z1177 u88 88)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R Z3121 u108 108),(R Z6578 u99 99),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z512,(R (R Z4718 u112 112) u126 126),(R Z7254 u82 82),Z512⟩,⟨Z1370,(R Z5243 u112 112),Z1370,Z1370⟩,⟨(R (R Z2236 u99 99) u108 108),Z6124,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3327,(R Z6748 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),Z4853,Z7446,(R u15 Z735 15)⟩,⟨Z1507,(R (R Z5505 u112 112) u126 126),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6254,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3589,Z6856,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z173,Z3884,Z7067,Z173⟩,⟨Z979,(R Z4989 u76 76),Z7651,Z979⟩,⟨(R u102 Z1906 102),(R Z5822 u126 126),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2956 113),Z6464,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z377,(R Z4378 u90 90),Z7171,Z377⟩,⟨Z1236,Z5116,Z1236,Z1236⟩,⟨Z2130,Z6016,Z2130,Z2130⟩,⟨Z3200,Z6626,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4750 u76 76) u126 126),Z7296,(R u15 Z620 15)⟩,⟨Z1402,(R Z5297 u126 126),Z1402,Z1402⟩,⟨(R u44 Z2255 44),Z6154,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3417,Z6772,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),(R Z4890 u112 112),(R (R Z7503 u88 88) u99 99),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5535 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6298,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3637,Z6893,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R Z6948 u88 88),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4917 u76 76) u112 112),(R (R Z7531 u88 88) u99 99),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5582 u90 90) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6359 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4050 u76 76),Z7097,(R Z268 u22 22)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5037 u76 76),(R Z7704 u99 99),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1972 102),(R Z5853 u112 112),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),Z6522,(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4530,(R (R Z7208 u82 82) u88 88),(R u65 Z437 65)⟩,⟨Z1294,(R Z5179 u112 112),Z1294,Z1294⟩,⟨(R u44 Z2151 44),Z6064,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3255 127),Z6692,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z688,Z4782,Z7343,Z688⟩,⟨(R (R Z1443 u76 76) u90 90),Z5432,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2339,(R Z6195 u82 82),Z2339,Z2339⟩,⟨Z3496,Z6807,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,Z6994,(R u1 Z43 1)⟩,⟨Z934,(R (R Z4952 u76 76) u90 90),Z7567,Z934⟩,⟨(R u36 Z1819 36),(R Z5662 u126 126),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2806,(R Z6390 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4116 u76 76),Z7118,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1129,(R (R Z5054 u76 76) u120 120),Z7755,Z1129⟩,⟨(R u36 Z2035 36),Z5910,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u44 Z3087 44),Z6555,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z482,(R Z4678 u112 112),(R Z7234 u82 82),Z482⟩,⟨Z1310,(R Z5221 u126 126),Z1310,Z1310⟩,⟨(R Z2183 u108 108),(R Z6102 u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3272 63),Z6730,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z717,(R Z4820 u90 90),(R Z7407 u88 88),Z717⟩,⟨Z1483,Z5482,Z1483,Z1483⟩,⟨Z2367,(R Z6222 u82 82),Z2367,Z2367⟩,⟨Z3553,Z6836,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R Z7041 u82 82),(R u65 Z116 65)⟩,⟨Z966,(R (R Z4972 u76 76) u90 90),Z7631,Z966⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5740 u120 120),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2912,Z6436,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z4202,(R Z7144 u99 99),(R u79 Z344 79)⟩,⟨Z1187,(R Z5099 u120 120),Z7802,Z1187⟩,⟨Z2104,Z5988,Z2104,Z2104⟩,⟨(R u63 Z3125 63),(R Z6590 u99 99),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4733 u76 76),(R (R Z7259 u82 82) u99 99),(R u79 Z551 79)⟩,⟨Z1389,(R Z5255 u120 120),Z1389,Z1389⟩,⟨(R u44 Z2243 44),Z6130,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3357,(R Z6753 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R Z4858 u126 126),Z7461,(R u79 Z742 79)⟩,⟨Z1516,(R Z5509 u90 90),Z1516,Z1516⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6260 u99 99),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3596,Z6865,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3974 u76 76),Z7074,(R Z190 u100 100)⟩,⟨Z983,(R Z4997 u76 76),(R Z7656 u99 99),Z983⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z5828 u112 112),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨Z2969,Z6482,Z2969,Z2969⟩⟩,⟨⟨Z390,(R (R Z4410 u90 90) u120 120),(R Z7178 u82 82),Z390⟩,⟨Z1259,(R Z5137 u126 126),Z1259,Z1259⟩,⟨Z2135,Z6028,Z2135,Z2135⟩,⟨(R u63 Z3233 63),Z6631,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4757,(R Z7310 u88 88),(R u15 Z632 15)⟩,⟨Z1406,(R Z5303 u112 112),Z1406,Z1406⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6160,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3434,(R Z6779 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),(R Z4895 u120 120),(R Z7508 u88 88),(R u15 Z759 15)⟩,⟨Z1606,(R (R Z5539 u90 90) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6310,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3645,(R Z6902 u82 82),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,(R Z6910 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R Z4901 u120 120),(R Z7514 u88 88),(R u15 Z764 15)⟩,⟨Z1630,(R Z5566 u90 90),Z1630,Z1630⟩,⟨(R u49 Z2549 49),Z6323,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z199 1),Z4002,(R Z7083 u88 88),(R u1 Z199 1)⟩,⟨Z988,(R Z5006 u76 76),Z7669,Z988⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5838,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨Z2983,Z6495,Z2983,Z2983⟩⟩,⟨⟨(R Z402 u88 88),Z4446,(R Z7190 u82 82),(R Z402 u88 88)⟩,⟨Z1280,(R Z5147 u126 126),Z1280,Z1280⟩,⟨(R u44 Z2140 44),Z6042,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3239 63),Z6643,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4766,(R Z7319 u88 88),(R u79 Z648 79)⟩,⟨Z1411,(R (R Z5309 u112 112) u126 126),Z1411,Z1411⟩,⟨Z2295,(R Z6174 u82 82),Z2295,Z2295⟩,⟨Z3458,Z6790,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R Z6956 u88 88),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4923 u76 76) u90 90),(R (R Z7538 u88 88) u99 99),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5605 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2666 36),(R (R Z6368 u88 88) u99 99),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4078 u76 76),Z7104,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1046 u22 22),(R Z5042 u76 76),Z7717,(R Z1046 u22 22)⟩,⟨Z1983,(R (R Z5859 u112 112) u126 126),Z1983,Z1983⟩,⟨(R u127 Z3049 127),(R Z6536 u99 99),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4550 u126 126),(R Z7215 u82 82),(R u65 Z449 65)⟩,⟨Z1299,(R (R Z5187 u112 112) u120 120),Z1299,Z1299⟩,⟨Z2156,Z6074,Z2156,Z2156⟩,⟨(R u127 Z3260 127),Z6708,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,Z4806,Z7352,Z694⟩,⟨Z1452,Z5447,Z1452,Z1452⟩,⟨Z2347,(R Z6202 u82 82),Z2347,Z2347⟩,⟨Z3506,Z6817,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R Z7005 u99 99),(R u65 Z65 65)⟩,⟨Z941,(R Z4959 u76 76),Z7584,Z941⟩,⟨(R u36 Z1824 36),(R Z5703 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2849 127),Z6402,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4134 u90 90),Z7125,(R u15 Z309 15)⟩,⟨Z1153,Z5062,(R Z7772 u99 99),Z1153⟩,⟨Z2040,Z5958,Z2040,Z2040⟩,⟨Z3108,Z6566,Z3108,Z3108⟩⟩,⟨⟨Z503,(R Z4694 u112 112),(R Z7244 u82 82),Z503⟩,⟨Z1344,(R Z5228 u90 90),Z1344,Z1344⟩,⟨(R Z2188 u108 108),Z6110,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3317,Z6737,Z3317,Z3317⟩⟩,⟨⟨Z722,Z4831,Z7420,Z722⟩,⟨Z1497,Z5492,Z1497,Z1497⟩,⟨Z2381,Z6234,Z2381,Z2381⟩,⟨Z3564,Z6845,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7047 u82 82),Z141⟩,⟨Z972,(R (R Z4977 u76 76) u90 90),Z7640,Z972⟩,⟨Z1885,(R (R Z5749 u112 112) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2940 113),Z6452,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z356,(R Z4238 u112 112),Z7154,Z356⟩,⟨Z1192,(R Z5104 u90 90),Z7827,Z1192⟩,⟨Z2110,(R Z5996 u99 99),Z2110,Z2110⟩,⟨(R u127 Z3162 127),Z6603,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R Z4739 u76 76),(R Z7272 u82 82),Z579⟩,⟨Z1395,(R Z5267 u126 126),Z1395,Z1395⟩,⟨(R u44 Z2248 44),Z6139,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3380,(R Z6761 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),Z4881,(R Z7490 u88 88),(R u79 Z747 79)⟩,⟨(R u86 Z1534 86),(R (R Z5517 u90 90) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2510 49),Z6270,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3615,Z6885,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z6922,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R Z4906 u76 76),(R Z7519 u88 88),(R u15 Z768 15)⟩,⟨Z1648,(R (R Z5571 u90 90) u126 126),Z1648,Z1648⟩,⟨(R u49 Z2597 49),Z6346,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4026,(R Z7087 u88 88),(R u65 Z226 65)⟩,⟨Z995,(R Z5010 u76 76),Z7690,Z995⟩,⟨(R u118 (R u102 Z1964 102) 118),(R Z5843 u112 112),(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨Z2989,Z6504,Z2989,Z2989⟩⟩,⟨⟨Z406,(R Z4466 u126 126),(R Z7195 u82 82),Z406⟩,⟨(R Z1286 u90 90),(R Z5169 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,Z6052,Z2144,Z2144⟩,⟨(R u127 Z3248 127),Z6652,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4771,Z7331,(R u79 Z659 79)⟩,⟨Z1420,(R Z5419 u90 90),Z1420,Z1420⟩,⟨Z2303,(R Z6182 u82 82),Z2303,Z2303⟩,⟨Z3464,(R Z6796 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,Z6971,(R u1 Z36 1)⟩,⟨(R Z887 u22 22),(R Z4929 u76 76),(R Z7548 u88 88),(R Z887 u22 22)⟩,⟨(R u102 Z1756 102),(R Z5639 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2695 u114 114) u120 120),(R Z6375 u88 88),(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4100 u76 76),(R Z7109 u99 99),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u86 Z1057 86),(R (R Z5046 u76 76) u126 126),(R Z7734 u99 99),(R u86 Z1057 86)⟩,⟨Z2013,(R (R Z5865 u112 112) u126 126),Z2013,Z2013⟩,⟨(R u127 Z3057 127),Z6542,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R Z4638 u120 120),(R Z7220 u82 82),Z459⟩,⟨Z1303,(R (R Z5191 u120 120) u126 126),Z1303,Z1303⟩,⟨Z2170,Z6080,Z2170,Z2170⟩,⟨Z3264,Z6720,Z3264,Z3264⟩⟩,⟨⟨Z702,Z4811,(R Z7363 u99 99),Z702⟩,⟨Z1468,Z5457,Z1468,Z1468⟩,⟨Z2352,(R Z6207 u82 82),Z2352,Z2352⟩,⟨Z3521,Z6822,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3832,Z7016,(R Z87 u82 82)⟩,⟨Z951,(R (R Z4963 u76 76) u120 120),Z7590,Z951⟩,⟨(R u36 Z1828 36),(R Z5729 u120 120),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2878,Z6410,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z328 79),Z4170,Z7130,(R u79 Z328 79)⟩,⟨Z1171,(R Z5069 u112 112),(R Z7779 u99 99),Z1171⟩,⟨Z2050,Z5966,Z2050,Z2050⟩,⟨(R Z3118 u108 108),(R Z6574 u99 99),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4712 u112 112) u120 120),(R Z7250 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1356,(R (R Z5234 u90 90) u126 126),Z1356,Z1356⟩,⟨(R u44 Z2193 44),Z6118,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3324,Z6744,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),Z4842,Z7443,(R u15 Z731 15)⟩,⟨Z1503,(R Z5499 u112 112),Z1503,Z1503⟩,⟨Z2401,Z6246,Z2401,Z2401⟩,⟨Z3575,(R Z6852 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3881,Z7057,(R u36 Z160 36)⟩,⟨Z976,(R Z4985 u76 76),Z7646,Z976⟩,⟨Z1897,Z5818,Z1897,Z1897⟩,⟨(R u113 Z2952 113),(R Z6458 u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z367,(R Z4356 u112 112),Z7162,Z367⟩,⟨Z1202,(R (R Z5111 u90 90) u112 112),Z1202,Z1202⟩,⟨Z2116,Z6004,Z2116,Z2116⟩,⟨Z3189,Z6616,Z3189,Z3189⟩⟩,⟨⟨Z586,(R (R Z4747 u76 76) u112 112),(R Z7279 u82 82),Z586⟩,⟨Z1399,Z5292,Z1399,Z1399⟩,⟨(R u44 Z2252 44),Z6144,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3399,Z6767,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z751 79),(R Z4885 u112 112),(R Z7500 u88 88),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5525 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6284,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3619,Z6890,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,Z6939,(R u65 Z20 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4914 u76 76),(R Z7527 u88 88),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1656 u88 88),(R (R Z5578 u90 90) u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),(R Z6355 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4038 u120 120),(R Z7094 u88 88),(R u65 Z239 65)⟩,⟨Z1016,(R (R Z5033 u76 76) u120 120),(R Z7698 u99 99),Z1016⟩,⟨(R u102 Z1968 102),(R Z5848 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3012 u114 114) u126 126),Z6518,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4502 u120 120),(R (R Z7205 u82 82) u88 88),(R u1 Z424 1)⟩,⟨Z1291,(R Z5174 u112 112),Z1291,Z1291⟩,⟨(R u44 Z2148 44),Z6060,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3252 127),Z6670,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z680,Z4778,Z7336,Z680⟩,⟨Z1438,(R (R Z5427 u90 90) u112 112),Z1438,Z1438⟩,⟨Z2326,(R Z6190 u82 82),Z2326,Z2326⟩,⟨Z3491,(R Z6803 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,Z6978,(R u1 Z40 1)⟩,⟨Z922,(R (R Z4934 u76 76) u120 120),(R Z7561 u88 88),Z922⟩,⟨(R u36 Z1772 36),(R Z5648 u112 112),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2717 49),(R Z6386 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4110 u76 76) u120 120),Z7114,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R (R Z5051 u76 76) u112 112) u120 120),Z7750,(R u118 (R u86 Z1112 86) 118)⟩,⟨(R Z2028 u99 99),(R (R Z5871 u112 112) u126 126),(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z3071,Z6547,Z3071,Z3071⟩⟩,⟨⟨Z475,(R Z4658 u112 112),(R Z7228 u82 82),Z475⟩,⟨Z1307,(R Z5218 u112 112),Z1307,Z1307⟩,⟨Z2180,Z6092,Z2180,Z2180⟩,⟨(R u63 Z3268 63),Z6724,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z714,(R Z4815 u90 90),(R (R Z7402 u88 88) u99 99),Z714⟩,⟨Z1478,Z5462,Z1478,Z1478⟩,⟨Z2360,(R Z6218 u82 82),Z2360,Z2360⟩,⟨Z3540,(R Z6830 u99 99),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,Z7031,(R u1 Z104 1)⟩,⟨Z962,(R (R Z4967 u76 76) u90 90),Z7611,Z962⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5735 u120 120),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2883 u54 54),Z6423,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4186 u126 126),Z7136,(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),Z5091,(R Z7795 u99 99),(R Z1179 u88 88)⟩,⟨Z2084,Z5980,Z2084,Z2084⟩,⟨(R Z3122 u108 108),(R Z6580 u99 99),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4722 u120 120),(R Z7256 u82 82),(R u15 Z518 15)⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨(R (R Z2237 u99 99) u108 108),Z6126,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3328,(R (R Z6750 u82 82) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z737 15),(R Z4855 u112 112),Z7450,(R u15 Z737 15)⟩,⟨Z1510,(R Z5506 u120 120),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6255,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3591,Z6859,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z179,Z3885,Z7070,Z179⟩,⟨Z980,(R Z4991 u76 76),(R Z7652 u99 99),Z980⟩,⟨(R Z1923 u117 117),(R Z5824 u112 112),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u113 Z2958 113),Z6467,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z378,(R Z4398 u90 90),(R (R Z7174 u82 82) u88 88),Z378⟩,⟨Z1241,(R Z5126 u126 126),Z1241,Z1241⟩,⟨Z2131,Z6018,Z2131,Z2131⟩,⟨(R Z3201 u54 54),Z6627,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z621 15),Z4751,(R Z7307 u88 88),(R u15 Z621 15)⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6155,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3418,Z6775,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z755 79),(R Z4891 u120 120),(R Z7504 u88 88),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5536 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6302,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3639,Z6894,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z6949 u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4918 u76 76) u120 120),(R (R Z7532 u88 88) u99 99),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5583 u90 90) u112 112) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2645 u99 99),(R Z6362 u88 88),(R Z2645 u99 99),(R Z2645 u99 99)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4054 u76 76),(R Z7098 u99 99),(R Z269 u38 38)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5038 u76 76) u112 112),Z7705,(R (R Z1022 u82 82) u88 88)⟩,⟨Z1977,Z5855,Z1977,Z1977⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),Z6524,(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4534,(R (R Z7209 u82 82) u88 88),(R u65 Z440 65)⟩,⟨Z1295,(R Z5180 u120 120),Z1295,Z1295⟩,⟨(R u44 Z2152 44),(R Z6066 u99 99),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3256 127),Z6698,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z689,(R Z4783 u126 126),(R Z7344 u99 99),Z689⟩,⟨(R (R Z1444 u76 76) u90 90),Z5436,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2342,(R Z6196 u82 82),Z2342,Z2342⟩,⟨Z3498,Z6808,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,Z6997,(R u1 Z44 1)⟩,⟨Z935,(R Z4953 u76 76),Z7568,Z935⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5689 u112 112),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u63 Z2814 63),(R Z6392 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4117 u76 76) u126 126),(R Z7119 u99 99),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1130,(R (R (R Z5055 u76 76) u120 120) u126 126),Z7758,Z1130⟩,⟨(R u36 Z2036 36),(R Z5918 u99 99),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u44 Z3091 44),Z6556,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z483,(R Z4680 u112 112),(R Z7235 u82 82),Z483⟩,⟨Z1311,(R Z5222 u90 90),Z1311,Z1311⟩,⟨(R Z2184 u108 108),(R Z6103 u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3273 63),(R Z6731 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z718,(R (R Z4822 u90 90) u112 112),Z7411,Z718⟩,⟨Z1491,(R Z5485 u120 120),Z1491,Z1491⟩,⟨(R Z2369 u38 38),(R Z6224 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3555,Z6838,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R Z7042 u82 82),(R u65 Z117 65)⟩,⟨Z967,(R (R Z4973 u76 76) u90 90),Z7633,Z967⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5743 u112 112),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2917 49),Z6438,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z346 79),Z4206,Z7145,(R u79 Z346 79)⟩,⟨Z1188,Z5100,Z7812,Z1188⟩,⟨Z2105,Z5990,Z2105,Z2105⟩,⟨(R u63 Z3126 63),(R Z6592 u99 99),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4734 u76 76),(R (R Z7261 u82 82) u99 99),(R u79 Z555 79)⟩,⟨Z1390,Z5261,Z1390,Z1390⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6131,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3372,(R Z6754 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),Z4877,Z7465,(R u79 Z743 79)⟩,⟨Z1519,(R Z5510 u90 90),Z1519,Z1519⟩,⟨(R u44 Z2465 44),Z6264,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3602,Z6866,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3978,Z7075,(R (R Z191 u76 76) u100 100)⟩,⟨Z984,(R (R Z4998 u76 76) u112 112),(R Z7657 u99 99),Z984⟩,⟨(R u102 Z1954 102),(R (R Z5832 u112 112) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2976,Z6484,Z2976,Z2976⟩⟩,⟨⟨Z392,(R (R Z4418 u90 90) u126 126),(R (R Z7179 u82 82) u99 99),Z392⟩,⟨Z1260,Z5141,Z1260,Z1260⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R u63 Z3234 63),Z6638,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4760,(R (R Z7311 u88 88) u99 99),(R u15 Z634 15)⟩,⟨Z1407,(R Z5304 u120 120),Z1407,Z1407⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6166,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3451,Z6783,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),(R Z4897 u126 126),(R Z7509 u88 88),(R u15 Z760 15)⟩,⟨Z1617,(R Z5540 u90 90),Z1617,Z1617⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z6312,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩,⟨Z3661,(R (R Z6903 u82 82) u88 88),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R Z6914 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R (R Z4902 u120 120) u126 126),(R Z7515 u88 88),(R u15 Z765 15)⟩,⟨Z1631,(R Z5567 u90 90),Z1631,Z1631⟩,⟨(R u49 Z2550 49),Z6335,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4006,(R Z7084 u88 88),(R u1 Z200 1)⟩,⟨Z989,(R Z5007 u76 76),Z7670,Z989⟩,⟨(R u102 Z1961 102),(R Z5839 u112 112),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2984,Z6496,Z2984,Z2984⟩⟩,⟨⟨(R Z403 u88 88),Z4450,(R Z7191 u82 82),(R Z403 u88 88)⟩,⟨(R Z1282 u90 90),Z5165,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2141,(R Z6046 u88 88),Z2141,Z2141⟩,⟨(R u63 Z3242 63),Z6644,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4767 u126 126),Z7320,(R u79 Z656 79)⟩,⟨Z1412,(R Z5310 u120 120),Z1412,Z1412⟩,⟨Z2300,(R (R Z6178 u82 82) u88 88),Z2300,Z2300⟩,⟨Z3460,(R Z6793 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,Z6959,(R u65 Z31 65)⟩,⟨Z878,(R Z4924 u76 76),(R Z7539 u88 88),Z878⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R u36 Z2667 36),(R Z6370 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4094 u76 76),Z7106,(R u86 Z276 86)⟩,⟨(R Z1048 u22 22),(R (R Z5043 u76 76) u112 112),Z7727,(R Z1048 u22 22)⟩,⟨Z1999,(R (R Z5861 u120 120) u126 126),Z1999,Z1999⟩,⟨(R u127 Z3050 127),Z6538,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4630,(R Z7216 u82 82),(R u65 Z450 65)⟩,⟨Z1300,(R Z5188 u112 112),Z1300,Z1300⟩,⟨Z2167,Z6075,Z2167,Z2167⟩,⟨(R u127 Z3261 127),Z6713,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,Z4807,Z7355,Z695⟩,⟨Z1464,(R Z5450 u112 112),Z1464,Z1464⟩,⟨Z2348,(R Z6203 u82 82),Z2348,Z2348⟩,⟨Z3510,Z6818,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R Z7006 u99 99),(R u65 Z66 65)⟩,⟨Z948,(R Z4960 u76 76),Z7587,Z948⟩,⟨(R u36 Z1825 36),(R Z5705 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2850 127),Z6404,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4138,Z7127,(R u15 Z315 15)⟩,⟨Z1154,Z5066,(R Z7775 u99 99),Z1154⟩,⟨(R u36 Z2047 36),Z5960,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3110,Z6567,Z3110,Z3110⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4696 u112 112),(R Z7245 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1349,(R Z5230 u90 90),Z1349,Z1349⟩,⟨Z2189,Z6112,Z2189,Z2189⟩,⟨Z3320,Z6738,Z3320,Z3320⟩⟩,⟨⟨Z723,(R Z4835 u120 120),Z7424,Z723⟩,⟨Z1499,(R Z5493 u126 126),Z1499,Z1499⟩,⟨(R u102 Z2383 102),(R Z6238 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3566,Z6847,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z146,Z3876,(R Z7049 u82 82),Z146⟩,⟨Z973,(R (R (R Z4978 u76 76) u90 90) u126 126),Z7642,Z973⟩,⟨(R Z1893 u38 38),(R Z5750 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2943 113),Z6454,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z359,(R Z4242 u120 120),Z7155,Z359⟩,⟨Z1199,(R Z5107 u90 90),Z7829,Z1199⟩,⟨Z2112,Z5998,Z2112,Z2112⟩,⟨(R u127 Z3163 127),Z6607,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4740 u76 76),(R Z7274 u82 82),(R u44 Z580 44)⟩,⟨Z1396,Z5286,Z1396,Z1396⟩,⟨(R u44 Z2249 44),Z6140,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3392,(R Z6763 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R Z4882 u126 126),(R Z7491 u88 88),(R u79 Z748 79)⟩,⟨(R u86 Z1540 86),(R (R Z5518 u90 90) u120 120),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2511 49),Z6278,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3616,Z6886,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3697,(R Z6932 u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z786 79),(R (R Z4907 u76 76) u90 90),(R Z7521 u88 88),(R u79 Z786 79)⟩,⟨(R Z1653 u88 88),(R (R Z5573 u90 90) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2598 49),(R Z6350 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4030,(R Z7088 u88 88),(R u65 Z227 65)⟩,⟨Z1004,(R (R Z5011 u76 76) u126 126),Z7693,Z1004⟩,⟨(R u102 Z1965 102),(R Z5844 u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2990,Z6506,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z414 1),Z4470,(R (R Z7202 u82 82) u88 88),(R u1 Z414 1)⟩,⟨Z1287,(R Z5171 u126 126),Z1287,Z1287⟩,⟨Z2145,Z6054,Z2145,Z2145⟩,⟨(R u127 Z3249 127),Z6658,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4772,Z7332,(R u79 Z660 79)⟩,⟨Z1425,(R Z5420 u90 90),Z1425,Z1425⟩,⟨Z2304,(R Z6184 u82 82),Z2304,Z2304⟩,⟨Z3465,(R (R Z6797 u88 88) u99 99),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,Z6972,(R u1 Z37 1)⟩,⟨Z888,(R Z4930 u76 76),(R Z7549 u88 88),Z888⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5640 u120 120),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2696 u100 100) u114 114) u120 120),(R Z6376 u88 88),(R (R (R Z2696 u100 100) u114 114) u120 120),(R (R (R Z2696 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4102 u76 76),Z7110,(R u86 Z285 86)⟩,⟨(R Z1075 u117 117),(R (R Z5047 u76 76) u112 112),(R Z7738 u99 99),(R Z1075 u117 117)⟩,⟨(R Z2024 u99 99),(R (R Z5867 u120 120) u126 126),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u127 Z3061 127),Z6543,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z465,(R Z4646 u126 126),(R Z7224 u82 82),Z465⟩,⟨Z1304,(R Z5208 u90 90),Z1304,Z1304⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨(R u63 Z3265 63),Z6721,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z703,(R Z4812 u126 126),(R Z7367 u99 99),Z703⟩,⟨Z1469,Z5458,Z1469,Z1469⟩,⟨Z2354,(R Z6208 u82 82),Z2354,Z2354⟩,⟨Z3524,Z6826,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3842,Z7018,Z88⟩,⟨Z952,(R Z4964 u76 76),Z7596,Z952⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5732,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R Z2880 u54 54),Z6412,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4174 u112 112),Z7131,(R u79 Z331 79)⟩,⟨Z1174,(R Z5070 u120 120),(R Z7781 u99 99),Z1174⟩,⟨(R u102 Z2060 102),Z5970,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3119,(R Z6575 u99 99),Z3119,Z3119⟩⟩,⟨⟨(R Z510 u90 90),(R Z4714 u112 112),(R Z7251 u82 82),(R Z510 u90 90)⟩,⟨Z1364,Z5236,Z1364,Z1364⟩,⟨(R u44 Z2197 44),Z6120,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3325,Z6745,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),Z4847,(R Z7444 u99 99),(R u15 Z732 15)⟩,⟨Z1504,(R (R Z5503 u112 112) u120 120),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6248,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3579,(R Z6853 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3882,Z7058,(R u36 Z161 36)⟩,⟨Z977,(R (R Z4987 u76 76) u112 112),Z7648,Z977⟩,⟨(R u102 Z1899 102),(R Z5819 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),(R Z6460 u99 99),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z369,(R Z4370 u90 90),Z7167,Z369⟩,⟨(R Z1203 u22 22),(R (R Z5112 u90 90) u120 120),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2119,Z6006,Z2119,Z2119⟩,⟨Z3196,Z6618,Z3196,Z3196⟩⟩,⟨⟨Z618,(R (R Z4748 u76 76) u120 120),(R Z7287 u82 82),Z618⟩,⟨Z1400,(R Z5294 u112 112),Z1400,Z1400⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6146,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3412,Z6768,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z752 79),(R Z4886 u120 120),(R Z7501 u88 88),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5529 u90 90) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6290,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3620,Z6891,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,Z6945,(R u65 Z21 65)⟩,⟨Z811,(R Z4915 u76 76),(R Z7528 u88 88),Z811⟩,⟨(R Z1657 u88 88),(R (R Z5580 u90 90) u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2624 113),(R Z6356 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z244,Z4042,Z7095,Z244⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5035 u76 76) u126 126),(R Z7701 u99 99),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u118 (R u102 Z1969 102) 118),(R (R Z5849 u112 112) u126 126),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z6519,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4506,(R (R (R Z7206 u82 82) u88 88) u99 99),(R u1 Z426 1)⟩,⟨Z1292,(R Z5175 u120 120),Z1292,Z1292⟩,⟨(R u44 Z2149 44),Z6062,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3253 127),Z6672,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z682,(R Z4780 u112 112),Z7340,Z682⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5428 u90 90) u120 120),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2327,(R Z6192 u82 82),Z2327,Z2327⟩,⟨Z3493,(R Z6805 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,Z6981,(R u1 Z41 1)⟩,⟨Z923,(R Z4935 u76 76),(R Z7563 u88 88),Z923⟩,⟨Z1783,(R Z5650 u120 120),Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R Z6387 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4112 u76 76) u120 120),Z7115,(R u86 Z290 86)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R Z5052 u76 76) u112 112),Z7751,(R u118 (R u86 Z1122 86) 118)⟩,⟨(R Z2029 u99 99),(R (R Z5872 u120 120) u126 126),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u44 Z3085 44),Z6548,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z476,(R Z4659 u112 112),(R (R Z7229 u82 82) u99 99),Z476⟩,⟨Z1308,(R Z5219 u120 120),Z1308,Z1308⟩,⟨Z2181,Z6099,Z2181,Z2181⟩,⟨(R u63 Z3269 63),Z6725,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R Z4818 u90 90),(R Z7403 u88 88),Z715⟩,⟨Z1479,(R Z5463 u126 126),Z1479,Z1479⟩,⟨Z2361,(R Z6219 u82 82),Z2361,Z2361⟩,⟨Z3542,Z6832,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z113,Z3849,(R (R Z7039 u82 82) u88 88),Z113⟩,⟨Z964,(R (R Z4968 u76 76) u90 90),Z7617,Z964⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5737 u126 126),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2884,Z6424,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z341 79),Z4194,(R Z7138 u99 99),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),Z5095,Z7797,(R Z1180 u88 88)⟩,⟨Z2095,Z5982,Z2095,Z2095⟩,⟨(R Z3123 u108 108),(R Z6586 u99 99),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4726 u120 120) u126 126),(R (R Z7257 u82 82) u99 99),(R u15 Z531 15)⟩,⟨Z1382,Z5247,Z1382,Z1382⟩,⟨(R Z2238 u108 108),Z6127,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3345,(R Z6751 u82 82),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z739 15),(R Z4856 u120 120),(R Z7454 u99 99),(R u15 Z739 15)⟩,⟨Z1512,(R (R Z5507 u120 120) u126 126),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3593,Z6860,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3886,Z7071,(R Z188 u76 76)⟩,⟨Z981,(R Z4995 u76 76),(R Z7653 u99 99),Z981⟩,⟨(R u102 Z1951 102),(R Z5825 u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2961,Z6468,Z2961,Z2961⟩⟩,⟨⟨Z380,(R Z4402 u90 90),(R Z7176 u82 82),Z380⟩,⟨Z1247,Z5127,Z1247,Z1247⟩,⟨Z2133,Z6020,Z2133,Z2133⟩,⟨(R Z3203 u54 54),Z6629,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4754 u90 90),(R Z7308 u88 88),(R u15 Z622 15)⟩,⟨Z1404,(R Z5299 u112 112),Z1404,Z1404⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6156,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3420,Z6776,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),Z4892,(R Z7505 u88 88),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5537 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6304,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3641,Z6897,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R (R Z6950 u88 88) u99 99),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4919 u76 76),(R (R Z7533 u88 88) u99 99),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5585 u90 90) u120 120) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R Z6363 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4062 u76 76),Z7100,(R (R Z270 u22 22) u38 38)⟩,⟨Z1023,(R (R Z5039 u76 76) u120 120),Z7712,Z1023⟩,⟨Z1978,(R Z5856 u126 126),Z1978,Z1978⟩,⟨(R u63 Z3025 63),Z6532,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4538 u112 112),(R (R Z7211 u82 82) u88 88),(R u65 Z441 65)⟩,⟨Z1296,(R Z5183 u112 112),Z1296,Z1296⟩,⟨Z2153,(R Z6067 u99 99),Z2153,Z2153⟩,⟨(R u127 Z3257 127),Z6699,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,(R Z4799 u90 90),Z7345,Z690⟩,⟨(R Z1445 u76 76),(R Z5439 u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2343,(R (R Z6197 u82 82) u99 99),Z2343,Z2343⟩,⟨Z3500,(R Z6809 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3808,Z6998,(R u1 Z45 1)⟩,⟨Z938,(R Z4954 u76 76),Z7571,Z938⟩,⟨(R u36 Z1821 36),(R Z5694 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2815 63),(R Z6398 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,(R (R Z4118 u76 76) u126 126),Z7120,Z300⟩,⟨Z1133,(R (R Z5056 u76 76) u126 126),Z7765,Z1133⟩,⟨(R u36 Z2037 36),Z5922,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3099,Z6558,Z3099,Z3099⟩⟩,⟨⟨Z484,(R Z4682 u120 120),(R Z7237 u82 82),Z484⟩,⟨Z1314,(R Z5223 u90 90),Z1314,Z1314⟩,⟨(R Z2185 u108 108),(R Z6104 u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3274 63),(R Z6734 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z719,(R (R Z4823 u90 90) u120 120),Z7412,Z719⟩,⟨Z1494,Z5488,Z1494,Z1494⟩,⟨(R Z2370 u38 38),(R Z6230 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3557,(R Z6839 u99 99),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R Z7043 u82 82),(R u65 Z126 65)⟩,⟨Z969,(R (R Z4974 u76 76) u90 90),(R Z7634 u99 99),Z969⟩,⟨(R u36 Z1837 36),(R Z5746 u126 126),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2920 49),Z6440,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z4210,Z7148,Z349⟩,⟨Z1189,(R Z5101 u126 126),Z7819,Z1189⟩,⟨Z2107,Z5991,Z2107,Z2107⟩,⟨(R u63 Z3127 63),(R Z6598 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4736 u76 76),(R (R Z7262 u82 82) u99 99),(R u79 Z556 79)⟩,⟨Z1392,(R Z5264 u112 112),Z1392,Z1392⟩,⟨(R u44 Z2245 44),Z6132,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3375,(R (R Z6755 u82 82) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),Z4878,Z7470,(R u79 Z744 79)⟩,⟨(R Z1526 u22 22),(R Z5514 u90 90),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u44 Z2467 44),Z6266,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3604,Z6878,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3982,Z7079,(R (R Z192 u76 76) u100 100)⟩,⟨Z985,(R (R Z4999 u76 76) u120 120),(R Z7659 u99 99),Z985⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z5833 u112 112),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z2977,Z6490,Z2977,Z2977⟩⟩,⟨⟨Z397,Z4422,(R Z7181 u82 82),Z397⟩,⟨Z1273,Z5143,Z1273,Z1273⟩,⟨(R u44 Z2137 44),(R Z6034 u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3235 63),Z6639,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4761,(R Z7313 u88 88),(R u79 Z645 79)⟩,⟨Z1408,(R Z5306 u126 126),Z1408,Z1408⟩,⟨(R u44 Z2261 44),Z6168,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3452,(R Z6784 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4898 u112 112) u120 120),(R Z7511 u88 88),(R u15 Z761 15)⟩,⟨Z1627,(R (R Z5541 u90 90) u126 126),Z1627,Z1627⟩,⟨(R u49 Z2543 49),(R Z6314 u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3663,(R Z6905 u82 82),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R Z6918 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R Z4903 u126 126),(R Z7516 u88 88),(R u15 Z766 15)⟩,⟨Z1644,(R (R Z5568 u90 90) u112 112),Z1644,Z1644⟩,⟨(R u49 Z2551 49),Z6338,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4018,(R Z7085 u88 88),(R u1 Z201 1)⟩,⟨Z990,(R (R Z5008 u76 76) u112 112),Z7672,Z990⟩,⟨(R u118 (R u102 Z1962 102) 118),(R Z5840 u120 120),(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨Z2986,(R Z6500 u99 99),Z2986,Z2986⟩⟩,⟨⟨(R Z404 u88 88),(R Z4454 u112 112),(R (R Z7193 u82 82) u99 99),(R Z404 u88 88)⟩,⟨(R Z1283 u90 90),Z5167,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2142,(R Z6048 u88 88),Z2142,Z2142⟩,⟨(R u63 Z3244 63),Z6650,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4769,Z7321,(R u79 Z657 79)⟩,⟨Z1413,(R (R Z5311 u120 120) u126 126),Z1413,Z1413⟩,⟨Z2301,(R (R Z6179 u82 82) u88 88),Z2301,Z2301⟩,⟨Z3462,(R Z6794 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z6961,(R u65 Z34 65)⟩,⟨(R Z885 u22 22),(R Z4925 u76 76),(R Z7542 u88 88),(R Z885 u22 22)⟩,⟨(R u36 Z1726 36),Z5632,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2682,(R Z6371 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u102 Z277 102),(R Z4096 u76 76),Z7107,(R u102 Z277 102)⟩,⟨(R u86 Z1051 86),(R (R Z5044 u76 76) u120 120),Z7729,(R u86 Z1051 86)⟩,⟨Z2001,(R (R Z5863 u112 112) u120 120),Z2001,Z2001⟩,⟨(R u127 Z3051 127),Z6539,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4634 u112 112),(R Z7217 u82 82),(R u65 Z452 65)⟩,⟨Z1301,(R (R Z5189 u112 112) u126 126),Z1301,Z1301⟩,⟨Z2168,Z6076,Z2168,Z2168⟩,⟨(R u127 Z3262 127),(R Z6714 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z696,(R Z4809 u112 112),Z7359,Z696⟩,⟨Z1465,Z5452,Z1465,Z1465⟩,⟨Z2349,(R Z6204 u82 82),Z2349,Z2349⟩,⟨Z3517,Z6819,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R Z7008 u99 99),(R u65 Z68 65)⟩,⟨Z949,(R Z4961 u76 76),(R Z7588 u99 99),Z949⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5706 u120 120) u126 126),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u127 Z2852 127),Z6406,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4142,(R Z7128 u99 99),(R u15 Z318 15)⟩,⟨Z1167,Z5067,(R Z7776 u99 99),Z1167⟩,⟨(R u36 Z2048 36),(R Z5962 u82 82),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3112,Z6568,Z3112,Z3112⟩⟩,⟨⟨(R Z507 u76 76),(R Z4698 u120 120),(R Z7247 u82 82),(R Z507 u76 76)⟩,⟨Z1350,(R (R Z5231 u90 90) u112 112),Z1350,Z1350⟩,⟨(R u44 Z2191 44),(R Z6114 u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3321,(R Z6739 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z726 15),Z4836,(R Z7425 u99 99),(R u15 Z726 15)⟩,⟨Z1500,(R Z5495 u112 112),Z1500,Z1500⟩,⟨(R u102 Z2392 102),(R Z6240 u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3572,(R Z6848 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z158,Z3878,(R Z7050 u82 82),Z158⟩,⟨Z974,(R Z4980 u76 76),(R Z7643 u99 99),Z974⟩,⟨(R Z1894 u38 38),(R (R Z5751 u120 120) u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2946 113),Z6455,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z365,(R Z4250 u126 126),Z7157,Z365⟩,⟨Z1200,(R Z5108 u90 90),Z7831,Z1200⟩,⟨Z2113,Z6002,Z2113,Z2113⟩,⟨(R u127 Z3166 127),Z6608,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4744 u76 76),(R Z7275 u82 82),(R u44 Z581 44)⟩,⟨Z1397,(R Z5288 u112 112),Z1397,Z1397⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6142,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3395,(R Z6765 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z749 79),Z4883,(R (R Z7492 u88 88) u99 99),(R u79 Z749 79)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5519 u90 90),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2512 49),Z6280,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3617,(R Z6887 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,Z6933,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),(R Z4908 u76 76),(R (R Z7522 u88 88) u99 99),(R u79 Z787 79)⟩,⟨(R Z1654 u88 88),(R (R Z5574 u90 90) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6352 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4034 u112 112),(R Z7091 u88 88),(R u65 Z232 65)⟩,⟨Z1005,(R Z5030 u76 76),Z7694,Z1005⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z5846 u126 126),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨Z2991,Z6508,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z415 1),Z4482,(R (R Z7203 u82 82) u88 88),(R u1 Z415 1)⟩,⟨Z1289,Z5172,Z1289,Z1289⟩,⟨Z2146,Z6056,Z2146,Z2146⟩,⟨(R u127 Z3250 127),Z6660,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4773,Z7333,Z669⟩,⟨Z1427,(R Z5424 u90 90),Z1427,Z1427⟩,⟨Z2319,(R Z6186 u82 82),Z2319,Z2319⟩,⟨Z3467,(R Z6799 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z6973 u99 99),(R u1 Z38 1)⟩,⟨(R Z889 u22 22),(R Z4931 u76 76),(R Z7551 u88 88),(R Z889 u22 22)⟩,⟨(R u36 Z1770 36),(R Z5646 u126 126),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2697 u100 100) u114 114),(R Z6378 u88 88),(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4106 u76 76) u112 112),Z7111,(R u86 Z287 86)⟩,⟨(R u86 Z1110 86),(R Z5049 u76 76),(R Z7740 u99 99),(R u86 Z1110 86)⟩,⟨(R Z2025 u99 99),(R (R Z5869 u112 112) u120 120),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u127 Z3062 127),Z6544,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,Z4653,(R Z7226 u82 82),Z471⟩,⟨Z1305,Z5211,Z1305,Z1305⟩,⟨Z2172,Z6088,Z2172,Z2172⟩,⟨(R u63 Z3266 63),(R Z6722 u99 99),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,(R Z4813 u90 90),Z7377,Z704⟩,⟨Z1470,(R Z5460 u112 112),Z1470,Z1470⟩,⟨Z2355,(R Z6210 u82 82),Z2355,Z2355⟩,⟨Z3525,Z6828,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3845,Z7019,(R u1 Z91 1)⟩,⟨Z960,(R (R Z4965 u76 76) u126 126),(R Z7598 u99 99),Z960⟩,⟨(R u36 Z1830 36),Z5733,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2881 u54 54),(R Z6416 u99 99),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4178 u120 120),Z7133,(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),(R Z5072 u126 126),(R Z7786 u99 99),(R Z1176 u88 88)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z5974 u88 88),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R Z3120 u108 108),(R Z6576 u99 99),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4716 u112 112),(R Z7253 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1369,Z5240,Z1369,Z1369⟩,⟨Z2203,Z6122,Z2203,Z2203⟩,⟨Z3326,Z6747,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),Z4852,Z7445,(R u15 Z734 15)⟩,⟨Z1506,(R Z5504 u112 112),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6250,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3587,(R Z6855 u99 99),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z162,Z3883,Z7061,Z162⟩,⟨Z978,(R (R Z4988 u76 76) u120 120),Z7649,Z978⟩,⟨(R u102 Z1901 102),Z5821,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2955 113),Z6463,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z372,(R Z4374 u90 90),Z7169,Z372⟩,⟨Z1235,(R (R Z5114 u90 90) u126 126),Z1235,Z1235⟩,⟨Z2121,Z6014,Z2121,Z2121⟩,⟨(R Z3199 u54 54),Z6620,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4749 u76 76),(R Z7291 u82 82),(R u15 Z619 15)⟩,⟨Z1401,(R Z5295 u120 120),Z1401,Z1401⟩,⟨(R u44 Z2254 44),Z6148,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3415,Z6769,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z753 79),(R Z4888 u126 126),(R Z7502 u88 88),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5531 u90 90) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6294 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3632,(R Z6892 u99 99),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,(R Z6947 u88 88),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4916 u76 76),(R Z7530 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5581 u90 90) u112 112) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6358 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,(R Z4046 u126 126),Z7096,Z247⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5036 u76 76),(R Z7702 u99 99),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u118 (R u102 Z1970 102) 118),(R (R Z5851 u120 120) u126 126),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R (R Z3015 u90 90) u114 114),Z6520,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4510 u126 126),(R (R Z7207 u82 82) u88 88),(R u65 Z434 65)⟩,⟨Z1293,(R Z5177 u126 126),Z1293,Z1293⟩,⟨(R u44 Z2150 44),Z6063,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3254 127),Z6690,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z686,(R Z4781 u120 120),Z7342,Z686⟩,⟨(R Z1442 u90 90),(R (R Z5430 u90 90) u126 126),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2338,(R Z6194 u82 82),Z2338,Z2338⟩,⟨Z3495,Z6806,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,Z6985,(R u1 Z42 1)⟩,⟨Z924,(R (R Z4936 u76 76) u126 126),(R Z7565 u88 88),Z924⟩,⟨Z1791,(R Z5660 u120 120),Z1791,Z1791⟩,⟨(R Z2724 u54 54),(R Z6388 u88 88),(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4114 u76 76),Z7117,(R u102 Z291 102)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R (R Z5053 u76 76) u112 112) u126 126),Z7753,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2030,Z5902,Z2030,Z2030⟩,⟨Z3086,Z6554,Z3086,Z3086⟩⟩,⟨⟨Z478,(R Z4669 u126 126),(R Z7231 u82 82),Z478⟩,⟨Z1309,Z5220,Z1309,Z1309⟩,⟨Z2182,Z6100,Z2182,Z2182⟩,⟨(R u63 Z3270 63),Z6727,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z716,(R Z4819 u90 90),(R Z7404 u88 88),Z716⟩,⟨Z1480,Z5481,Z1480,Z1480⟩,⟨Z2364,(R Z6220 u82 82),Z2364,Z2364⟩,⟨Z3547,Z6835,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R Z7040 u82 82),(R u65 Z115 65)⟩,⟨Z965,(R (R Z4971 u76 76) u90 90),Z7629,Z965⟩,⟨(R u36 Z1834 36),(R Z5739 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2885 u54 54),Z6428,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4198 u90 90),(R Z7142 u99 99),(R u79 Z343 79)⟩,⟨Z1181,(R Z5098 u112 112),Z7799,Z1181⟩,⟨Z2096,Z5984,Z2096,Z2096⟩,⟨Z3124,(R Z6588 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R Z4730 u126 126),(R (R Z7258 u82 82) u99 99),(R u79 Z550 79)⟩,⟨Z1388,(R Z5254 u112 112),Z1388,Z1388⟩,⟨(R (R Z2240 u99 99) u108 108),Z6128,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3355,(R Z6752 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z741 15),Z4857,(R Z7458 u99 99),(R u15 Z741 15)⟩,⟨Z1513,(R Z5508 u126 126),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6258 u99 99),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3595,Z6863,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3927,Z7072,(R (R Z189 u76 76) u100 100)⟩,⟨Z982,(R Z4996 u76 76),(R Z7654 u99 99),Z982⟩,⟨(R u102 Z1952 102),Z5826,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2965,Z6472,Z2965,Z2965⟩⟩,⟨⟨Z386,(R (R Z4406 u90 90) u112 112),(R Z7177 u82 82),Z386⟩,⟨Z1248,(R Z5135 u120 120),Z1248,Z1248⟩,⟨Z2134,Z6026,Z2134,Z2134⟩,⟨(R u63 Z3232 63),Z6630,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4756,(R Z7309 u88 88),(R u15 Z630 15)⟩,⟨Z1405,(R Z5302 u126 126),Z1405,Z1405⟩,⟨(R u44 Z2258 44),Z6158,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3433,Z6778,Z3433,Z3433⟩⟩,⟨⟨Z758,(R Z4894 u112 112),(R Z7506 u88 88),Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5538 u90 90) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6306,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3644,Z6900,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R Z6952 u88 88),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4920 u76 76) u126 126),(R (R Z7535 u88 88) u99 99),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5601,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2664 36),(R Z6364 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4066 u76 76) u90 90),Z7101,(R (R Z271 u22 22) u38 38)⟩,⟨Z1038,(R Z5040 u76 76),Z7714,Z1038⟩,⟨Z1980,(R (R Z5857 u112 112) u120 120),Z1980,Z1980⟩,⟨(R u63 Z3037 63),(R Z6534 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4542 u120 120),(R (R Z7212 u82 82) u88 88),(R u65 Z446 65)⟩,⟨Z1297,(R Z5184 u120 120),Z1297,Z1297⟩,⟨Z2154,(R Z6068 u99 99),Z2154,Z2154⟩,⟨(R u127 Z3258 127),Z6700,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,Z4800,Z7349,Z691⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5440 u120 120),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2344,(R (R Z6198 u82 82) u99 99),Z2344,Z2344⟩,⟨Z3501,Z6811,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R Z7002 u99 99),(R u65 Z62 65)⟩,⟨Z939,(R Z4955 u76 76),Z7577,Z939⟩,⟨(R u36 Z1822 36),(R Z5695 u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2820 63),(R Z6399 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4119 u76 76) u126 126),Z7121,(R u15 Z305 15)⟩,⟨Z1135,Z5058,Z7767,Z1135⟩,⟨Z2038,Z5954,Z2038,Z2038⟩,⟨Z3101,Z6559,Z3101,Z3101⟩⟩,⟨⟨Z485,Z4686,(R (R Z7239 u82 82) u99 99),Z485⟩,⟨Z1341,(R Z5224 u90 90),Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z6106,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3297 127),Z6735,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z720,(R (R Z4825 u90 90) u126 126),Z7413,Z720⟩,⟨Z1495,(R Z5490 u112 112),Z1495,Z1495⟩,⟨(R Z2373 u38 38),(R Z6231 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3559,Z6840,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R (R Z7044 u82 82) u99 99),(R u65 Z128 65)⟩,⟨Z970,(R (R (R Z4975 u76 76) u90 90) u112 112),Z7636,Z970⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z5747 u112 112) u120 120),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2921 49),Z6446,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z4230,Z7151,Z353⟩,⟨Z1190,(R Z5102 u90 90),Z7820,Z1190⟩,⟨Z2108,Z5992,Z2108,Z2108⟩,⟨(R u63 Z3128 63),(R Z6600 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4737 u76 76) u90 90),(R (R Z7264 u82 82) u99 99),(R u79 Z557 79)⟩,⟨Z1393,(R Z5265 u120 120),Z1393,Z1393⟩,⟨(R u44 Z2246 44),(R Z6134 u99 99),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3376,(R Z6757 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z745 79),(R Z4879 u112 112),Z7471,(R u79 Z745 79)⟩,⟨(R u86 Z1528 86),(R Z5515 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2478,Z6267,Z2478,Z2478⟩,⟨Z3613,Z6882,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z3994 u90 90),Z7081,(R (R Z193 u76 76) u100 100)⟩,⟨Z986,(R Z5000 u76 76),Z7660,Z986⟩,⟨(R u102 Z1957 102),(R (R Z5834 u112 112) u126 126),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2978,Z6492,Z2978,Z2978⟩⟩,⟨⟨(R Z400 u88 88),Z4426,(R Z7184 u82 82),(R Z400 u88 88)⟩,⟨Z1274,(R Z5144 u112 112),Z1274,Z1274⟩,⟨(R u44 Z2138 44),(R Z6036 u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3237 63),Z6640,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4763,(R Z7316 u88 88),(R u79 Z646 79)⟩,⟨Z1409,(R (R Z5307 u112 112) u120 120),Z1409,Z1409⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6170 u82 82),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3454,Z6785,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z762 15),(R Z4899 u112 112),(R Z7512 u88 88),(R u15 Z762 15)⟩,⟨Z1628,(R (R Z5562 u90 90) u112 112),Z1628,Z1628⟩,⟨(R u49 Z2544 49),(R Z6316 u99 99),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3665,(R Z6907 u82 82),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31354 ok31354)
