import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s37889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034785) (lf 5460866824533992112136) (lf 57349)) (node (lf 1319055) (lf 927848736896958504) (lf 107764085456946) (lf 1319055)) (node (lf 680003) (lf 6420241649148895789096) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1004410478438940684) (lf 1990851) (lf 1990851))) (node (node (lf 9731907717) (lf 3244331) (lf 846753699786588172) (lf 9731907717)) (node (lf 31338833158153) (lf 927843788759089210) (lf 134155988795496) (lf 31338833158153)) (node (lf 14832722061) (lf 7084369473998944649260) (lf 14832722061) (lf 14832722061)) (node (lf 7315742763) (lf 111063492804644) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898509) (lf 3359063) (lf 7748542319452104507412) (lf 44531361898509)) (node (lf 96218744414351) (lf 1117024662070427760) (lf 8707755018878469062716) (lf 96218744414351)) (node (lf 46734814781461) (lf 7600923349557583544374) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663525096) (lf 14765514844) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118757994446996) (lf 107212852977692) (lf 945863679390810148) (lf 118757994446996)) (node (lf 66524279136297) (lf 9150548910053085855760) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 1080987063388209236) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410180968664) (lf 1004418178778546244) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 1597579) (lf 3187075) (lf 107761266884616) (lf 1597579)) (node (lf 6509830173) (lf 878307491996762156) (lf 14764703800) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 8264925063722461151272) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241477) (lf 1099000914021089292) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3359035) (lf 8560280119092047478796) (lf 11476770955)) (node (lf 32438747488267) (lf 963875884313002048) (lf 9002857882564526833714) (lf 32438747488267)) (node (lf 44535523106831) (lf 8043645201829859950636) (lf 44535523106831) (lf 44535523106831)) (node (lf 1639371844329750628) (lf 134153237332004) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1204243) (lf 3408225) (lf 1098969576328445988) (lf 1204243)) (node (lf 133603213598867) (lf 756683907872915472) (lf 8707854098070271393852) (lf 133603213598867)) (node (lf 48934106587207) (lf 7896071256936496496698) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 882810542271004722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627467) (lf 878301992559493136) (lf 93469628776486) (lf 12550627467)) (node (lf 138001394393259) (lf 6420241642551826022428) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305051) (lf 1004379691844468744) (lf 15101305051) (lf 15101305051)) (node (lf 16846332125) (lf 1004421477447696454) (lf 16846332125) (lf 16846332125)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 8707908112678497615880) (lf 10000343173)) (node (lf 319523) (lf 878307492130979886) (lf 115461874925636) (lf 319523)) (node (lf 15637995657) (lf 7896071247040891846696) (lf 15637995657) (lf 15637995657)) (node (lf 16040911015) (lf 909808494965243924) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321394720907) (lf 3260741) (lf 9932570644) (lf 86321394720907)) (node (lf 8633913991695816810658) (lf 1008919579315667022) (lf 972885277557686328) (lf 8633913991695816810658)) (node (lf 1513271053890756686) (lf 8855401020266358947884) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1941677) (lf 846770194809847850) (lf 1941677) (lf 1941677))) (node (node (lf 1220629) (lf 3342697) (lf 14093533220) (lf 1220629)) (node (lf 4094107685) (lf 6862972500923845558288) (lf 972892974139195472) (lf 4094107685)) (node (lf 8191327264458147414166) (lf 981890277923520576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 107764957872184) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 1116999919636250640) (lf 7969840207837843128358) (lf 86322065875085)) (node (lf 4094009373) (lf 9150368772665060474908) (lf 4094009373) (lf 4094009373)) (node (lf 1827023) (lf 1004411577682149384) (lf 1827023) (lf 1827023)) (node (lf 1153058959399813308) (lf 1004423676739420234) (lf 1153058959399813308) (lf 1153058959399813308)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 93467883945996) (lf 13355835527)) (node (lf 100616656707719) (lf 837769597188259894) (lf 14764703824) (lf 100616656707719)) (node (lf 12175256455500754599946) (lf 8265105207707556298792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712016103) (lf 122606955348004) (lf 16712016103) (lf 16712016103))) (node (node (lf 5301739535) (lf 3440975) (lf 972858889278521364) (lf 5301739535)) (node (lf 103915460059277) (lf 136352529055828) (lf 990910671452045368) (lf 103915460059277)) (node (lf 120410953375891) (lf 8265006131814288850990) (lf 120410953375891) (lf 120410953375891)) (node (lf 8855513644349823500462) (lf 13154902084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1499287) (lf 3252619) (lf 5369167908) (lf 1499287)) (node (lf 30239992635415) (lf 8265006115321614434320) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777879) (lf 1117005965339295822) (lf 1777879) (lf 1777879)) (node (lf 113643749955258445950812216) (lf 1004411581171810364) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939724) (lf 963877533110681628) (lf 127554758180906) (lf 8117414157133615939724)) (node (lf 1564859) (lf 8265069172313467502620) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 1098983321566609416) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 1044950569250971730) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8657838145) (lf 666607514057605128) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 981891932425502760) (lf 118759201898546) (lf 1269903)) (node (lf 1728707) (lf 7600833269868454576168) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1004413776973873164) (lf 7315726437) (lf 7315726437))) (node (node (lf 11342585993) (lf 3457325) (lf 1062926485121597452) (lf 11342585993)) (node (lf 10920940896786378440740) (lf 963877535123947578) (lf 97861904039986) (lf 10920940896786378440740)) (node (lf 15906414733) (lf 8264961094718503436332) (lf 15906414733) (lf 15906414733)) (node (lf 16040960235) (lf 115461539381284) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907356971112272592904) (lf 3178841) (lf 8117513229723985657876) (lf 82209907356971112272592904)) (node (lf 855780147877691534) (lf 7084252365015470014480) (lf 990895278289190972) (lf 855780147877691534)) (node (lf 51133264076821) (lf 9150449851752004452406) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896947) (lf 15570108511) (lf 7986896947) (lf 7986896947))) (node (node (lf 1269787) (lf 13086916643) (lf 129749620490276) (lf 1269787)) (node (lf 66524816023593) (lf 9150593946049359642640) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 8855446079352376918102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266875) (lf 1004423676336767044) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1089541) (lf 3293443) (lf 127552476479496) (lf 1089541)) (node (lf 1319069) (lf 963877534184423468) (lf 107764756545596) (lf 1319069)) (node (lf 14430101703) (lf 819747496795750440) (lf 14430101703) (lf 14430101703)) (node (lf 1099008067021611204) (lf 765693306889125908) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 11476885643) (lf 3506491) (lf 81367618846740) (lf 11476885643)) (node (lf 90068884532266470469812234) (lf 1008911876090232867) (lf 9002983983354093436978) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 927836086876094508) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639371844329701420) (lf 14966636582) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 5570453523) (lf 3514795) (lf 909820588183601188) (lf 5570453523)) (node (lf 1089973376418857106) (lf 9150341744470226436112) (lf 8117513256112264724548) (lf 1089973376418857106)) (node (lf 47834326425623) (lf 927843783457488954) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724918087124272316500) (lf 1004413779524010034) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1286173) (lf 878307490117713936) (lf 103365233573926) (lf 1286173)) (node (lf 9224227824150619963546) (lf 7600833263271384809500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843421) (lf 122604673597448) (lf 1843421) (lf 1843421)) (node (lf 17248985325) (lf 1062958376529264710) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 13221666949) (lf 3440913) (lf 7969660049559096819724) (lf 13221666949)) (node (lf 1400995) (lf 107214061338670) (lf 129755526299716) (lf 1400995)) (node (lf 15638143113) (lf 9150449844055423057960) (lf 15638143113) (lf 15638143113)) (node (lf 9076870068535266164902) (lf 1004418175557320724) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11610988683) (lf 3211591) (lf 9932767252) (lf 11610988683)) (node (lf 1417261) (lf 1117005970372755534) (lf 1044943972181000248) (lf 1417261)) (node (lf 1728595) (lf 9150566939844758159404) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 909820589593149482) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704491029) (lf 3260781) (lf 15838576676) (lf 5704491029)) (node (lf 7852204069) (lf 9150368766067990708240) (lf 9002984000946279481426) (lf 7852204069)) (node (lf 1777753) (lf 8265105220901695832128) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 14965932088) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 783715955829489692) (lf 8707908129171172032550) (lf 121506572230797)) (node (lf 12685107373) (lf 837755298235498524) (lf 12685107373) (lf 12685107373)) (node (lf 53332555735073) (lf 105012487913480) (lf 53332555735073) (lf 53332555735073)) (node (lf 1056887) (lf 1099000918181838922) (lf 1056887) (lf 1056887)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 97865930522636) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 927848737836482614) (lf 118761349382226) (lf 6715398561535624495238)) (node (lf 14698537163) (lf 9150566937645734903848) (lf 14698537163) (lf 14698537163)) (node (lf 16175145189) (lf 105015306240036) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731956875) (lf 3178833) (lf 7748479269057321205780) (lf 9731956875)) (node (lf 103365704237196) (lf 1080981569252753494) (lf 1044956066809086008) (lf 103365704237196)) (node (lf 981902380672499858) (lf 8265069182209072152622) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577380161132323242088) (lf 13288333382) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12282159239) (lf 3449251) (lf 129749620293668) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 7896134284241535614992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950553) (lf 9150548944137946316878) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554793) (lf 1004421476776607804) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270359) (lf 1008913529384468508) (lf 972870983906426922) (lf 270359)) (node (lf 11806208975238779568160) (lf 981870486714220572) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892581) (lf 76972189581324) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 990910671653404760) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1335429) (lf 2105537) (lf 846751500763168776) (lf 1335429)) (node (lf 1564823) (lf 1080971124227833896) (lf 134152364916786) (lf 1564823)) (node (lf 1459221259480481796) (lf 8264916056523206393896) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852630117) (lf 972854491702034444) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3457327) (lf 8560136003903971360780) (lf 1138699)) (node (lf 127554691580040) (lf 1080966176089964602) (lf 1044932977064607794) (lf 127554691580040)) (node (lf 129755929673868) (lf 7600896322462261133356) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943819) (lf 122610042732580) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 3359067) (lf 8117540251321749930004) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 8264843985735028801552) (lf 8117513251714218213436) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 1080963973643927606) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 15839518828) (lf 16846332147) (lf 16846332147))) (node (node (lf 6107127827) (lf 734172510832263184) (lf 1098993765584617508) (lf 6107127827)) (node (lf 67623924949035) (lf 6715371533333206204444) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555816989) (lf 9150593986731289870426) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056411) (lf 1098986074036666436) (lf 2056411) (lf 2056411)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 972852292208754696) (lf 4630585349)) (node (lf 1319057) (lf 1008913530458210348) (lf 115461338054716) (lf 1319057)) (node (lf 14430036103) (lf 9150404808059149271080) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 860285395295158292) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 3440961) (lf 945837291111481364) (lf 1155085)) (node (lf 102815948431499) (lf 1080969474624847936) (lf 103359462211640) (lf 102815948431499)) (node (lf 999912930287337614) (lf 8855364991469339918380) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 15906726061) (lf 972868785353195558) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 3309923) (lf 1044928579017981988) (lf 12013707411)) (node (lf 3825623061) (lf 7084324422609508073488) (lf 8707836088069808390212) (lf 3825623061)) (node (lf 103367511432038389123694614) (lf 1080966172667183162) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 990896933328093234) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569877) (lf 107212048072720) (lf 127554489745446) (lf 51131384569877)) (node (lf 35738222026797) (lf 8264916049926136627228) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 9127583752) (lf 1826911) (lf 1826911)) (node (lf 17248788669) (lf 1099000917913403462) (lf 17248788669) (lf 17248788669)))) (node (node (node (lf 4764803079) (lf 3424531) (lf 9395535884) (lf 4764803079)) (node (lf 1368103) (lf 981891932828155950) (lf 120959567364166) (lf 1368103)) (node (lf 1044953874094915720) (lf 8855364989270316662824) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 66528037642281) (lf 1044916484390510612) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11611021453) (lf 3342663) (lf 127553281785876) (lf 11611021453)) (node (lf 33538124898317) (lf 119859854393428) (lf 1044946171204288568) (lf 33538124898317)) (node (lf 63228026200147) (lf 819750795330633774) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194343) (lf 1062972119015325738) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771907383428) (lf 3375473) (lf 882803388063301668) (lf 85771907383428)) (node (lf 7852236821) (lf 9150404794865009737744) (lf 7852236821) (lf 7852236821)) (node (lf 66526963769429) (lf 8855419045659984740416) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 122610311200824) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 864780749122306076) (lf 103365502009386) (lf 121506840682637)) (node (lf 12953559197) (lf 7600923335263932383260) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095471648) (lf 972852292678778888) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007727) (lf 120959097602128) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9740061023700435124228) (lf 3309861) (lf 9395896332) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 963877534855512118) (lf 120960775323736) (lf 8486322024707295297670)) (node (lf 14698504331) (lf 6715398563727063498796) (lf 14698504331) (lf 14698504331)) (node (lf 16712081641) (lf 105015977410596) (lf 16712081641) (lf 16712081641))) (node (node (lf 11745222795) (lf 3293521) (lf 7748515297854340235284) (lf 11745222795)) (node (lf 1062952877763674252) (lf 1008926176385433690) (lf 1099005860212703288) (lf 1062952877763674252)) (node (lf 51133264076883) (lf 1080959575597416494) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132188991568) (lf 14966931530) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14563860629) (lf 3219847) (lf 909830483788398628) (lf 14563860629)) (node (lf 1107989974220161174) (lf 9150512881256066826256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 67626206978131) (lf 9150593980134220103758) (lf 67626206978131) (lf 67626206978131)) (node (lf 141303956283609) (lf 1062972120223285308) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 221199) (lf 774711505823563816) (lf 8117414162626811232298) (lf 221199)) (node (lf 11806492703664705568800) (lf 8265105201110486532124) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876131) (lf 1004396184787566604) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 1062972122102333528) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1335431) (lf 17248952545) (lf 93467615510536) (lf 1335431)) (node (lf 8191210140627507527822) (lf 783720904101576748) (lf 13556596792) (lf 8191210140627507527822)) (node (lf 1613957) (lf 7084333443002902364200) (lf 1613957) (lf 1613957)) (node (lf 7852564517) (lf 1044912086343999500) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3424565) (lf 8117540246923703418892) (lf 5033517067)) (node (lf 1400875) (lf 105558753935395) (lf 846774591849726002) (lf 1400875)) (node (lf 1695823) (lf 8855274919476792344620) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 127550328922148) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724123619464) (lf 3244381) (lf 9003056024455457079316) (lf 79724123619464)) (node (lf 63225878437907) (lf 6420223621556246741008) (lf 8560262131081817030716) (lf 63225878437907)) (node (lf 102762974726248130400632900) (lf 8265123229802647207990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 105015306289202) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550643867) (lf 774708755769425936) (lf 1098999263142838308) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 7895963154052764991516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12839366271999406669852) (lf 122609103093823) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250203) (lf 1004413780866187334) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 882780299124572168) (lf 2483200005)) (node (lf 15100813457) (lf 819750800632234030) (lf 129754989428796) (lf 15100813457)) (node (lf 15637995717) (lf 8855274917277769089064) (lf 15637995717) (lf 15637995717)) (node (lf 16577798375) (lf 846758100181942292) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 3547567) (lf 7231871355800711905300) (lf 24740957921293)) (node (lf 129205167055019) (lf 963883583041880142) (lf 1044938474622779448) (lf 129205167055019)) (node (lf 62128917192783) (lf 1080958476085788716) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 12819185706) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 3178857) (lf 13153894436) (lf 12013756563)) (node (lf 7852236851) (lf 8043555114444149587984) (lf 9003074065242245660740) (lf 7852236851)) (node (lf 135804250415303) (lf 8265069192104676802624) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896951) (lf 1098983324385181746) (lf 7986896951) (lf 7986896951))) (node (node (lf 85837127663781805736280084) (lf 1008895936393117712) (lf 990883183661088806) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 7084333436405832597532) (lf 33539064438813) (lf 33539064438813)) (node (lf 778319) (lf 882810539452432392) (lf 778319) (lf 778319)) (node (lf 15906611389) (lf 1004418179181199434) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 76971182948364) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 1008913530592428078) (lf 120959835799626) (lf 88859811120682653817520134)) (node (lf 58829979639883) (lf 1008898681950863400) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044840) (lf 1099000914557960212) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11611119757) (lf 3260747) (lf 846758097833099284) (lf 11611119757)) (node (lf 59927477723173) (lf 123158389325908) (lf 972892974139195448) (lf 59927477723173)) (node (lf 102158438020456222141603906) (lf 8264979110216524578862) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 1826872) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838659591) (lf 3506545) (lf 972875381952888868) (lf 5838659591)) (node (lf 11363716799950966112276) (lf 7600923328666862616592) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1549304248956297302) (lf 963883575726997582) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528305946681) (lf 134155384815672) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121508719730829) (lf 85767544397852) (lf 11409162282) (lf 121508719730829)) (node (lf 516155) (lf 8265006121918684200988) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 1044909887320743944) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 909407) (lf 972892974609006674) (lf 909407) (lf 909407)))) (node (node (node (lf 9731907719) (lf 3309863) (lf 127552744914956) (lf 9731907719)) (node (lf 57727112241189) (lf 1080963977066709046) (lf 127558113624156) (lf 57727112241189)) (node (lf 14832722117) (lf 7895990184446622285868) (lf 14832722117) (lf 14832722117)) (node (lf 9150666052579048063144) (lf 107758515421220) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13892968591) (lf 3277139) (lf 9002893894868871446548) (lf 13892968591)) (node (lf 61026049810471) (lf 1080987068958376032) (lf 8117450201319434911804) (lf 61026049810471)) (node (lf 51132995625029) (lf 8855419035764380090414) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153054011731837160) (lf 14093639762) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14563844233) (lf 3473791) (lf 1044938474622779428) (lf 14563844233)) (node (lf 3825655849) (lf 1080943082922999824) (lf 3825655849) (lf 3825655849)) (node (lf 104575551798932480008470554) (lf 1080981565829988436) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284712) (lf 909834883244310596) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 778255) (lf 819747502097350696) (lf 8707836073776157229098) (lf 778255)) (node (lf 1597507) (lf 8855419025868775440412) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1004400582834143244) (lf 1892515) (lf 1892515)) (node (lf 1827007) (lf 1062972122370768988) (lf 1827007) (lf 1827007)))))) (node (node (node (node (node (lf 90117) (lf 8658034753) (lf 630578717038575624) (lf 90117)) (node (lf 1564833) (lf 107213658685480) (lf 108863597101106) (lf 1564833)) (node (lf 1614019) (lf 6715389554328785485864) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 891789698409218060) (lf 1990819) (lf 1990819))) (node (node (lf 11342520453) (lf 3309867) (lf 76971183112204) (lf 11342520453)) (node (lf 57728185999397) (lf 927848738104918074) (lf 134156257230956) (lf 57728185999397)) (node (lf 15906463885) (lf 7600878308063751618604) (lf 15906463885) (lf 15906463885)) (node (lf 8255266891) (lf 111057050353700) (lf 8255266891) (lf 8255266891))) (node (node (lf 44531361898505) (lf 3408215) (lf 945837291111841812) (lf 44531361898505)) (node (lf 131403384971431) (lf 6198808649475800924176) (lf 7969903270327254335548) (lf 131403384971431)) (node (lf 64327135158293) (lf 864791189650931766) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 14764728412) (lf 1990771) (lf 1990771))) (node (node (lf 118757323341960) (lf 107214866432035) (lf 1062957271447273508) (lf 118757323341960)) (node (lf 4362543145) (lf 8265123208911926280208) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675210) (lf 1117015860944044116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 972885278027612228) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 3219847) (lf 9127460872) (lf 1335443)) (node (lf 4362346513) (lf 927836092177694764) (lf 15570108472) (lf 4362346513)) (node (lf 12027664488512300269574) (lf 9150368779262130241576) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443613413) (lf 105013292859412) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3391803) (lf 9003056020057410568204) (lf 13624254603)) (node (lf 58827831894059) (lf 963877535526600768) (lf 8117459203021131530290) (lf 58827831894059)) (node (lf 100948774286038799349235726) (lf 8265006130714777223212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429734148749317144620) (lf 134155384815652) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1543675923) (lf 3440993) (lf 11408850980) (lf 1543675923)) (node (lf 837769598262853778) (lf 7895963147455695224848) (lf 9003056046445689634876) (lf 837769598262853778)) (node (lf 65426915254343) (lf 8043645209526441345082) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 1004410480989077554) (lf 2007157) (lf 2007157))) (node (node (lf 14698111115) (lf 837759150552727568) (lf 8560054953404329705510) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 6715389547731715719196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810651) (lf 666607518017028104) (lf 1810651) (lf 1810651)) (node (lf 16846332093) (lf 990900776048754758) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 13221568645) (lf 3326221) (lf 666609713080860684) (lf 13221568645)) (node (lf 352291) (lf 927837191689322542) (lf 118760409858116) (lf 352291)) (node (lf 15638143173) (lf 8043645199630836695080) (lf 15638143173) (lf 15638143173)) (node (lf 16577781959) (lf 1004413777510744084) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940491) (lf 3293509) (lf 103364025614356) (lf 9731940491)) (node (lf 8633859947400709554314) (lf 1080977171206242382) (lf 990899676335603768) (lf 8633859947400709554314)) (node (lf 1513262256791076880) (lf 9150548925446248644652) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1957999) (lf 882798991828877354) (lf 1957999) (lf 1957999))) (node (node (lf 1946329107) (lf 3178861) (lf 14496235556) (lf 1946329107)) (node (lf 4094107669) (lf 7084333429808762830864) (lf 1062964968028782672) (lf 4094107669)) (node (lf 9076798002144061571222) (lf 1008911876090396736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130743) (lf 122608700391480) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914386186389) (lf 774704900767768604) (lf 882796791798988838) (lf 103914386186389)) (node (lf 106115557187757) (lf 6863008536317934354460) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 909832137216704520) (lf 1843297) (lf 1843297)) (node (lf 1126034063100707004) (lf 1044946171204460618) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 6936741460621285212172) (lf 11208417415)) (node (lf 100617059360903) (lf 864791194952532022) (lf 15570108496) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 8855401018067335692328) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835915945) (lf 1564708) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3154239499) (lf 3457359) (lf 990873288056438804) (lf 3154239499)) (node (lf 130304812884139) (lf 981902379597906006) (lf 1044953867785797688) (lf 130304812884139)) (node (lf 133605092909203) (lf 8855301942174068244526) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974385) (lf 13154115652) (lf 1974385) (lf 1974385))) (node (node (lf 1761431) (lf 3375481) (lf 118753161838628) (lf 1761431)) (node (lf 65424633258023) (lf 8855301925681393827856) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711885015) (lf 8043744299713359953998) (lf 16711885015) (lf 16711885015)) (node (lf 113643491687329514818043960) (lf 1004413780195098684) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8117414155484147122316) (lf 981874339434151964) (lf 129753781469226) (lf 8117414155484147122316)) (node (lf 1564855) (lf 8855364982673246896156) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 1099000913752653832) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 1062964968028889170) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1106053) (lf 2105593) (lf 7748299118475156291592) (lf 1106053)) (node (lf 1564827) (lf 1008898686447255592) (lf 120958225186866) (lf 1564827)) (node (lf 1613893) (lf 774711500521963560) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 122604942393356) (lf 7852597349) (lf 7852597349))) (node (node (lf 1187977) (lf 3359023) (lf 1098955282677432332) (lf 1187977)) (node (lf 128104447402121) (lf 981891933633462330) (lf 945853783786061874) (lf 128104447402121)) (node (lf 15906611341) (lf 8855256905078282829868) (lf 15906611341) (lf 15906611341)) (node (lf 16846266603) (lf 115455096930340) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389081661512728588) (lf 3211609) (lf 8560235087493820203028) (lf 10035389081661512728588)) (node (lf 1071961176664260774) (lf 7600761199080276983824) (lf 1044938474622943292) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 9150512902146787754038) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332403) (lf 15571083368) (lf 8255332403) (lf 8255332403))) (node (node (lf 3959660571) (lf 117660831105059) (lf 134148203872292) (lf 3959660571)) (node (lf 1531963) (lf 9150666003643397701648) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 9150593984532266614870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 1044942872669577284) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 872488965) (lf 3318163) (lf 129751499767816) (lf 872488965)) (node (lf 10805813393) (lf 981879287706239020) (lf 108864268189756) (lf 10805813393)) (node (lf 15503843527) (lf 7896026211044618059816) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 12819005460) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3350935) (lf 846758097832935444) (lf 13624369291)) (node (lf 102816082665643) (lf 1008911880586788928) (lf 882808885621522488) (lf 102816082665643)) (node (lf 113813078204559) (lf 7896134299634698403884) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177963) (lf 1004400584578973734) (lf 16175177963) (lf 16175177963))) (node (node (lf 82814444134824463330082835) (lf 3539297) (lf 93463857414180) (lf 82814444134824463330082835)) (node (lf 8929061901273685835922) (lf 6420241635954756255760) (lf 8560235113882099269700) (lf 8929061901273685835922)) (node (lf 103367511432038939215151174) (lf 8265069188806141919290) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712114419) (lf 122607492530226) (lf 16712114419) (lf 16712114419))) (node (node (lf 51129237069837) (lf 927831143100301328) (lf 11140726822) (lf 51129237069837)) (node (lf 9224227823600260169882) (lf 774704903452196892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304989) (lf 1004393985495842824) (lf 15101304989) (lf 15101304989)) (node (lf 17248985309) (lf 1062958370959122502) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 1105927) (lf 3457297) (lf 8559955859918876213260) (lf 1105927)) (node (lf 1466531) (lf 963865988708352046) (lf 134153572876356) (lf 1466531)) (node (lf 127557845958852) (lf 927833887852838952) (lf 127557845958852) (lf 127557845958852)) (node (lf 1908841) (lf 972858889748545556) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 3227975) (lf 115458653700116) (lf 86321394720901)) (node (lf 33538124898341) (lf 117658683621460) (lf 1062958370958917688) (lf 33538124898341)) (node (lf 50033618231379) (lf 8855446056262632734764) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927759) (lf 105014769614890) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182981046450943836164) (lf 3309933) (lf 16375513124) (lf 10182981046450943836164)) (node (lf 7852204053) (lf 7084369458605781860368) (lf 9003002015344788996178) (lf 7852204053)) (node (lf 53332287348821) (lf 8855401031261475225664) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 115455096930360) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223348365) (lf 878301993364799516) (lf 9003056034351061729318) (lf 88521223348365)) (node (lf 12685107357) (lf 7896044218846057807900) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095537232) (lf 122604673957896) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056879) (lf 115461539381328) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1122313) (lf 3178789) (lf 9395699724) (lf 1122313)) (node (lf 8486322024707362447522) (lf 100066497560630) (lf 120960372670546) (lf 8486322024707362447522)) (node (lf 15772278987) (lf 8855446054063609479208) (lf 15772278987) (lf 15772278987)) (node (lf 16712016101) (lf 122607492284452) (lf 16712016101) (lf 16712016101))) (node (node (lf 9731956871) (lf 3211601) (lf 7969840197942238478356) (lf 9731956871)) (node (lf 129754989961386) (lf 1080981571400237142) (lf 1062970465587003448) (lf 129754989961386)) (node (lf 1089988771729391762) (lf 963865983540953134) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577312605488510992464) (lf 14966898758) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429642887) (lf 3506553) (lf 134148203675684) (lf 14429642887)) (node (lf 135801968418983) (lf 8043708236831480463376) (lf 135801968418983) (lf 135801968418983)) (node (lf 2040025) (lf 8265123242996786741326) (lf 2040025) (lf 2040025)) (node (lf 136905775554777) (lf 990895278490615868) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270351) (lf 1080953531236483100) (lf 1062942977796014122) (lf 270351)) (node (lf 11806492703664705601592) (lf 1008892084881096732) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 122604942032908) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 1004423677678944344) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1597573) (lf 17249018097) (lf 1062924286098178056) (lf 1597573)) (node (lf 1826967) (lf 1116985074618007587) (lf 12616958008) (lf 1826967)) (node (lf 11953940565910645915652) (lf 8855211866882985787432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 1004421473555382284) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3506479) (lf 8707709956493916209164) (lf 2885787659)) (node (lf 127554691580040) (lf 1116994973108994106) (lf 1062947375842525234) (lf 127554691580040)) (node (lf 129757137682572) (lf 837764094328520748) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943787) (lf 120959097602084) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417976457) (lf 3391835) (lf 8707836061681529323540) (lf 88520417976457)) (node (lf 1466419) (lf 8855139796094808195088) (lf 8560235109484052758588) (lf 1466419)) (node (lf 51132995510293) (lf 1116992771199762486) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 16376127604) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107389979) (lf 878287698908119056) (lf 1044953867785797668) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 6862945485923151052828) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398294557) (lf 9150666044325327929434) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056379) (lf 1099000917779185732) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 990866690986672136) (lf 1409392645)) (node (lf 1581217) (lf 1080958479508570156) (lf 118759872987196) (lf 1581217)) (node (lf 127008023109831) (lf 7084387486198430908456) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 105013293023252) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944059559947) (lf 3473729) (lf 972858889278357524) (lf 15944059559947)) (node (lf 129205167038635) (lf 1080971125838446656) (lf 945859281344233528) (lf 129205167038635)) (node (lf 1071978770998050958) (lf 963864884029325356) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175177957) (lf 1004423674323501094) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 3342691) (lf 11945787428) (lf 14161191059)) (node (lf 7852204083) (lf 7600833256674315042832) (lf 9002983993249698086980) (lf 7852204083)) (node (lf 119311441748167) (lf 9150593969139103825978) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 1004423675128807474) (lf 8121147495) (lf 8121147495))) (node (node (lf 51131384569869) (lf 963877532305375248) (lf 129753513033766) (lf 51131384569869)) (node (lf 35738222026781) (lf 8855211860285916020764) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 14966390792) (lf 794719) (lf 794719)) (node (lf 16443613405) (lf 111063492853834) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 2617434119) (lf 3490067) (lf 801717702841630732) (lf 2617434119)) (node (lf 30239724216359) (lf 1008901980485435427) (lf 129755660517446) (lf 30239724216359)) (node (lf 127557845958792) (lf 9150512894450206359592) (lf 127557845958792) (lf 127557845958792)) (node (lf 13282196226605860044900) (lf 1062954525352886292) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95118293049477) (lf 3162443) (lf 129752305074196) (lf 95118293049477)) (node (lf 59927477723179) (lf 123151745450019) (lf 1098989367538040888) (lf 59927477723179)) (node (lf 63228026216531) (lf 7084387489496965791790) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194319) (lf 1099000916034355242) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 3441009) (lf 891810587452260388) (lf 1237015)) (node (lf 7852040213) (lf 7084387473004291375120) (lf 7852040213) (lf 7852040213)) (node (lf 12691900407449987498068) (lf 8855446067257749012544) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528440295481) (lf 127550328922168) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 103914386137229) (lf 878307490923020316) (lf 107763548586026) (lf 103914386137229)) (node (lf 12684992669) (lf 864776895999770652) (lf 12684992669) (lf 12684992669)) (node (lf 106390194929471083827036192) (lf 1004421473286946824) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007711) (lf 122610311200848) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1188972292462395396) (lf 3326245) (lf 115458116829196) (lf 1188972292462395396)) (node (lf 1384489) (lf 981891933365026870) (lf 127557845188696) (lf 1384489)) (node (lf 129207314800843) (lf 6862972516317008347180) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803241) (lf 103360468844580) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13892706443) (lf 3342673) (lf 8117450179329202356244) (lf 13892706443)) (node (lf 129754989961356) (lf 1080983770423492698) (lf 7305793462074738245692) (lf 129754989961356)) (node (lf 48933972369477) (lf 1116988373153251374) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107241) (lf 1564752) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14563860617) (lf 3416479) (lf 103359462211620) (lf 14563860617)) (node (lf 1107989974220062870) (lf 963849490866536464) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398278171) (lf 9150666037728258162766) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905641238745) (lf 1099000917242314812) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 778267) (lf 774711499381112872) (lf 8707709972986590625834) (lf 778267)) (node (lf 106115624304800) (lf 8855401011470265925660) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925351) (lf 12818939916) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 1099000919121363032) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1597575) (lf 17248952513) (lf 97865662087176) (lf 1597575)) (node (lf 1318945) (lf 819749701120606252) (lf 655416) (lf 1318945)) (node (lf 1630279) (lf 7600842277067709333544) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1062954524816015372) (lf 6778560549) (lf 6778560549))) (node (node (lf 80396297311661228071944203) (lf 3424567) (lf 8560262104693537964044) (lf 80396297311661228071944203)) (node (lf 32438747504683) (lf 105564055699520) (lf 7748479285549995622450) (lf 32438747504683)) (node (lf 44535523139655) (lf 7600923344060025405484) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224444023324234301610) (lf 129755190755364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87970662170764) (lf 3277149) (lf 765703198936973348) (lf 87970662170764)) (node (lf 102816619585683) (lf 6715371526736136437776) (lf 8707836083671761879100) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 9150593966940080570422) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315731) (lf 122607492333618) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698127515) (lf 783715955024183312) (lf 1062977062656868388) (lf 14698127515)) (node (lf 103916399648939) (lf 8264898035527627112476) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567303803656110108) (lf 127556167467103) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16846250171) (lf 108864469598278) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630683653) (lf 3440907) (lf 945830694042075144) (lf 4630683653)) (node (lf 15101075617) (lf 878301994572759086) (lf 134153036005436) (lf 15101075617)) (node (lf 13356277897) (lf 9150422822457658785832) (lf 13356277897) (lf 13356277897)) (node (lf 15638257863) (lf 1004406080929234964) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887580933094851559428) (lf 3178821) (lf 7969741118750436147220) (lf 9887580933094851559428)) (node (lf 129204361715851) (lf 981897979403911246) (lf 1062952873400696888) (lf 129204361715851)) (node (lf 53331750412305) (lf 1116987273641623596) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175177901) (lf 11409285162) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 3211625) (lf 13288128548) (lf 14161240211)) (node (lf 3422855189) (lf 8264916043329066860560) (lf 8117513257211776352326) (lf 3422855189)) (node (lf 118211661586583) (lf 8855365002464456196160) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 1099000916571226162) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280076) (lf 1008913528579162128) (lf 1062940778772758566) (lf 85837127663781805736280076)) (node (lf 4362575917) (lf 783712102706954268) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 882780300131205128) (lf 1843423) (lf 1843423)) (node (lf 1153058959936815324) (lf 972888576562495562) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 972854491231846412) (lf 11208302727)) (node (lf 100617059377319) (lf 1080959579020197934) (lf 129755928952906) (lf 100617059377319)) (node (lf 50033081278475) (lf 1080956277062533160) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282196226605860028456) (lf 122606686879780) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 6346382602072256233604) (lf 3293515) (lf 882786895388934164) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 131952334995540) (lf 990907372917112888) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 8855274920576303972398) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911055) (lf 12819333180) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838921751) (lf 3539313) (lf 990889780730806308) (lf 5838921751)) (node (lf 11363716799950965997588) (lf 864770298930003984) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 15101272279) (lf 981897974504915022) (lf 15101272279) (lf 15101272279)) (node (lf 66527500640313) (lf 882810542942093372) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6936696433977169445004) (lf 89620667334684) (lf 115460130095146) (lf 6936696433977169445004)) (node (lf 516151) (lf 8855301932278463594524) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 1062954524547579912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 1004421478253002834) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11342520455) (lf 3326247) (lf 129751768203276) (lf 11342520455)) (node (lf 31338833174537) (lf 1116992774085738550) (lf 129757136912476) (lf 31338833174537)) (node (lf 15906463941) (lf 8043564137036567134252) (lf 15906463941) (lf 15906463941)) (node (lf 1925227) (lf 122608700391460) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3391829) (lf 7748524305053594992660) (lf 7600842263877932630150)) (node (lf 11142328850567594852390) (lf 1117015863829921888) (lf 8707746011679214305340) (lf 11142328850567594852390)) (node (lf 64327672045651) (lf 8855446057362144362542) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507124990184) (lf 14966997074) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14563942537) (lf 3506559) (lf 1062952873400696868) (lf 14563942537)) (node (lf 8120639543) (lf 1116971880478834704) (lf 8120639543) (lf 8120639543)) (node (lf 104576584825608357357961242) (lf 1008926169741606996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284696) (lf 1004413780731969604) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86441664369572614215221262) (lf 864783498371137576) (lf 9002983978956046925866) (lf 86441664369572614215221262)) (node (lf 565315) (lf 8855446047466539712540) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 122604942196748) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 1099000919389798492) (lf 9445859000902036996286) (lf 9445859000902036996286)))))) (node (node (node (node (node (lf 548869) (lf 8657969249) (lf 6272523563778688778248) (lf 548869)) (node (lf 1826977) (lf 963862690173468712) (lf 11946033202) (lf 1826977)) (node (lf 1630403) (lf 6862963506918730334248) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1004411577950584844) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1122437) (lf 3375405) (lf 972854491232010252) (lf 1122437)) (node (lf 57727112224777) (lf 102265520816186) (lf 846774590507515954) (lf 57727112224777)) (node (lf 15906611397) (lf 819749695819005996) (lf 15906611397) (lf 15906611397)) (node (lf 8255266859) (lf 122609103093796) (lf 8255266859) (lf 8255266859))) (node (node (lf 44531361882121) (lf 3424599) (lf 1098959680724140052) (lf 44531361882121)) (node (lf 131403384971407) (lf 6346382602065745772560) (lf 8707773033276978577468) (lf 131403384971407)) (node (lf 51133264076869) (lf 8265006136212335362102) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679251) (lf 14967079004) (lf 7852679251) (lf 7852679251))) (node (node (lf 118757994446984) (lf 107215269134371) (lf 1098986069003108388) (lf 118757994446984)) (node (lf 8120705081) (lf 9150566924451595370512) (lf 8120705081) (lf 8120705081)) (node (lf 8191345281055680184474) (lf 1117024657037197396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332443) (lf 1004421477313478724) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1597587) (lf 3227907) (lf 118756383326216) (lf 1597587)) (node (lf 6509830161) (lf 107213927120940) (lf 15838576696) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 7084369471799921393704) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 81370236092436) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3440955) (lf 9932406804) (lf 11476787339)) (node (lf 90068884532267570048622626) (lf 981890282822516800) (lf 1098976173398556722) (lf 90068884532267570048622626)) (node (lf 100949364644900102929465358) (lf 8855301941074556616748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639371844329750572) (lf 12819152934) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 5570207763) (lf 3473761) (lf 93462246801444) (lf 5570207763)) (node (lf 1089973376620322978) (lf 8264898028930557345808) (lf 9003074060844199149628) (lf 1089973376620322978)) (node (lf 48934106488855) (lf 8265006138411358617658) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306045013) (lf 891817741525762098) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14698373275) (lf 878304191582781456) (lf 97867675353126) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 6862963500321660567580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 105012487553032) (lf 14832853149) (lf 14832853149)) (node (lf 16846266557) (lf 1004423676470984774) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 81373255860236) (lf 10000375941)) (node (lf 417827) (lf 927848737299611694) (lf 120959433146436) (lf 417827)) (node (lf 14564237449) (lf 8265006128515753967656) (lf 14564237449) (lf 14564237449)) (node (lf 16577781927) (lf 105013293219860) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3342661) (lf 107762072190996) (lf 95118293049483)) (node (lf 8633913990596238000266) (lf 1080977173353726030) (lf 1098986069003108408) (lf 8633913990596238000266)) (node (lf 1513271052884099088) (lf 8265123224305089069100) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584211047) (lf 1004410480452206634) (lf 7584211047) (lf 7584211047))) (node (node (lf 5704425491) (lf 3195245) (lf 14764703780) (lf 5704425491)) (node (lf 7852236857) (lf 783705505637187600) (lf 8117540285406610391122) (lf 7852236857)) (node (lf 9076798002144061472918) (lf 1080969471202066496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 122608834625592) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572230805) (lf 774708756574732316) (lf 7969876236634862157862) (lf 121506572230805)) (node (lf 12953559227) (lf 819740899725983772) (lf 12953559227) (lf 12953559227)) (node (lf 53332555800657) (lf 909801897895477256) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153055660864929980) (lf 1062960569982378058) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 765688907835981836) (lf 13355901063)) (node (lf 127005875364007) (lf 878307492667850806) (lf 15838576720) (lf 127005875364007)) (node (lf 12175328519691862294538) (lf 9150548923247225389096) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15638257833) (lf 778276) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154239495) (lf 3490127) (lf 1098959680723943444) (lf 3154239495)) (node (lf 130303739125901) (lf 1008923975214694486) (lf 1062968266563715128) (lf 130303739125901)) (node (lf 133605361344659) (lf 9150449847353957941294) (lf 133605361344659) (lf 133605361344659)) (node (lf 62129722695761) (lf 14966882372) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159251) (lf 3408249) (lf 120952453529636) (lf 12282159251)) (node (lf 65424633159703) (lf 9150449830861283524624) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950553) (lf 8265105228598277226574) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445145505848) (lf 122608163618876) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615890572) (lf 981891931620196380) (lf 134151828045866) (lf 8117414157133615890572)) (node (lf 1564847) (lf 9150512887853136592924) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 666609717040283660) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 1062972121699680338) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1138821) (lf 2105585) (lf 765686706262540296) (lf 1138821)) (node (lf 1826971) (lf 1008913530189774888) (lf 127555295051826) (lf 1826971)) (node (lf 1459221260487139394) (lf 7895981175048344272936) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047258181) (lf 945832893937762316) (lf 7047258181) (lf 7047258181))) (node (node (lf 11342585993) (lf 3408175) (lf 846753701128798220) (lf 11342585993)) (node (lf 11342758024) (lf 1008908582051905594) (lf 972875381952938034) (lf 11342758024)) (node (lf 129757137682628) (lf 9150404810258172526636) (lf 129757137682628) (lf 129757137682628)) (node (lf 15906726091) (lf 122609640030244) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389081661512728584) (lf 3227993) (lf 8707809040083765051412) (lf 10035389081661512728584)) (node (lf 1071961176664260750) (lf 702640712344371216) (lf 1062952873400860732) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 981884780365381686) (lf 48933972254741) (lf 48933972254741)) (node (lf 7718199347) (lf 15839256684) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107144219) (lf 119859854393379) (lf 972892974139195428) (lf 6107144219)) (node (lf 33539064487979) (lf 6346436651858344083484) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 9150666042126304673878) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 1062957271447494724) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 134149546344456) (lf 1409359877)) (node (lf 12953329821) (lf 981891932693938220) (lf 111063291478076) (lf 12953329821)) (node (lf 13893165191) (lf 8043600163634562908200) (lf 13893165191) (lf 13893165191)) (node (lf 7047274567) (lf 9932890132) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3375425) (lf 882786895388770324) (lf 13624500363)) (node (lf 96218878664843) (lf 1008911876090257472) (lf 891816085010481208) (lf 96218878664843)) (node (lf 131405532717199) (lf 8043708252224643252268) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 122606687027238) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 3162467) (lf 945849385739436068) (lf 10134659219)) (node (lf 4094107699) (lf 6715389541134645952528) (lf 8707809066472044118084) (lf 4094107699)) (node (lf 103367511432038939215151126) (lf 981886979388637242) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 945860937054306354) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537050976269) (lf 927848735286345744) (lf 118758396592166) (lf 33537050976269)) (node (lf 1548349) (lf 7895981168451274506268) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 860280996443275272) (lf 15101304989) (lf 15101304989)) (node (lf 17248985277) (lf 1062972120894373958) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 1543577607) (lf 3490065) (lf 9002677717688710758412) (lf 1543577607)) (node (lf 3020234789) (lf 963877534318641198) (lf 13288210502) (lf 3020234789)) (node (lf 118760544960648) (lf 7896134297435675148328) (lf 118760544960648) (lf 118760544960648)) (node (lf 66528037642343) (lf 1004421474092253204) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293082253) (lf 3260743) (lf 118757188632596) (lf 95118293082253)) (node (lf 24741897609229) (lf 117660831105108) (lf 1098987168514752568) (lf 24741897609229)) (node (lf 63227757764691) (lf 9150593961442522431532) (lf 63227757764691) (lf 63227757764691)) (node (lf 7449731119) (lf 1004418177033715754) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312403) (lf 3342701) (lf 97860293378084) (lf 10537312403)) (node (lf 4093943829) (lf 819734302656217104) (lf 9003056058540317540434) (lf 4093943829)) (node (lf 66526426882133) (lf 9150548936441364922432) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 122609640030264) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914654638229) (lf 837759151358033948) (lf 97867943788586) (lf 103914654638229)) (node (lf 106115557073053) (lf 8043618171436002656284) (lf 106115557073053) (lf 106115557073053)) (node (lf 106389051217826615441096736) (lf 945830694914506760) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056863) (lf 122609640030288) (lf 1056863) (lf 1056863)))) (node (node (node (lf 22541129293831) (lf 3195173) (lf 103363488743436) (lf 22541129293831)) (node (lf 8486285992611741450374) (lf 107214598209590) (lf 127557442535506) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 9150593959243499175976) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 12818251812) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745239183) (lf 3244369) (lf 9002857866071852417044) (lf 11745239183)) (node (lf 129753983303820) (lf 1117010368419266646) (lf 1098999263142838328) (lf 129753983303820)) (node (lf 1089990970752647314) (lf 981880382318870574) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13577380161132323242064) (lf 13557555274) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14429905047) (lf 3539321) (lf 882808885621522468) (lf 14429905047)) (node (lf 855784546461073558) (lf 8265069165716397735952) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1794139) (lf 8855419053356566134862) (lf 1794139) (lf 1794139)) (node (lf 136905775456473) (lf 1004423675799896124) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 778273) (lf 1116999920441557020) (lf 7453331375972059414570) (lf 778273)) (node (lf 96718788228421268288241696) (lf 1080949679992766492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 1004393985764278284) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 1044953867785855064) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1138823) (lf 17249018081) (lf 91268592222216) (lf 1138823)) (node (lf 1564815) (lf 1116985077504344104) (lf 13153894456) (lf 1564815)) (node (lf 11953940565910645915652) (lf 9150359772062875484200) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 990868890211549196) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3522863) (lf 1062926485121794060) (lf 5033271307)) (node (lf 127554691580040) (lf 927847087293972544) (lf 1098976173398360114) (lf 127554691580040)) (node (lf 1062970471896088716) (lf 8043618180232095678508) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846250187) (lf 120952655151140) (lf 16846250187) (lf 16846250187))) (node (node (lf 720655664502898824) (lf 3490139) (lf 9003001981259928535060) (lf 720655664502898824)) (node (lf 3959873587) (lf 9150287701274697891856) (lf 8707809062073997606972) (lf 3959873587)) (node (lf 64327672045589) (lf 8265105215404137693238) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 16375513183) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537361555) (lf 756694357259911184) (lf 1062968266563715108) (lf 10537361555)) (node (lf 94905178124558541550665770) (lf 7084306414808068325404) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767837) (lf 9150666047623862812768) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315739) (lf 909835989198389318) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 1098953083654176776) (lf 2483134469)) (node (lf 1843361) (lf 1116987276527599660) (lf 120958896275516) (lf 1843361)) (node (lf 8486466157489704943750) (lf 837761895305265192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118569510) (lf 81370236256276) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 15944059559941) (lf 3506497) (lf 990873288056274964) (lf 15944059559941)) (node (lf 129204227498123) (lf 1116999922857476160) (lf 972880879511109688) (lf 129204227498123)) (node (lf 1071978770998018190) (lf 981879282807242796) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177957) (lf 1062972118746890278) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 3424615) (lf 458788) (lf 12013723795)) (node (lf 4094058533) (lf 774698306382430224) (lf 9003002007648207601732) (lf 4094058533)) (node (lf 135804250415315) (lf 9150666026733141884986) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 1044940128856637490) (lf 8121147479) (lf 8121147479))) (node (node (lf 85835946946058649289785356) (lf 981874338628845584) (lf 134151559610406) (lf 85835946946058649289785356)) (node (lf 4094124077) (lf 9150359765465805717532) (lf 4094124077) (lf 4094124077)) (node (lf 778331) (lf 860285394489851912) (lf 778331) (lf 778331)) (node (lf 16443613373) (lf 122609103142986) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 76969572335628) (lf 4765048839)) (node (lf 30239724199943) (lf 1008901984982138926) (lf 134153707094086) (lf 30239724199943)) (node (lf 127557845942408) (lf 963862685006069800) (lf 127557845942408) (lf 127557845942408)) (node (lf 13282160193960349040680) (lf 1062930883168428052) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10537246853) (lf 3195211) (lf 134150351650836) (lf 10537246853)) (node (lf 59926403964941) (lf 123156241842260) (lf 120952453726264) (lf 59926403964941)) (node (lf 50033618214931) (lf 837765193840148526) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194287) (lf 12819251250) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691175955) (lf 3457393) (lf 97861903990820) (lf 3691175955)) (node (lf 11363464596172407341076) (lf 837748701165731856) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1549291054346977364) (lf 9150593972437638709312) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 66528306077785) (lf 129757338239032) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506572181645) (lf 927831143905607708) (lf 108863060230186) (lf 121506572181645)) (node (lf 864795044787617948) (lf 7896071240443822080028) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1153045214564942040) (lf 990866691188293640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 974959) (lf 129757338239056) (lf 974959) (lf 974959)))) (node (node (node (lf 1188972292932182020) (lf 3162407) (lf 118756651761676) (lf 1188972292932182020)) (node (lf 31338833174565) (lf 1008906383028650038) (lf 129756868477016) (lf 31338833174565)) (node (lf 129207314768011) (lf 7084333445201925619756) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175145129) (lf 122608163455012) (lf 16175145129) (lf 16175145129))) (node (node (lf 11745222791) (lf 3162451) (lf 8560172037099036901396) (lf 11745222791)) (node (lf 1433647) (lf 1117012567442522202) (lf 7748515319844572790844) (lf 1433647)) (node (lf 64327403610195) (lf 8265105211006091182126) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303419347177) (lf 778320) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10805747849) (lf 3359103) (lf 972880879511109668) (lf 10805747849)) (node (lf 9076653868811560468630) (lf 981863889644453904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 981902372551442516) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956185305) (lf 891820491177246788) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 188431) (lf 783718705078321192) (lf 1062942977796210730) (lf 188431)) (node (lf 1153027620231151776) (lf 9150548916650155622428) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990887) (lf 9396019212) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 1044956066809110620) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204363) (lf 17248821441) (lf 9127264264) (lf 1204363)) (node (lf 2214830097) (lf 837764099630121004) (lf 14093533240) (lf 2214830097)) (node (lf 56630687948871) (lf 783718699776720936) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906709733) (lf 1062926485121916940) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3506487) (lf 8707836057283482812428) (lf 9597722763)) (node (lf 25841543503883) (lf 105558753960000) (lf 7969840214434912895026) (lf 25841543503883)) (node (lf 44535523139599) (lf 864785692092792876) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941613) (lf 129749620613156) (lf 1941613) (lf 1941613))) (node (node (lf 87970662170760) (lf 3318163) (lf 11140382756) (lf 87970662170760)) (node (lf 133603213631667) (lf 7084306408210998558736) (lf 9002983988851651575868) (lf 133603213631667)) (node (lf 102762974726248130400518164) (lf 9150666024534118629430) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315699) (lf 860290894866645042) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627475) (lf 878297594512916496) (lf 1099005860212703268) (lf 12550627475)) (node (lf 103916399648923) (lf 8855193845887406506012) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567305453124878364) (lf 129755190755423) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 16846119099) (lf 1004418178912763974) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630814725) (lf 3178765) (lf 1062924286098538504) (lf 4630814725)) (node (lf 1335331) (lf 837765199141748782) (lf 108864805060676) (lf 1335331)) (node (lf 15638143175) (lf 7600923341861002149928) (lf 15638143175) (lf 15638143175)) (node (lf 15638257831) (lf 1004410478975811604) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652990688889487364) (lf 3195205) (lf 93468420816916) (lf 9887652990688889487364)) (node (lf 129205167022219) (lf 981897981551394894) (lf 1098981670956531768) (lf 129205167022219)) (node (lf 62127843434513) (lf 8043744281021662281772) (lf 62127843434513) (lf 62127843434513)) (node (lf 1941733) (lf 14966669354) (lf 1941733) (lf 1941733))) (node (node (lf 14161436819) (lf 3228009) (lf 13556596772) (lf 14161436819)) (node (lf 7852154917) (lf 8855211853688846254096) (lf 8117513259410799607882) (lf 7852154917)) (node (lf 135804116164759) (lf 9150512907644345892928) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130803) (lf 105015977410616) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663780156267462668) (lf 1080953530431176720) (lf 1098969576328593446) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 8264925057125391384604) (lf 4362575901) (lf 4362575901)) (node (lf 1827035) (lf 891817738707189768) (lf 1827035) (lf 1827035)) (node (lf 1153058959936815292) (lf 1004421477716131914) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 1044912086343516172) (lf 13355786375)) (node (lf 96218610196615) (lf 1116988376039227438) (lf 14093533264) (lf 96218610196615)) (node (lf 58829174300683) (lf 1116985074618368040) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803303) (lf 105014769303588) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3342667) (lf 81369229623316) (lf 1171471)) (node (lf 59927477723149) (lf 131954482479188) (lf 1062964968028782648) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 9150422825756193669166) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911023) (lf 12617244732) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237139) (lf 3277173) (lf 1098976173398310948) (lf 1237139)) (node (lf 1499191) (lf 7896071233846752313360) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1008919572671791182) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445950943320) (lf 882808887433527356) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8117288054694580748428) (lf 85767544659996) (lf 118758665027626) (lf 8117288054694580748428)) (node (lf 516143) (lf 927827290783072284) (lf 516143) (lf 516143)) (node (lf 1153045214564909216) (lf 1062924286098661384) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105595) (lf 990907373118521426) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1122439) (lf 3424553) (lf 134149814779916) (lf 1122439)) (node (lf 57728185999399) (lf 864793393975787578) (lf 134155183489116) (lf 57728185999399)) (node (lf 13624713357) (lf 8264925065921484406828) (lf 13624713357) (lf 13624713357)) (node (lf 8255283307) (lf 108858027065380) (lf 8255283307) (lf 8255283307))) (node (node (lf 1187857) (lf 3424597) (lf 8117459186528457113620) (lf 1187857)) (node (lf 11142328850567594852366) (lf 1117015865977405536) (lf 891816085681651772) (lf 11142328850567594852366)) (node (lf 51132995624981) (lf 9150593962542034059310) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753663541484) (lf 14497079384) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970997764232) (lf 3539327) (lf 1098981670956531748) (lf 87970997764232)) (node (lf 35737953558569) (lf 8265105194513416765456) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 1080983764853276756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1121531563521933528) (lf 122608700489796) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1319067) (lf 878307491728326696) (lf 11945836594) (lf 1319067)) (node (lf 581699) (lf 9150593952646429409308) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1004406080392364044) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 1062977062656868447) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90119) (lf 8657969217) (lf 76974940848136) (lf 90119)) (node (lf 1269911) (lf 963877533915988008) (lf 115460666966066) (lf 1269911)) (node (lf 1663171) (lf 7084324435803647606824) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 909804096918732812) (lf 1876069) (lf 1876069))) (node (node (lf 11342520453) (lf 3391789) (lf 1044912086343680012) (lf 11342520453)) (node (lf 57728185999369) (lf 107214866645050) (lf 891810587452309554) (lf 57728185999369)) (node (lf 14832672909) (lf 8043600165833586163756) (lf 14832672909) (lf 14832672909)) (node (lf 7181262891) (lf 14965932068) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035172900632860393480) (lf 3490135) (lf 7969939277134040809492) (lf 10035172900632860393480)) (node (lf 131403384938639) (lf 6420169578360718196752) (lf 972880879511273532) (lf 131403384938639)) (node (lf 64327672078421) (lf 8855301946572114755638) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679219) (lf 15570821224) (lf 7852679219) (lf 7852679219))) (node (node (lf 118757994430600) (lf 105564055560256) (lf 990900775847247908) (lf 118757994430600)) (node (lf 8120639529) (lf 8855446040869469945872) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 8265123247394833252438) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 990899676537126980) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 120955406614536) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 963864889196724268) (lf 16375513144) (lf 6510092321)) (node (lf 12027736550504384708614) (lf 7600878305864728363048) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 122605478903828) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3473723) (lf 801722100888141844) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 981891934036115520) (lf 8117513246216660074546) (lf 90068884478223274941366282)) (node (lf 100949364644900102929432590) (lf 9150449846254446313516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639370194860933164) (lf 11140849702) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 3422740499) (lf 3490145) (lf 846770192460890148) (lf 3422740499)) (node (lf 1089971177395601554) (lf 8855193839290336739344) (lf 945863679390908484) (lf 1089971177395601554)) (node (lf 65426781003847) (lf 8855301948771138011194) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121131093) (lf 1004411580500721714) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618171440365453450) (lf 864780748316999696) (lf 11140530214) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 7084324429206577840156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 74773166325768) (lf 14832853149) (lf 14832853149)) (node (lf 16846135485) (lf 1044943972181205062) (lf 16846135485) (lf 16846135485)))) (node (node (node (lf 13221601413) (lf 3408145) (lf 6567707499954620760076) (lf 13221601413)) (node (lf 1368227) (lf 95668451049518) (lf 127556503011396) (lf 1368227)) (node (lf 15637979273) (lf 8855301938875533361192) (lf 15637979273) (lf 15637979273)) (node (lf 15503777959) (lf 122605479264276) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246859) (lf 3162439) (lf 111060607123476) (lf 10537246859)) (node (lf 8633913991695749628042) (lf 1117005968225271886) (lf 990900775847247928) (lf 8633913991695749628042)) (node (lf 1513271053890756624) (lf 8855419034664868462636) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584211023) (lf 891817740988891178) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946329093) (lf 3244397) (lf 15570108452) (lf 1946329093)) (node (lf 3825508373) (lf 8264925050528321617936) (lf 8707836095766389784658) (lf 3825508373)) (node (lf 9076798001593970114710) (lf 1116998268757901376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 122609103093816) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914386186381) (lf 774704902311346204) (lf 1062940778772955174) (lf 103914386186381)) (node (lf 103916399599773) (lf 7084387479601361141788) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313297) (lf 1004413776705437704) (lf 70925010313297) (lf 70925010313297)) (node (lf 1056891) (lf 1062972121162809418) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 7969759128750899150860) (lf 13356032135)) (node (lf 127005338427527) (lf 927841589735833654) (lf 16375513168) (lf 127005338427527)) (node (lf 99740291233317385788735498) (lf 8265123222106065813544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803301) (lf 1826852) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301985295) (lf 3539279) (lf 846758099175309332) (lf 5301985295)) (node (lf 130304812884109) (lf 1008923977362178134) (lf 1098997064119550008) (lf 130304812884109)) (node (lf 1089990970954113218) (lf 927837186387722286) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 70926084153425) (lf 13289119814) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14429642899) (lf 3424633) (lf 127550328602660) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 927820693713305616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843417) (lf 8855401038958056620110) (lf 1843417) (lf 1843417)) (node (lf 113643749955257345633878072) (lf 1004418178241675324) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270363) (lf 1008895937198424092) (lf 846770192461004842) (lf 270363)) (node (lf 1581121) (lf 963856087936303132) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 105012755988492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 1099000918718709842) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204357) (lf 2105569) (lf 9127100424) (lf 1204357)) (node (lf 1237135) (lf 1080956280485314600) (lf 129754318340146) (lf 1237135)) (node (lf 1459212463387459588) (lf 8043555127638289121320) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047258149) (lf 1004418175020449804) (lf 7047258149) (lf 7047258149))) (node (node (lf 1384585) (lf 3440943) (lf 7969840193544191967244) (lf 1384585)) (node (lf 15570641062) (lf 1008913531397734458) (lf 990889780730855474) (lf 15570641062)) (node (lf 120959836651660) (lf 7084387488397454164012) (lf 120959836651660) (lf 120959836651660)) (node (lf 15906726059) (lf 118753631862820) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389081661512712200) (lf 3277145) (lf 9002956945263654748180) (lf 10035389081661512712200)) (node (lf 1071961176664227982) (lf 8043483056850111528976) (lf 7969939299124273365052) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 1008906378532257846) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 15838576735) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959644179) (lf 123158389325859) (lf 990907372917112868) (lf 3959644179)) (node (lf 32439015923739) (lf 6420223628153316507676) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 8855446081551400173658) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056427) (lf 1062972120760156228) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 846751500763332616) (lf 2483101701)) (node (lf 15100813469) (lf 1008900885470511148) (lf 12617121852) (lf 15100813469)) (node (lf 15503909063) (lf 8264961092519480180776) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 14966489108) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 81369229459476) (lf 7453250302387237781643)) (node (lf 129204361732267) (lf 1008913531800387648) (lf 909830483788398648) (lf 129204361732267)) (node (lf 1071978770998051014) (lf 8265069181109560524844) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941739) (lf 1004418176765280294) (lf 1941739) (lf 1941739))) (node (node (lf 10403094675) (lf 3228003) (lf 972870983906312228) (lf 10403094675)) (node (lf 3825623077) (lf 6862963493724590800912) (lf 9002956971651933814852) (lf 3825623077)) (node (lf 103367511432038939215052822) (lf 1008908577555513402) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136355885498596) (lf 1004418177570586674) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 51129237020685) (lf 89619862028304) (lf 120957419880486) (lf 51129237020685)) (node (lf 4362575931) (lf 8043555121041219354652) (lf 4362575931) (lf 4362575931)) (node (lf 1810589) (lf 12818907144) (lf 1810589) (lf 1810589)) (node (lf 17248919741) (lf 1098987173548294214) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 2617319431) (lf 3522833) (lf 747674506507878412) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 981880387217866798) (lf 118760544075846) (lf 88255274378863047984037892)) (node (lf 127556637982856) (lf 8265069178910537269288) (lf 127556637982856) (lf 127556637982856)) (node (lf 66528037642341) (lf 990873288258060308) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10537279629) (lf 3293511) (lf 120956211920916) (lf 10537279629)) (node (lf 59926403964965) (lf 119857706909780) (lf 972888576092618808) (lf 59926403964965)) (node (lf 47834460741651) (lf 9150666019036560490540) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194347) (lf 990885382885965866) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312389) (lf 3285391) (lf 846774590507466788) (lf 10537312389)) (node (lf 7852236837) (lf 8264961079325340647440) (lf 9003002018643323879512) (lf 7852236837)) (node (lf 66526963769431) (lf 8265123235300205346880) (lf 66526963769431) (lf 66526963769431)) (node (lf 9150697582724241866934) (lf 122610042732600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914654638221) (lf 878304192388087836) (lf 11408965674) (lf 103914654638221)) (node (lf 12953559213) (lf 8264979100320919928860) (lf 12953559213) (lf 12953559213)) (node (lf 106390194929471084095537184) (lf 1004418174752014344) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007735) (lf 122610042732624) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1188959098322862084) (lf 3227941) (lf 107761535320076) (lf 1188959098322862084)) (node (lf 8486322021408760414342) (lf 963870386754863158) (lf 134154512400466) (lf 8486322021408760414342)) (node (lf 15772377291) (lf 9150666016837537234984) (lf 15772377291) (lf 15772377291)) (node (lf 15638241449) (lf 14965735460) (lf 15638241449) (lf 15638241449))) (node (node (lf 13892722831) (lf 3260753) (lf 7305793440084505690132) (lf 13892722831)) (node (lf 1062952877763674252) (lf 1008926174237950042) (lf 1062977062656868408) (lf 1062952877763674252)) (node (lf 8929206034056095482002) (lf 1008901980485746734) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323209296) (lf 13556768842) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10134659209) (lf 3187075) (lf 891816085010481188) (lf 10134659209)) (node (lf 1107989974220161190) (lf 8855364976076177129488) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398278219) (lf 8855446074954330406990) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 1062954528037240892) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 221207) (lf 774711497837576227) (lf 846770193803214890) (lf 221207)) (node (lf 11806492703664705601568) (lf 1116978477548601372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876163) (lf 860280996711710732) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 1062968266563772504) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204359) (lf 17249018049) (lf 8707610875103090622472) (lf 1204359)) (node (lf 1826959) (lf 1116985074618228776) (lf 13288128568) (lf 1826959)) (node (lf 1876165) (lf 6862972514117985091624) (lf 1876165) (lf 1876165)) (node (lf 7852564549) (lf 1004423672578670604) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885902347) (lf 3391797) (lf 7969939272735994298380) (lf 2885902347)) (node (lf 15570641032) (lf 927848738507571264) (lf 7231970451485188653106) (lf 15570641032)) (node (lf 129757137633420) (lf 8264979109117012951084) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846250155) (lf 122610311200804) (lf 16846250155) (lf 16846250155))) (node (node (lf 720655664502898824) (lf 3178845) (lf 8707908119275567382548) (lf 720655664502898824)) (node (lf 7718002739) (lf 6346436645261274316816) (lf 8117540273311982485564) (lf 7718002739)) (node (lf 64327135043605) (lf 9150548930943806783542) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 16376389748) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361547) (lf 878294295977984016) (lf 1098997064119549988) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 756690504942682140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567305453124927572) (lf 1826879) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 16846315707) (lf 909835982755938374) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 8560136001704948105224) (lf 4630618117)) (node (lf 12953329809) (lf 1116999921515298860) (lf 127555966140476) (lf 12953329809)) (node (lf 14564253893) (lf 7896044225443127574568) (lf 14564253893) (lf 14564253893)) (node (lf 16040927463) (lf 122605479067668) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740152582149) (lf 3522881) (lf 1098959680723779604) (lf 24740152582149)) (node (lf 102816082649227) (lf 113262784577614) (lf 990895278289027128) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1008900880974118956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974509) (lf 1099000915765919782) (lf 1974509) (lf 1974509))) (node (node (lf 14161207443) (lf 3506535) (lf 12616957988) (lf 14161207443)) (node (lf 4094058517) (lf 7895981161854204739600) (lf 9003056050843736145988) (lf 4094058517)) (node (lf 119311441748119) (lf 927847081992372288) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 1062972119552196658) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127537679366701088780) (lf 981891930814890000) (lf 801731996895559718) (lf 85837127537679366701088780)) (node (lf 4094124061) (lf 6862972507520915324956) (lf 4094124061) (lf 4094124061)) (node (lf 778327) (lf 105012487716872) (lf 778327) (lf 778327)) (node (lf 16443482301) (lf 945866978798223434) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 846753699786424332) (lf 9597689991)) (node (lf 56628540203047) (lf 1008901980485607470) (lf 118760812511306) (lf 56628540203047)) (node (lf 1663051) (lf 981877083783987240) (lf 1663051) (lf 1663051)) (node (lf 13282196222757368004648) (lf 1062972117538930708) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11610988677) (lf 3244363) (lf 801722102901522452) (lf 11610988677)) (node (lf 33538124849165) (lf 123151745450051) (lf 134148203872312) (lf 33538124849165)) (node (lf 63227757748243) (lf 8043618181331607306286) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040943823) (lf 1564728) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838659603) (lf 3482023) (lf 945853783786012708) (lf 5838659603)) (node (lf 11363716799950966112292) (lf 9150422809263519252496) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1549304248486510676) (lf 9150666030031676768320) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 66528306077753) (lf 134153237332024) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719730837) (lf 927848736091652124) (lf 111062083518506) (lf 121508719730837)) (node (lf 532543) (lf 8043645193033766928412) (lf 532543) (lf 532543)) (node (lf 1013431976714764448) (lf 1004423672310235144) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 974943) (lf 134155384815696) (lf 974943) (lf 974943)))) (node (node (node (lf 9731907719) (lf 3227943) (lf 120955675049996) (lf 9731907719)) (node (lf 22542605918217) (lf 1008913531129298998) (lf 134154915053656) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 783720898799976492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712016041) (lf 107764957872164) (lf 16712016041) (lf 16712016041))) (node (node (lf 13892706439) (lf 3195219) (lf 8707745989688981749780) (lf 13892706439)) (node (lf 25841409253391) (lf 1080987066810892384) (lf 7969876248729490063420) (lf 25841409253391)) (node (lf 48933972369429) (lf 8265123225404600696878) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153054011731837160) (lf 1826896) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14563942549) (lf 3383707) (lf 990895278289027108) (lf 14563942549)) (node (lf 4362543159) (lf 1008885487811330064) (lf 4362543159) (lf 4362543159)) (node (lf 51133398212635) (lf 1008923970718318676) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445854497302812360920) (lf 891820484734795844) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 778263) (lf 878297596123529256) (lf 8117513241818613563434) (lf 778263)) (node (lf 140750441922720) (lf 8265123215508996046876) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892547) (lf 14966423564) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 1062970465587028060) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1335435) (lf 3162371) (lf 103363220307976) (lf 1335435)) (node (lf 4362346525) (lf 864785697394393132) (lf 14496235576) (lf 4362346525)) (node (lf 47834057990151) (lf 7895990182247599030312) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 1062972117002059788) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3522871) (lf 9002983962463372509196) (lf 10403029131)) (node (lf 58827026571307) (lf 107215269298240) (lf 8707709977384637136946) (lf 58827026571307)) (node (lf 61028331806791) (lf 7896071249239915102252) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722712109) (lf 129757338239012) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 87970662154376) (lf 3375457) (lf 1062940778772611108) (lf 87970662154376)) (node (lf 133602945163411) (lf 7600815242275805528080) (lf 8560280145480326545468) (lf 133602945163411)) (node (lf 1761367) (lf 864793388674187322) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 1004406082942500914) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698111123) (lf 819744752043212816) (lf 1099008059235991588) (lf 14698111123)) (node (lf 103916399583387) (lf 9150341751067296202780) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 630578720997998600) (lf 15101305051) (lf 15101305051)) (node (lf 16846332141) (lf 972886377539240006) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 8117540244724680163336) (lf 9463472261)) (node (lf 303139) (lf 864786796906020910) (lf 13153992772) (lf 303139)) (node (lf 14564253833) (lf 864783493069537320) (lf 14564253833) (lf 14564253833)) (node (lf 16040911047) (lf 1004411578487455764) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652997285959254020) (lf 3227973) (lf 97866467393556) (lf 9887652997285959254020)) (node (lf 6862972516324592599178) (lf 1008919577168183374) (lf 945863679390810168) (lf 6862972516324592599178)) (node (lf 62128917192721) (lf 8265105209906579554348) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676909) (lf 860285396771553322) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 655396) (lf 7748434236364146507923)) (node (lf 7852154901) (lf 9150359758868735950864) (lf 9002983996548232970314) (lf 7852154901)) (node (lf 9076798002144061571270) (lf 963875879145603136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 122608163455032) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736230924) (lf 1116982327450206224) (lf 846767994779959334) (lf 85837127663781805736230924)) (node (lf 35738221912093) (lf 8855220867485170778140) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 891787499385962504) (lf 1827031) (lf 1827031)) (node (lf 1153058959936684220) (lf 990902975072010314) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 6272640659568023879692) (lf 11208351879)) (node (lf 127005338443943) (lf 1116999921649516590) (lf 14496235600) (lf 127005338443943)) (node (lf 12175328519692063694914) (lf 8043744278822639026216) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175145191) (lf 93464864047140) (lf 16175145191) (lf 16175145191))) (node (node (lf 3154255887) (lf 3359055) (lf 945837291111645204) (lf 3154255887)) (node (lf 11068532865973856059404) (lf 136350381572180) (lf 1098993765584617528) (lf 11068532865973856059404)) (node (lf 133605361377491) (lf 864786791604420654) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040714415) (lf 14966816828) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237127) (lf 3309941) (lf 103358120001572) (lf 1237127)) (node (lf 31339772796967) (lf 8043645186436697161744) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 1080977167783460942) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950943288) (lf 1004410481660166204) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117414157133615939732) (lf 107212853379100) (lf 120957688315946) (lf 8117414157133615939732)) (node (lf 1581247) (lf 8043708243428550230044) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 1062972116733624328) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 1004423677276291154) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11342520455) (lf 3162411) (lf 8560090967907697573900) (lf 11342520455)) (node (lf 57727112241161) (lf 878307492936286266) (lf 129757942218856) (lf 57727112241161)) (node (lf 15906611403) (lf 8855220876281263800364) (lf 15906611403) (lf 15906611403)) (node (lf 7315742795) (lf 122608834625572) (lf 7315742795) (lf 7315742795))) (node (node (lf 9346855575561) (lf 3490133) (lf 9002902902068126203924) (lf 9346855575561)) (node (lf 11142328850567594819598) (lf 1117024659922944112) (lf 7969885255928744820796) (lf 11142328850567594819598)) (node (lf 64327135158341) (lf 9150666020136072118318) (lf 64327135158341) (lf 64327135158341)) (node (lf 140753663541480) (lf 14496292952) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 972865490509791368) (lf 89619861889040) (lf 107757508788260) (lf 972865490509791368)) (node (lf 66524816023607) (lf 8855401004873196158992) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 1117012562409111636) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315186392) (lf 945863680263340100) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1319063) (lf 927833893154439208) (lf 103366038880306) (lf 1319063)) (node (lf 614467) (lf 9150666010240467468316) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 882782499154460684) (lf 1925283) (lf 1925283)) (node (lf 8658034801) (lf 1099008066416705644) (lf 8658034801) (lf 8658034801)))))))
set_option maxRecDepth 524288 in
private def p37889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x517e114820703bd517609984eca8b75144a2a545989ee140474884451cf5515e74b8e8d09e23a42a2ac05b04dd514e2de85bf09cd514632286410ff5513e114817ca89b0b748285449881204cc27552f9a5f2144c2809310a5f3512497c544b8f260e9a97cd2f92622111427b9316a893142427e81b125ea111498753e7901a4f9aa23c40909d5511631680510cae01cca21c93f106f247441b539b84620612499c2470c7a09aa445d39b11151c2606f82fe8c6318c438483630bce09644178932a88308ac1e585af28790ea61f083a8a87f0f843c983a8a87b06640f0543b8d3202b4162430f87ca0c3a1f9c3df045a0fcaa1cd06120da0b4c83d54378c1a195aa1ac6dd0db21812a19c5210aad103e1fd840ea863090c04982a88bbb20642ee487f85aa21faa17d01d020a41aaa16c7e70fba1dfaa15c1630a854e4e1ff8687272624baa14c1fd040e05fa9bdc3e10e221c541d2492f8486026415444158c26105243fc6130d020fec1218093006e0aa443f841491872474461488183fa081c0c248559156215243bc64726f5212e0a481b884cf1fb43f48267062120a62a885ce8e7320443e04155897e089440285b30d920f7406f838b123e24944bb895710c2222c4ba884b12aa509417f810b021a1bb437782990c5e013c049802b0d0218241548883110224744b08829125e21dc00485e704b2055439c81fb0fb606243c183a8a84f207411d83f4a84b1b241ee80df05f9508e1e8942190220fd2a0fc5b3100a12fc2e8541d87f6184c208541ba80a202c3fd5339880a17042df8434823f207499c4119823e080408c53398b7608ec2ee5183846203bc08b4187830e186430a9338830f460c30891848307060c0ff8186a83304f4277436787b60d9aa0bc031082201bc419c83311794fbe1eb93eea82b00c42084061880a018407c8434863f009c0b2831f06e1504e456941192ee222aa07c5b30ba206dca06c92110b325cc42c540b82c60612a04c8050b661b1c25386ef280f4e6c46f54058f1e1e34302540381da0472a00d13f235609dc81153ff8d221b82136c24704d94dee123937aa7fb09dc8c443f787be0fda9fdc7910b4e1f029fcc18d0af94fde36486eea7eb1b2412982fe8967170407c84b2a7e716cc11393ef0ba24fc645a89279252249a9f7c22707e14fb6022812d004d4fae0b0823303094fa63c58193072d4f9e36787faa7cb1c7c09e8326a7c71c3c30281e58e7e1cba0f1c1e303fa07929e5c5e727961a9a9f0c63300aa109a9efd14d00e24f76436883392e220ca9edc6d50df94f6609893d7808a074c0a8478180ce11423bec7810fbe1df29eac80d0f754f4e4a3886ea7a30a148a653cf8056041405e53cd8bce4f2e4a1896f12594f2616d93c78dca19fc35153c58262009a9e1c22903014f0606d81c1039608629dfc39f04314ef620886a7277722fc4a3c961128d4ece0e7811301b521fe9d9887ea773458c9dbc33d25cd4ed63a6816d06e1234e46993b392de22ea127c03704860b3430d824ea76305d40b78218a75f185c01d851708294eb63a6816d0a854eae11081fb0b9e21844bb891ea7531da43b787faa74f1b4c37e53a58daa0c3a3bac7910b0d1c0605080da8d5316ec2ee46a58eda1dd43fd45e18d52178435246fb8df61f8438053a38cfe1a9a9ccc5e30ca904b6097812d043121d632b939910e94e7e0e081cb018e4e7a259c6df09654e861f2830c8f8b170436f84b68f871f0c3ee87c4a6d7092c9b5539f843204b4013487b8b8212ca417c82f10f5233e48e88cea73b1f6c3778975273725dc4a848c792de234a410c821118d4e664b78938a2531a0433f9128a72f25bc43f53959192235249dc681272923e60b18218904f209c47c4005800a000431684249047208c49d48c9904623229cac9430d4d4e4e231882b11054e4635388db91a625bc4a1430987ca0c22415c82b11b54e3e4b78874a71b04cc0a8538b8e5215543b2410f821e4e26492938792ae212a9c2c16702d6009a0b2c16902ca009a9c1c15f02ba009a1fac3df07e94e063c8819b0b0d4dfe06f810ca6fb1bf430e86fea6f7019c1374d098b7a11a425943ef87ae0fba618c131064d3096612838506ee0e0c6184c25984a34241bc8c48984b0dec1c38c24a6f3418416d91e2a6ef41448a482d522454dd61238301057d4dce16d907c992b4dcc1dd83af192a325c2c78c92a6e74dc49b983b51942163c65153739a4a163c6915371993a0ed468f536f96f62ddc2a78b72a6db4db42788505257d4db696084f925b14dae0988715064d4da60ff820703c14d9e114816103094d76123801b0bee09c28a7c201041207828a6c23f049d0c7612385f5063a09c219cc339229e4532950d35d25420cb41a09154a5434a641979172a29f453c8be832f254145763f287dd05620ea219cc339068a0cb41a0915ca6cb4d9c1a283412295453e1998349229d45369b28339a6d20ce41a7914ca6d345ac19a9294a6cf44d41a79226a6cb457c942833d25794d8e91c86e5246d4d8690786e524194d7e95c86e525754d769449161066a4ac29adc7e50fc64d6602f8063043140260228150a00313cc2829108806700cc800802b005e410a800c033201200d48004033805a00cc01c9002a6af0b741699060a6ab180c300807f010e009a9a9c2d305b2448a9a8c22707d9) (ReplayFast.packedGroup 6 0x8cc1fb410f897e043ca0f546d83f621a2a2dc10b0dda5136427895aa82f1874a3f54158da61bdaa07c4290a895026070810ca7f344e430b914aa7e713fc86253e78d764f6a9e0c6d506154ef614c8398a76704f438f8328a757002c00b815082ab0f840aa539f81aa4e7a183c3e5060d4e4e02293c0863f0f8c18f537f8b664eaa9a8c3fb27790c36123830c92fb1cd4a4c497b8aa25212318c2410c6125e6123945a92ef0884a07497587f6505a4b9c247296d25c62a8948692df091ca3b49698b6a51b2414c801105125861eb93f292bb12e4a0449578b6a52524aac78f27cd253e04c9392926f0b64a26470987ba1c2220ac3fb082924a61fd9414923b16d49fc43f1807e4eca17ec3d707e10a961ee82fc8487090c15242a984860aa2153c243054d119e1ff8466922b088c9bf45d18b661742210c3fd0841109e1fe842686d30f6c1b442598482096217fc3dd05fd118e1ff8462872b0f641ca42fb87ba0bea45cc3d726a10fb61eb83ec87d70f5c1f543e987ae0fa2208c3fb082110361fd840c89b7100426d442387fa108a212c3fd0849136620084d88af316d42bc457d8b6a15f2252c5b90949214645c8850916f22e445b489f9172227a44ac8b91129213e45c884e83f724a40fd412b925204aa47fc92911fd2176494885c91cb24a447248ab92522452426c92910990026455800890e722ac43948439156210a41cc8ab107123c648e88f090832474420493592ae2552471c95711c522464ab88909113255c444463592d218d2416c969105923f64b488fc913325a444c490592d22412489c973122523ee4b988fa914725cc451489792e6225a443c973110d219e4bb8866907725dc41d491192ee2442480c9771201237e4bb88de914325dc4504931929e257248dc94f1235243e4a7890e9233258448c48ed92c223b246bc96111ad20fe4b0883e921725c448548eb92e223aa2f3c96f0bcd207e4b7881e91eb25bc47a47db92f21f6a496c97d0fb521a64bd87da90cf25d43ed4635926a18d2432c9370c69179e49685e690c324c42f341fb90ce07ea429c86503f5214643481fa907721840fd412b90a604aa416c8510255026e41d809a801320b40044825904a002240fc81f00110e4e1ec8392872f0f641cb439987b20e622bdc5b50af514ae2db852a8a5b16dc29645318b6e14c2297c5b70a5d128e2dc84a2894f16e4253446187fe1182232c3ff08c9117e1ff845e89bb100426e45cf8b66173a2e5c5b30b9517362d985cca003143480054a7844e529aa48c3e129211dd62de87748bbb16ec2ee54658b765192a2ac24728a950ae2df942aa8d70924a35544b87c2512aa20c0cf28815176204945ca83f0894a0f53ef90124fba497c687125d099e07a8266a8331c7ca0c53af87f64eba9f4c3d927d14f861fe93e0a703169c9c0430b87ca0c2a188c3e5062112de2e084b6857f092415f42c384920b0a160c2490581160e2de858288ef101c23b4c31849630c2258c5c1096112be2e084ae896b170425a436f87c60dba1b9c3e306e50dd61f1837489cf102427343ab87c20eaa1d2c3e107490e8e1f083a284df091c137426b848e09aa138c24704e10b1612482c4a6eb02949ba432384960c8a193c24b064d13be20484ee89d310242744269848e09a22a3c5bf0a8d15162df85448a8716fc2a1436d87c60db21b8c3e306e10cae125832a864b092c192432984960ca2163c249058d10d6202843489db1024276453f8b7e14fa2a0c5bf0a8117662dd85d88b1716f42c545878b7a161a2c2c5bd0b0916262de85888baf16ec2eb45d58b7617522edc5bb0bb552be20294aea93f1584a4f54538812514aa1dc249287553261169422a75b16fc9d653e584964f929dac3e32769531e36a86fea98b0474a61c05f04d90c36134826f0c820c32431c86303f553060e1821890fb25a443e49079252241a44dc969113552fe36a86f8a97b03b4a5dc2310239257e461895ea97308cc1fa54b780be52b413654b58c8a18f43bc54b3846a159c0c254b18d561acc302478180b61e02183c7fb060e0862a57c0670c8e10d2a56c0f501e2009a209c3fb082552ae2fb801b04d952a61f1874302c20dc2a53c5b31012173aa52d0cf246a06b483b515d83424572a50d48b0ded47161d994a0a1771e442d387be89d7102427550b9a172471428b90baa173143c28590b8a9470efca50c59528dd4e961f280ed2749527e0b19478a93b087c1d9818b0371526e2819328a657145c281932aa93320042db949509962444489897712e6247c481882903d214b2a4bc8010aa21654a40885f844224ac0dc88b910bd51be113946ea92b064c3c584cb0af5524e045823102f952463c983a4a91f15442a68d488ba716cc2e9548d8aa21534630548b8da21b3c302548987c605841b6548784421654a42c5b3100220a43ae94839246259e4b48966a90316cc11085950b9d51fe31e8678a66b445499a8501269551f63ef87e70f7513ae38f84eaa8f7203435c87bca8f316fc3a4842f0a8951de2df887728aa1d242a254759cb23f9c2808f92a8e7492c86a850124dd13ae09e84eaa8e3164c2ca8d90a8df16cc40485cf27e20fbaa36c18d099615e2a35c4070d321812a34c5bb0ace08d440785d8874f0f841d3546783fa081c0be54658ace08d42ec5463840a084c0be5461a89e)) (q (ReplayFast.packedGroup 6 0x1c6438b9650ac7f10ec80c82cd201d546e0cb80f32a351f2e111963f097e33fc69a80df0f9559761dd965ba26e41b416691d0a78b08048a781df01aa4f1218ec42b085a1af435785af080a0f2c0cc944b2b5e092cb1e80ad0c0a031c247831d087610e4148560982b65822b2cc3b12a7b0a6ca9e5655885610b42d796572cb209c4b2a80c708da123ab2cc28f08820a32b2bc43b08720a5ab2ac6bd080a1abc21589bf0c0a1d1c1f19405169253245b2842d0b5e1704b1e831f2b5e106406a8b57091e0ec414d84a923a21ebc3fd56538b5e58dcb0384b30796066424195c2aca307740ff813eac9f0734096564d8732592eb2383eeac93089ca80c29b07621e2c0c995010732591e45188aeac8b0284b1e564399fa12fc5a45641999a12fc59f563f9aaa36546668cfd110a34cab1ec68f0585221636483b105360b7c4428889282222cc15281eb2a1158eea0982a4ab5f0f2cad75639844e5402a9cc78b2a7155ee2d1957a8f970a6c1d882df110a2224a0888b3054a1f2c1f7563787a61b0406c82f2ac6b0664a25563386ee2d42b18c7150e5d58be1119425100e504445682fcac5b06342c9884aaa8758140d29543075158ae6998ccd19fa58a63c595f8ab63219cad85389a712042aac3c805044a561ab13c0f504c60c3aad9d5b30215589601f80daac3b58740cf8322ac47013c12c560d8dbe5832b10c309041e0dd2b0ed3e52c3a0c92b0fc33d2059587638e8586ac371294471c8e312490f1e06c83c72879586618a93e8ac2f0c541cb489f82b6227ab0ac1310645584e0b68544ac23058c2a2560b897e582a44fc5b707b21cec18a8367113e24b2b07c409080e1612b06c0f9061d582e25e96071ae157e614d94252bf20e62b04c73b06cd581e259943b29bd581623881a30b1158062349600ac07056c39d946cac031f743f095ff8b1257f6104887aabd71f7c3f095eaabf7217445455f991462232afbc0450e0157d602280daabe7058ca0755f186260dc2af7c18d0af557b61048588abd3096c18583090fde57a2415c4a7094a18b44158464abd7096c18795e9841e0dcaaf3c25306f2469aaf2c18f072d552e1e1954aabc70aaca6fc0f929bd578605e88431189577e0829098abbb10a425a55db8082521c01355d988d2123aaebc209023957561df95beaba71a6443d55d18c3e1cbaa90c7912a41573e35c86fcab9b10b425855cb82c20602a7bc22729ed57262f585fb0e5d550e16182bf0d32550aae3c9051245571621684b4ab8708a40f055c192262482adfc3ef2b7b06ecaddc85d116956e6070810aab0f1b1c070945aa7cf20349f3554baa960aac1fa81fd0402561aadbc195032e009aadac237284156ce9c38852ab63254437655af833250faad6c6270e5d565636480df11ce237c427889512a25652ad5c6c901be247c4929411270e24d4acad4252b2a042aad4c7df0fce1f02ad3c6a72b4b210c4a655a385364742ad0c7450ff5567e36684a4ab3b1c643fd559b845a566640d83f4ab2f1b34152559585aa1bb2ac9c6572b23208c436558f916a249c2e9482b90562182ac6c18b076606eaac5c0df0215562640894b8aa970aac3ee87e107520824aa553f7924a24d49c3891f2822037c36493f70e1209fc0865587aa961fa41d455858d1e0b02ac1c0cf2a7d23e62df88f8a96f2064a5b5581829e0534013557f901a53eaabec80f296d55ee3c8957983365482a74d4e90dd955de4118944aaeb115c252556b817255aaaa4c8072a9155ce1288290aae3203c2d48238aadf0c2418786d90589550635b9540aa3b16a4407951caadb21cc462556b81be0a6c08594252ad350444225567841e05f2ab2c2af0d35558e0b28372aac3039c253555f8f3a162aa7fc221097e02e4a0f94ff124a07c49c3810a8a5f1cec0ad852eaabb1aec37d411584620452aadc4bf29ed55660b08370aaaf115ca79c6c729e5555606f955387de540c085554f8f2e553aaa8c0eb0239553e0ce8321075555363649548aa970aac9d05549aa16551ea7586ecaa8b244442b5543834a1622aa0c6750df554fe0468118a0cb0b6c832553d83261e2c1cc5067a0ce0b6c8fc553b8376216c0855539832615f2a9bc201041e05faa9ac16106e554ce04594baaa63016c136489d90ba2272a97c2cf234154b636186fcaa5718f413655298b52176aa93c19b0b11549636384a4a77b4e8445093bcaa470384363810d050a1bbaa90c4690b11460e0459182aa3f4f4c35354ff844253faa8ec23b0bb5541e067822b2a0d546e23680aeaa3311a42595517819e046aa5bc22f296d54562349513834a1e742c45511885212d4a87c7ef0a891bc614c93a08dd71bc43e586eaaa1b08842e8550b843e542640383eeaa0f03bc08d55058d860a92a81c84d1169540640483eea9ff507ca7ed40d037553ee35b93a6a9f303b4a7054f790120fbca7ad3f10ba153ce07084a4a9e324d437754ef831606eaa76c7910b1153ae45b895a847308e42ed54e9a9c6174aa73c4cb0af553962e894e3924e2562a70c6d52741537e36f93a0a9bb1b3417f54db821a5136a2686ee90b74e1c42d54d9904e2302a6bc9050a5953561078184a9a7507ca68d3890219533e13f9146a99b159c11a86a8a997033c0ee54b78b56176aa4cc41111862182a4ac867123d521e02b80590431521630e8678a8ef) (q (ReplayFast.packedGroup 6 0xf8c75283e512660a2c10182112d0636941f18e771e823e449b5832f1e41369675283e307ca24cc1458e631b4a36dc6f0936b065e36d26d2ce630c360f8c75283e512660a2c6d2863d04e2012c1398f24ad871dcc0c24da5807a00c46d256b78e261812b54c32f2d7e38c2734c3312d7e39a2a1bc68f058d3d6eb47914c90c3233c4304f3d850e00c4b5b4f3987c20f8c1f282c12d520afa79ad67111161c22798c57f09cd3afeb5f8ebf1cee3c84b6183351f221ed47ad4ebf9d7e398a796c71328913afeb638ebf066a0cbc7ab87b51e793c96b5b84109d7f5afcb578f391e4a3cd475f8273050a59d46da4ebf9d7e00f4796914c9d7f0b24b4d8ebf05961ed478e4f2d8c4621c443688c31046104ca1b87510e5e1c4c3d98f2d09f23cc2b63d6bf2d8b0cf476a56c39cee0cf479056c180a201cab5fc3e107c60f9419283230bea3ebe00b82709e4b0f841f18f252d2e3ebab5ec0a1058d5aee04980bcad331fb41f087f707c60f941648f6f0be61a6c1388015057d3dbe1f083e505920b3c1608eb89ca717cc1384e1b805e0144b5b424f87c20f7c8a6824f06760cd41648e1b1ca65a647b756b98d3202b416356b7918a20e40394fd18d0e118a7e5c49b1fa215bc7e54e459fa206bc72256b5820a3bcab59c4db104e23329eed3dd22995ac62dc80e703f55abe1f183e52d5b191c0338270ad5719c43bb56a98be6005413856a783a61efab52c62d08415a8e37286a2ad430264343846486570f841f1813d0e3e0caab4fc85d11255a761f083e52d155a6e1f083e52b095a660e983d4ad2f1c541925695ab4a02fab49c093017d5a4638995d0ad1f21c44618410ad1b0754804568b81420afab44c62d2d0f01442135685811e0a4ab41c443030950de3169436ad0314cca24567f811e0612b3ec70d0252136ab3dc4472cf311143bf56778e265172b3ac3e307ca59ce02d8268ace31b24376566f900e554e1119552acdb00f4206956daada4532b35c249048e0c2ab34c4e30a8d599e40d9476ab3b1c74ace5665a1ba4b5c1a991609033206411c5663a7420c3c157825f0c09567e073959eacc3058c0bf565f8fbe1fbc37c565d814e0274248561b844a0384b0d85d2acab033c11581e0ac87013c01880732c7f20cc207562b834a1e742c3560b81d203ac0134081902a08ba03bc08100ee009ab03c2352a53203ca945503aa060bf2aefc3c9287d574e2d4880f0d820f243e0422f845e17629adc7e126b60c3aadcc225097656e2ae2c73b02b60da2a80c281228d53f630d8412a847205c1fb53eda2920a0c93f53c5a03a488c1429134a73f028412493eca62b08840c68591262753f42e75311a0f20b6c8a351f1a0d60b6c89a5049836206cc824503fa28649d416d9074a04f450c14192729b2b05b42a34d938e6a1d826c6c13b026e086269ac1e1287a065c1624d3387c2066410c4b8b81ee1b4cae24b8583320ea25abc19b137f11bc2c447cb9ac212ec5bd40b7971634cc25f87cb016e55f4aa09637063a12ac4df8d352af62e145ab94c916c92d5e5ab83b5100a089c1f79501115a2d2445086df09665864a1d8b5104b60c4269ad57b170a27042d7879307960664a2587c10e721f845b284b508522e04a0c8b7b0776163c26593109a6726fc5c5957d2a821f2c255957b0b5e58dc18e80b715fa2bec6c88d330f260f2c0cc944b0f821ce43e187150fc2355425a887b085610a423586051b16506430f8d830776132c98a86e5262534ceabe96370f962e2c5c4960b2afa55043e584ab2af6364469981932c6e0c745c58b89076a58aa4dfcb8b2afa55043e584ab2af658dc18e820101e603dc07c96430d9226fc81384bf15fa34d4a11963e9a6b08242d78d8c937f082406e85af137e27045c28d3516ae36361e593c5289534d614d878b03260a9444688a3076a0e625c5d57d2a821f2c255957b0b5e58dc18e8aff160236545c58d93044a363410480f301ee03e467f903f278a512c69a82bf053636142c783b523e140fe1e583d11a6a54046ab4d8daa8255f43e584ab2af6364c5c58d950b5e58dc18e80b7273e125c249846d1b0a574c2c7964f085210ec21b8d8d0a96577c81f539faaf6364c5808aff0b8216bc06380d52ba60f94b27842d004e4e7c0ca96072ca70f2cb20c22903bd574eabe8d95044a33fcac195af1a6a5404a648d568f97541c3e5558385861b5cae940b7816e1f2a5b8c0cf02311f2eabe95412b0612ae2558d95171612ec6b944ab895612fc25e8d7089572e2425c8b70816f5504b1b957d2992541c05b85af2af60c74255964f2c82590c3e5963f16ca2e245c2964916ad1f2eb2787caac83593cabe8d571b2a2e2c6c982252c81593e36f80f909695906abe8d9519fe540469a87cb879656bc8a7963d015a12c2255d57d063a55ec34e80b10906031c259963d2b5e12ac6ab87cb171512aeb21963f16ca22145ab40b7aa8258dcabe80b7063b590466740b7aca655f4aa086bd0d5e55ec20294c90d3a58dc2159655063a0b0481386052c7e355c3e580b7020a12aab1fc4bf1aaa34cc6c883b1032658aa813cafb097e2bfa255c0b12a3610b42d784050b821c0c3c6965d0f6a1ebcb1f848f0952409c2559355010e0654b275027a05a409c810851112bf185c208895f0e51593e30180b1004e593cb28ceb9059a398ab27c7fb2c9e) (ReplayFast.packedGroup 6 0x4142b985712db22ddc5b38b730b8e172424f84a10a4e14a4a3656d98b7616fc265858f16f95b3e0588217040a111408b84371e1a1704b6c8fdf1fa6375cb678fa4adb302c410b8205088a045c21b8f0d0b7617045fb856f1f9a373c7ce810509362d9c2c78b6c97ef02c4102820d0b7a2fdcb6c87b503c21b045d756d98b7a5b643608cb4adb316ec2de85950d8233125fbc0b1042e081422281170b7616f45fb80b9170616545ba4bf78162085c1028445022e16ec10685bd0b825b5c3da81e117be2fdc25d8e8705ae3d92b6bc205041a16f458796d58f6a078226ec56f09b95b4e0988328ada30b6c74656cf820a126c5b48b66ad9b04145bb56cb8a42126c6ac56c980aa18cc21254538b5e077a99cc5bf0b7a13a4a2980170bea4ce25b4c5bf0b7a17045b484cb16d55b1ea418764ad7f017499c56b591761032b57c4b91af95aa6082849b16d55a8e0588205041a16f40a081af03ba15bc27e8be8a6a3184c9a856998b7a1704b47c0ad0d3211dab41c1312ca31c54194563b820a2c32b11c01501b556fe21d81169c0b16fc2de8e04ab2f0e6c1ea4f958d821eea7c8c2772c853dd6073959696ff16fc2e08f911f2a359c7ba84bb16fd55b611094fd9f361742a78c6b70df150de48588bca86316fc2e08d5909762dca9e9c0e70d9a58ea9e6c7f50fc61be29c8cd65097a2df29aec83f10693dd610b82051ee93f2e40386c7044612f47d9cf6f05f93ea640284bf283e3e6ea7186ee9f2b085c2df82050b8212e425f8f7516d13e4610b85bb0b7e08142e08d651b1212f45be8f758116045a7b7d4f111653d5e9ee80749e8320e4b6044ef826613ba78cc5bf0b7a3c1a786c71328a53c1e09984e89c0b1024a0c4ded9c0a52bc6f64f01901e16b41174eed8f3a06941d44ee790261dfa770c75b1db709f432b4ecb9b1a511a763d3cd2d453afe3aa85529d731e442c14ea58c1236b4ac8914c9d43025405e4e9b8336162a744c0951d113a4e316805108493a2633f846285c718b41714e818d020b54a184e778c5e588a738c62d0cad397605580ad075136563a68d949c8b025433f939108c538cea6c84129c6315fca2e4e23807a53f270dc8090ba137ce40183ed1b4a1d826e4ce63065637226f7c61f0e261dcc3974de7843e56fa6e4cdc91bce38c226ec12909b9379e1978e329b930cec1a38f1889bb1c3426e4dc38c3600f42084dbd8d021a9a6dcc2fd1b4b22dc4b64d2d90060bf2195cda51b72379c19583e107c60f941919615064a00742fd8715058e39746e18ea11d1239dc71185010fda0f843fc87e507ca0f7c6de83d503b24e0474987bb09063a042b78d2d19da0a6c65a4dbd85920b9c74d86811b7a252c3534dc39d42388c1a88e709b7336946dc86171ced36e66dc8f129b7b230c9d74db987c20f8cb4b4db787c20f8cb0a4da587c20f8cb0a8e2b07c20f8c1a983250e2a3c4a4a6c2db2299093e1278ed52d7e3a92437d3d30d450b8e02896c6849f398c783860f1b6e093c6d282e308fa25346dc914d10de21b44a388231b7a36b49d18fb29b7b093cb4182e2929b093c171847d091236946db8e631e0e183c75296af1f523e6c7ca86e50cfe1a8c4a68873229a09cc14296751b790b8e75296af1b720b8c7734db99e0e398c7528273050a3722171cf0705c636946db8e630c1e453443688231de636b631686e50ca90b8e7868df3042a093c23d84851b4a36dc7318f070c1e3a94b5783e307ca4d74123820b1b5a59d402d804304e609c48a685f310d621c4463884105c602bc0138eb901265a4c6dc8f9b1f663914343813308ca3f2c2314db981263a94b578ee71c363bb2171c24f090a36946db8ea507c20f9479c82e3058e024405f8f0103663b6a6d6cda51b6e398c783860f07c20f946d782852d6a453443888412d7602f46d68091286d36b66d28db71cc63c1c3078ea52d5e37bc7638dad1d960144142810527bd3696127840b1cc63a946dc8f411ead093e1278da51be636e675282c91e7259426d2cdb71cc63c1c3078ea52d5e3694142914d10e220dc46196a92d823dd26d2cdb71cc63c1c3078ea507c20f8c1f28dc3229a3694139826904d659d400a85f31b720b1c2088dad117e376e34089470d4d370e6db8e631e0e183c43888c308223b82127cee1049e36dc7318f070c1e370c142956d2d51370e1278db71cc63c1c3078ea51b8645341398dc9acea36ba6e1ce631e0e183cb474da59cc63c1c3078da51d4a45341398ebf2cea376a127ce631d4a0f8c1f2824f00b609c42f98f6f1cc63c1c3078da51d4a3afc786424f9b6e3b8475282c91e72398c783860f2d5e104445d88c7049e36f46d682cf1bb6120c6e18dc90132386e343849b08c5093e46288731d4a0b2479c8db71cc63c1c3078da52d5e0a1470d8ec71d7e0b3c1274f579d4a0b2479c8e631bde0b3c7c84f41891211f4b4c8f909b6f398c017803d065e0cf46db8da51d4a1f941f187f307ca016c1388f411eae17a42fa84450efe1cbab63c49b08495aa6731802f08213c1e6d28f06ad0712247864f21817e56949d14e6da72a118a734c88310825a4a6d2cea51b4a3c847368e691c453c866d28f211d493e4675282c91e723b847868eb909120b346f94f21ad7e3c84719833b1e313c861a396a89bc31c4ca234da59cc636941a48ed69b6b084410181849b4b)))) (q (q (ReplayFast.packedGroup 6 0x25047498dad09363f9423d8fb89c2f3a5c6eb8fd30c1e0a147c78839128236b470b4ffb880616fc2de94191e1a3fec28a8ea327a30cec79d4ffb9d2e3fec19e8f329f333e647868fad1ff6143c7f54fad8a2a14247f94f999f323e9628484fd1fb53e667ef84f71fd53e3e6eb802d2d812dbe082849b0dca2dba70bc217040a375c7ef8ff9091211ec70b8fc11fa6045c5b44f1f803a11da2b8c5bf0b8215c2775c213040a05fa756c3cb0f7d3aa60e98ded826205426d5ceeb0b8216fca578ea88b8f074cafa45738c5618bc31685731b565afc2e38ded1d59171e317862d0b8e0d1c7564eab842608140c245738c5a18bc10985bf0fe217047568f1f0ae63e3c71785c7065e37b4a57837326d63aaa7c7c06b0282518a6f6c62d0c5e192c05d8e2f1bda171c19783411e4e4f647b04f1f8692171a6e0c9470d4136ae2df85c11b8252bc6d54ead8b7e17047a294af1d5937b62df85c11bd93c5e13c82851b55171e2df85c10b8d396e72d8e669e2302841614e5b9cb638bc78885bf0b82112ca578f170f6a3b1a78bc2130fe20dcc9b54f119cb615ac7884ec79d8e0cbc1a08f1e9e2338bc31182130fc616fc10287f10b8258c41b887b502f20fd422794af05263094763cf3f066a3c6a72dc0bb091237da72bc5bd0b82028c23b4dd39272194a5fbcdf12d323822087c225021d2dae7e3856f1fc902ee05d8e6690db06cc05f486b803a0542269c89706b502ee05d8f0b1e223c5c2698e5710da21ac78c8fe490db16fc2e0862f0c5a2daa435d6991da200d44358ddf1ba60a1472d8871106e01c40828fd490d716f42e0860f2d323b444358821006a16ec5fb914d10e221b442088c310465aec20886551f1e10ec7ea8fad097a12fc2108d6b09963572435d6991da200d4307886b229a2fde1418f5489a738bc78b80bb2d323c447688f0b01621fd43f186f905da2fdc11f860f0d0216fc2e08ec71dd652bc754862f09a53b1e340862d09a73bdc20085bf0b7a1b947638cc109a6331a78bc0bb1d7b5a6475e4ed185b60b347684f1181765a6478882cd1d793c4601a8f0b0c1e3c5c46284111e213c5e2de80bb0b821a3423b801d0122003401a8f0b0c1e210c43980bf229a06a414181511c6d3c4605d847b1dc902ee05d8e671e2e00d4785860f1de23c4416d8f990cfe547a7ccc94d05063b6278bc7b91dbe0d3c3d98f169d6f564c8a64eb5888a36a2759c49b2d913abe3048fd70ae64f1c24d8e899286231c7444ea18c1216ec2df8dc71b9e372c04a867f0dca4f1c4a1894b118e210474484651d4212ec6c084cb1b11396e30793d09ba716fc2e08051009e2dae7d694af1d69172634782c48b8f18bc31685719cb652bc73f4527844e202417e93f1294d12861418c08817702ec717449f8b92360c2c88bee817702ec05882170b7608142de85c11e0a127c78c84a10a4e15c421b8445022e171c7e68f9d1b9e126c0828b6716da163c5b545c781763c1424f84a10a4e15c42e384fb1fae02c410b8205086e11147d881171bc62da624d810516d1171e05d8f05093e12842b785270fc61fc42de87791afd15c678c87e30fe216f43bb85710b8e15bc2788d7e8b8f16ec7f385071b0617147e645718b7a3fcc7ed84fb0ae1149e78280bb093e128478c8dd30b7616fc2de85271fe63f9c27885c68a4f02c478587551fb613ec2934dd39e3202c47858217040a16f42e08179086e045c6e98fe71bc63f5c7d8856f2d51374e2de85c10eae3d347a48f4509f615bc6ccc49b1ab512867858fc91b3212843ab8f469b331f8c3f8877889433f2478c8fb909f602c410b85bb040a17042508fbd1b063ed40bc81170f95128678c854909412fde78c8efa96e709fcb21483f89721bb22e4c5bd1afd171e2b78d7b0a9e35d22b9c5bf0b823adca578fb08ae315bc6bf44ef8b7e16f427740bb8176127a294c4f91dc913567868efa893f02c424740bb9e1a02c478585bb0b7e1704249849f094202ec7f58fdf1fa61354294857108763e94290849b1ac915c67e980b1042e16ec2df82050b7a045c6eb81051706132c5be45299fa63fac10982050a9615442948fa508760612294c7e30b7e1fc42e0849b0efe35a226acfd3012a0ffc2df85c10a521354b658fa489ab3f4c05882170b7e08142de85c1295e10ec75981171bae0904027827f286200ac082807116ea20c426a881e8a533f4c05882170b7616fc1028d770a423e9421d81172d9a375a05dcf0d01623c2c10b85bb040a17042b88fdb1f9a171405d8d5d09363e7421d81172d9a373a05dcfcd012a02c410b85bf040a17042b9849b1f3a52bc21d8eaf022e373c027827f005604140388529106a164c41f80ba8ae716ec102820d0b7a17046b585932daa2f822b8c0b10b7616f42e0856f0a4e13c47e78571020a374c21d8fa1093635ac25f86b71ad915c67e780950162085c2dd82050b7a1704294811708763e84748849b006a35ac230859511ba210c05d45298b7616f4b6b85951705149e2b782170b7608142de85c11ab635ec29385c5093612ec7d095bf16e9149e2dd85bd1af616fc6ba87e30fe23f3c2a7877f1afd128605882170b7616fc1028fb91f7a3f047da84f10b8a35dc2908f990876045cb668dc6893f02c42498f0d042e16ec2df82050b6217042228437022e5b3c6cc8fb91f823ed46e38f9917ee) (ReplayFast.packedGroup 6 0x238c2534f8f8df6122408c4f898336161a7b8c20703fe07727b6c69108ed3d96344861d0c093d5613083729ea30a1ca804f4f81c212ec2514f3fa4be3cde812810520e93cce1f494130e113bde77b833b06a64a9277bd105067a435a6d7c24f04ee36ba105c20d04163baeace83289dcb16442e744d58a9e135275ac31506b13a5e36b86049d27037c25f9389283d385e11088092ba9258640489609be3038425e86c7094d207611d881d0bb1377e05082c49baf1f843f487ba9b97202c3bb4db3902e51da6d6c22d07e935b63638fa89acf06345b74b7f8a96255cae085cc837308840dc4b6f844206ea5b4c21f2b1913564008d9288bb24ac45b93ee828b0d4c19f8e6a805b36ac102820d0c9600b426a8f0d16de11747098fdb017605040a28b6903ba192c05d8feb035e1fd43f185bb0b825a8c5f58bdd1f7a11ec7e786f709722fb25b4c7f50fc617043258479090a3ef47f886f716fe3f3a22ecb6f09aa3c346d587f50fc617043258b6908ba383c7ef80bb08f212140a28fb91fca1bdc7e68b7f89361b946af445d9b562dbc325852108ba050405d8e5b279a2dfc705445d8c9636ac26a85210b7616fc2e08e2f028a11742428d591aee4f346bc84b91ded1176717802d09aa2da42058eeb08ba3a5a5b4cdab16de192c5b484f10a4216342dd85bf040a08346b38be703ba050405d8d770b8a382a6b3c4f10a4216ec2df8dad0b2235da5b4c58d16de3c342dd8205041a192c70780bb035e05040a281dd16d23f325b7c4d51e1a36ac2438d6d08fa1fd43f185bf0b82192c24486f716de3f4c7ef8fc11ff21b9424d85211acd2dbe3fa87e30c961bdc2dd85c11b662dac6e58fb916de3f326e5c5bf0a4213c42b78d790dca3ed26d9cdad0fea1f8c32586f70b7616f47f28fcd0dca17146c74dad8b7e16f429084f11ae935b626a848708fa3c340168dab0b7a17043258fbd1fd63f6c2b78489279a3fc47e786e5093635b26d0c5212cf936660e980a105c257d226acdab083600b4325844a824b31542a78c58805b049477284d51b561fd43f185bb0b82192c6d080511b6605140168d990d3a182437b8ef71b5a1b9449f8d5f1b0220dc25d80709b3336cc6d0844509aa3c346cc8e871faa0d343da8f649b3305140a08dab042e08141068d99022e372c24d8ef108f2077423d8e1f1c2e3fe26e5c5730b7617047498d5d16ce208408284bf127237ac30786549b3316f42e0848708fa12247fc8fc716d636626d9cdab1b42014426a8f0d0b7616f42e0864b0176396c9e68db31d3e3f5470f802f090e11f47fc8fc716d6126c7498d6b1ada234425f883900e136ce32580bb1b4213546d98ef69b8f15ac3974db38c1236ac6d68939128220844398e93093636cc6f58e09005e4534b4c82cf1be136ce23e8ef09b4311147868dab0b7a17043258dcf1b6602ec6d08489090e11f49e68ddf1bae371c6e586e5093615bc6b64db39e1a11146e78dab028a36ca6fec2db1d4936ce6e5864b1bfa377c9e686e51b6537f6244848508f636846eb96a31b8d36ce6e582170b7608142e08d5f1b02126c25d8dc716f211f408b48559896316425c8c5a89ab049476c8283050e3ad473d4125824a3b646d9864b09aa02ec6f583411bf913561a3814b868639d2092cdb30c963ccc76c84d51b6618340a2803b024a104c4628855068e052a799c40b1cb63abe3db84969d430e6cb41414b82961edc6f581af1d2d36ce26a864b1b663a847178e5b1d3e3d5419783411e6e4f647b84ea19b6600ec30681450826230448d8eaf09061ed43d98ea11e370d1c1a68f3e9d5f3a7c1a38f549d433a1474b8ea10ade166a754c80126293a8674b81b11ce936ce6d98ed90506399a744cd5f1b0212ec5bc4db39b563a246d98e2f1cce0d1c76c4db38c1a36cc20688bd104636b47434db38c1a00f420988c5107205e4b608db29d13051427c8e2f008a3a247508f51065e0d047998ea91ed93a8602287b703aa37b47634e89808a39bc74b87b703aa39d40a8832d026239aa70bc1af2c752dbe2e286e5093635ba5b4c5c517d511761a983471eb20d1c22e84451e85117622e8dab06760d1c1a68f3f1e3638143da8f4d0f6e14847a88f550fea1f8c2dd85bf0c963d2437b85c50dca362247fc2ab2bbd11761a38f4e828b051422e88ff069a2da478685130a023f7c3db8f6696d33c347c08f5f09fa1edc7c448ff88ba051447f83531f2523fe22e8145028216fc2de851728ea1024a0c93d088bb051422e8e7b0a2e3a8a22ec45d099b3c34746445d828a140473d41459b5605142228f99090a121c23c845d099a143c27b88ff1e1a3f247108fff05b63aba266c60f1f7a384c7e784cd1fe123fe3078e0f1f723f347f284cd89363a249e4445da8b23a44746850f1e1a3a8a0a2c40b028236ac10b82050b82192c70b848708f200cc22e8f0d090a4f3408b84cd028a37ac7428e9f16de3a1a266cda906a6378a22ec141006611e43fa87e30c9611746d48da1090a1bdc6ef82db1d4111760a0803308f2102c10b8205028a37ac7428e8d022e2da4743414580a216341fe8573047e183c14296c1288a20c441c882112823a4c21386550a9a1cd43ff8353069a0d1c0a28761103e25ac47f8519099a179c22e8fc90f6e3d8a70bcffb1c2e13f47468dcf1f9a183c142802f00a201cc41888391042)) (q (ReplayFast.packedGroup 6 0x49daa74c80529d15f1611388090ba64fc4b1c57c390ba06d2bdfd7bf179e0ec45d846e9900e1ba4be0d4eb2a115efe1df83b3192d5ef620d84c92f750686a4881a128955eee39a852aaf7310142018450af6f1014201844caf6b034424857b385560f2417556438752590c1d257adaf5a25b2bd8c21d0b1a212c6a155fb876e4fa4afd962caf5f226475a57ad916e5d32bd5c3270c024e0a057c207041e02bc9c157898fee1fd434982c72f12029410c57a983de0e5abd3c2ed07360bcabd2c08f05195e8e6d28762af431aecbbb42e984920ba2bcfc05504b1557633a955caf270f4c3f487e10b5e5e4aa3cd4790c095e7607080df19d15e6e0c695bcaf3336946c9411f8a92047abcbc2270ba55e561d496d28e730f3c39c46bf8d7e1812bc9c6c10f815e4614b828f00f609c239cc6c10e715aa640087350a9e5aa2af9c5612be55bce09e84ecac6758ccb798b64ac670e14b19578f8c363d6abc6c1fd0bb55e2e10f978aa7bb4f74039578b877a5b82034c42d00d15c4e3f487ef2e255e26054977caf0f17e42ff86e0af0b18fc21a57838e2a0c9abc0c0ef09615dfe40088031aa55b8640196e0a7bf00bc9ef577d8d260b1abbdc5931a9d5dc62f49770912f225c45757799eaa0c7ab92d7272e495cd60ff9734aeef0924176577581a20462bb9c13120115dc62f586e0acdb184cb36576f843e0ef4ba695bb036956f610f83bd2b7a5d32bb0c7f70fd21fd43f09760813f027c04e8218aedb011c06d56d58fee1fd418183052da94efe3fb87f52eae5c549df439d82720e74191576b8d260b0abb4c3152c115d9e22784550ac210d2bb2c0a904315d8e2b09610aec3514413854d792461324a6b575f8ac2502aaebc1fd2bad5d7610483aaadcf09241258aa52dce29f240cd72f14c516b62d68818aeb7054c1ba5759831a07eaa4ac5b3292a3b929bfc591031a4dfababc693058155be00a80f52add5d566d288b8ac430924123824b2c415d4e1de962caea3239445a574f82625a32ba6c21f077a0fb2ba5c24705195d262b0942aae8f089425d85d2ae8b15442ca96fd870a5bf2ba1c48b0df55d062fa85fb0dc15cfe1de88b8ae7b58c41b8573b8b5e1adc6eb5739877a0ebc5d2573786e20dbc0b4826cac770e94b1d83a6834306841615735841e0472b99c6b70df55cc6138828c9097062c1db884aae5f091c125836ea21b520c3b146378c6e19e274bc6db1d2d43de88684f321ed5cb63f094ccae57097403457298fc21fbc33b9722ae4f1024202853e946f092c204871f0c0928d651a8a370c0928c65178a310c0959a612482472cd15c969c285448ecf1c4c39747638ece1f243b145dd846a1772b91c56b0efd5c860cd81dcae3f023c14b571d84422c22b8dc5a30b115c660a4851aae2f022c08c45dd8ace1772b83c5452e0e14fab8ac0a505855c4e2c582070a8d5c4644d8366ad9719a4b6554c5aa6253122d3c5a72a4d5c3e42688a8ae1b20042e9570b803a005c07d56cb8d6a1bea0b6c16d06e95b1e04596caa09b056c2965047ad8e55ba821d043209a0cf4823485f90be1742b6bc4bf2dad5c2612d828eadaf12e45994ef79dee462cb6b90aeae0f059c27654ef84420ee4a7757058b12160c0cf9446a9eb2024a7a88b8ae0720142e957018b421622b7fd4af089d5b56b6a82189eaf00bc7ab56fd877a5afab7dc417089d5b8e0b683729eb700f47ad56dd85225b8c22a56d982725b720dfd6d9199d06f60de81e7037d5be62ca8c0aa92f062c0a49496adef52bc0308308adeb1f84a3b56f386f62d2ab78cd5706f6341ab77d18b069642ba58fcb27163e5bb625c8b24add7018c13748cf813e233ab74c5a30f755b9e0d283aa9067019c1364075906601d2b72c04f2cd95b1e07896c6adc7113c2b094ae9a7734ec25d8d52adc30fb4b6fcda50ec95b5610496d506115b761ce8328adb720c403856d98aa232e2b11c00b2c455b36b668c8d06ee329ab6bc33f22a9233e0e380da90f321e446793e0ab1f089cac756d5873e02a4ab756cf873e0b12b66c37b070a3202b65c0ef29755b1e0508308ad7f529c9f888b8ab1f2024ac788b8846f08dc1fb54958f165252b58c01d01b55aa6b6385d2ad47096ca9a56758e6e1d92b36c0312cd932c625d8cb0acdb01c44198928acd303b4184566386061b82b22c135064d590e09c8326ac7702a4161561b832a04fa765cf0d1d95584ea1a9662863f180418f4feb8e8a3faa799c2231e652dfe2c78b7e9bfb00d46fe55df806e1042aeac61b2cd9574e25d961a9e6b1b2479a55bfa62249faac3c4bd2b0d550e3ce9542aa9b201caa65555844655524bec54f12f925e6b3a89789ff7142c7fd4f658c6e3d92105c13904153b961108ee49d2708947494d678b22359a4a6c0351299564e01b8412ab1b184c9d153c78c124f1aabcc3dd2d614d6e07a935aaab7088cac55521844a556a4b4c59312d120a62d98828a7eb0f749fa551f90360fda7aac1691ea954061df950a9cef09fc73b54758da612d2a31c7452cd151663c995d296af16945ab54318b465482a0cc5a52af122e640488b8a7a30b94b2253818b7a4e029e4c1fd0412046a952c60d12513fee30b84129ff355bc15f4feb8c0618049c28027086215127efc12d02a13f4e23680f309613f1e3a696129f8318dc31c87fa9ddb0aac7764f998ba2) (q (ReplayFast.packedGroup 6 0x16d42db84ff0e0a1054a6c84d8b0e323d448448cd921e2332c37c09d014621eac36c5b90b6a19fc22f56a58b7216dcb52586b812a1182c34c6e50981619e0998026a8f3100c20b9478831f01442114097a72e025c154818f103d60262d7980888cb19fc2324f3d809e3cf29abc43926ad61963638595097255b2c31c5633059618640285d0a9eb089ca7a585f8e561cb474b585d87c61d0c3fd45d7846a175a333c6670cba18129acd35904e1616e3a48544b0b35674192471b8e361c5c3fd58578e8a1fec38d8546b0ab144427f918eb0a718f413755fb862a57eac28c4c7309f23b445f584d8e221c3c3fd57998446200cbcc82fcb0971e4c1d558498ce21bdac23c22307620fbaa6ec0e729b9611636682530e11610e39f873d0c091afe35886bea963204ca58873d0e561de2c20c6c7097a1bb2c1bc223306d60fe96c92e709fe4b02a6dc22301c2201c36384bd29b560f6214983ba81e083c25a58398ce23b9ac1bd503021960d633098349b971e443c687e70abe372c3969707085e5012c17c805305d36e640083851b721352c1ac66b280960ce40587bab06310a4b27582f844a12fc2e953b9a7724a32c16c7410a89227e1bb889eb05724642cd4565902a15942ea58298a8a5c940639368a9cb49dc93e8505249546c6a7291b1050609f488e58278d1a11dac12c6430ff550a6a1481dcb0474e043c88f2d0f75608640a85690bb1607e0a7814d07ca52b410c81972b016076b358027295a016c187581b848e0c42c0cc2233005605e20384030929605611183eeafc705840be57a384465e8abf0c71309cd4dc691f92610a26432299bd37107760ebc64943eb9b4a0faa88cd119266d418e83197e32fc1604e2b385d6a0834104922927d0a2e433ac08c5132481603e25e966ea9cb488ca729134af57092c0ae81612f55603693692470a024342b6fd6df05f9602e922926b0a02433ac04c3d30d821f0abfccddf2ff20b12bd4c8b1115a226c45097a906cd601e3f487dd0df1593632f866928090bbe05882eea6c74d8c91741eb8cce1974a0241e787620a6c40386c903ce0a940f581f12c99079e4469411114622b41cc81e72a1160167ba959f11ca224a016c02d1e15600611a8569102a1aa2aa3c8072a8e0faabfcc0a903c15fce06c80cf272555b6402956cafbb06bc0d990c2a8e71014a3957d98b2a163c5eb4bf98b2a163c5fc57d78c26577a4bec58f12f94036349900cafab1a74bec577f8ffe5dfab80c7912e01558636695609ff700c47fd494d8c2a2532b71c7910b4d598e3a696e29067191c419546382ce518a5abc79916ad58d61e59634a9fb5f5cb8151b1a36209d48a354e584f2469aa39c63f0c094de640085cea6ef4eec20651bda37a09e48b551f3af8e1d643ad9280a09f413c8f951f5a6ee419c9bc82cd20f5401680291f5212a0b348c4535788f25e02831d7e10a16143486a504fa6ae413c82b82cf20c5413e16d904ea7eb50449fa53fd88523f1a8e0d319238209e48ba534d9a862f4c2c88d409233246445f5119a69a140488c5191a7fa464485b53fd89fe145c85853f3afba4fcca395041a082435428890c4a0831454289924aa02f44fc93182792355404e8209016a007400c80951f5a00a47d28fcd80106fa0e2468d51c78c8209aa897c80529ca1bb27abc60f1ead4196bfc97cca0bf53f4623500d8c82598a802d005059e4192802d05905aa44aa801d00320be4034802505f85b6417a833d377059e4de2827c2d505ba449a806c2d5209d400e8069002a0bf09dc82f5041a0ce44bc16a905aa07b471c9fe903ca01b0b5416d900ca02f47e484e82cd2329404e80991c9233609dc8205013afaa404c13c9016afab0a14bf957bfaf7e5f52c01d7f92a1160066aa83811a095ffe6228c2f06fe31b2bfec22704422e52bfdc28322855fe6a7597c89fa302647e8407184ee01c29a5c4f70a124d2abfbc50f0a0e13d4884505d871a2e92827d05d04fe413abfac24905d55fce88f827f2335437e86d90e509fe437abf8c3890702320280ac28120295fbe24387baafdb190413653f9a7f2186430d924a8a7714ec2c557ebafd6145c28092deafd74b1428192bea32314048c8406f907201babf4c6e520555f9e16790bcafcb47741679274afc749dc28b90ccafc3492c921850f21894616a679029230a403aa67d7e1299e4472bf0c28504ee46c2befd0290506403abeed4730a06145c9205185850a09e480a518191a6118a856d181215a140c8c257d3a056403c1679018aed7499416791d8a9fb30e41d98b9ca3470eccbe95131900a53f288dc21f0dd14016802827f050a446a802d13104ee468a801d005059e400a82fc2cf20bd419e1679066ade70c0cbb555a789524ffa56fd38303092b2e56f8ad50a9e2b2a03ac929006201d238fc71f2de502f634082d50126569c05e57d98c26061abead7d517b14d4e89f82db20e1478e8f197d8a3c3451c8f082cf24fd474e8e982cf2271475689d82cf23a9478e9a991e305964522bedc2d126ae478abecd1d124720b3c89b57d7900a3e6a7b7c8071ede542abeacd250772328abe9c18b1bcd47ce84991f3059a45eabd1c8032f460bf2be8cd8d09d15f3e88484ff21e506e60c6859103715f3640382fcaf9741e43ab907caf93201c37653f3a7e6432aa71d4e30dd55f1e90f92730eae) (ReplayFast.packedGroup 6 0x182c23f890d081a22ec41096a51dd23c546fa860b309e041421f8db0921b04ac771447f88fe3b8c30585111c2a00dc20888bb117a208447596a51bba10fc7d146079dfe04ac78a860b03ee3b8a095c12b1e1e122423d890d1c223eec03688d5119223ac4848dd10876181a486cd9b11d22084463890d00da367a486c4450b6e24346e24d9b888a366c46a88c91b3e242421b96a51b7d367e22285b71b3e5a2421b8e029b3711146cd4ddd9c2a24246ea4d9b9bea358e484806d1b892436b4484371f2d24262dc85b31b35130e2dc85b50b6e16cc6ef8f112a2612cc6b1855b1ad504ae7878489090a11ec78a85b90b6604ac2838e151f7e01b446a88c911d65a942618fa3020a10ec6ea412b9e2a16e42d9812b1212243441088c711da5a942618df500da04147cb843b1b89205640a85d49ba7393c2878fe89b4f141c28a8e4a9b4723b44654d9b820a130a4b5c4571c392196305886505ca25ac20888bb118e119c75d496b807a3992432c60b1bea20b601b806d11a61042413ce031b3e10fc70847d99b8a3eec0bc8e4088cf16e42da80990d0e119a3ebc5b90b6a16dc2d98d87085235aa32ac2850dca16e42d984c111d623c44a2893f0caa178c35047cd8b7216ccc3684c111d6235234fc8130e821dda303d6a51f3d04ae2db85b31d7d028e31696a50eaa20846e9405d882e0174771409bad4a3dda02ecf150bda181c02e809b014604ac01d87cd0a2207dc20688bb0d3e23d426c47cd8bda181c7fb8e4f05ce07dc47488eb1fd2208445e96a5081a3e8c27f96811fb904ae05185ed0c0e61dc09584110d3f22ec45e882111d65a941738ff71fc63eac2888fef0a66139c314c5b90b6e12342348d5885cf16e42d99868825716dc2d9850b0eaa04ac20940a38bda181c2dc85b503ee179445d8821118e5a94051845700da11840018091013261dc73282e70c523ba2173c3530f9a0d3c17382e51d8118a6303987703ee3be477f85ed0bd65a0429984e72a260b141a98e288bcb370c20685111d29028e774860703ee3bbc77f80a30c5261542f28e8a8c5300f4c3b8ef8814714cc2f685e909ce511c00b84690869026e02e8f150bda181c04d80a3006e07dcc3b84111176208446396a500da3a2c73e8e831d1e15fc29984e681473c5430380a309fe179626c882711821032051c09b1bd2122c051418f9196208446b88bb08c2000c20840a39e2a017404d8de90b1a17b430385b90b6e16cc0c796a503ee028c28b93af117a23ac26086e51fc63fbc7d5853309ce090e2cf8d7683ef16dc2d9850b0eaa1034095d4370aa5028e2f686070b7216cc051840d117a23ac095418f8c0e16e42da85b31196208447688d71176130420886e50006118470e40a38bda16e42d980a3025713043728fe31caa3fbcb408faa814717b430385b90b6a23a447588c7117a1044001846102563a642408fb72d023e5a04dc05d0c9618a404d848b1be9026e303803d082222ec463806d08fe3bba036c5b90b6a61aa02ecf150bda0174784861d1c3222ec0c788c700da37746d3986d007a61cc6e28dcd0afe51741a98da280db22f447588bb118e16e42d98f0f30da130c260810500da37a42408e8280db03f445d88c730da181c01898770bda026c0368f5b05920b3c1a980a31c1a3c0c6f240a3814604ae2408e4081370d4c2db88bb104216e4211823f01fa231cc368607006261dc460890f1262231441c83fb0bda07cc0fb81f9105a0d24039827704861c1c7168e350136207c09585e505923d2c051cd9b014602847644243867a223c0fc87d905fe22942db88210b72108c1a7823f118e61b43039877272e0fec3e981f303ee0e5c34f85e50256002404d8681048517964b585e48d3f08fc3ec87d703e607dc0fc82cf0d3e026c2f3881f02562192416c0fd12ce16dc41085b9084608fc463986d0c0e00c4c3b883907f617b43ec87d703e607dc1a4807304ee18d42f282c90d3e179c383882d0012024471a8d9b1e973834781ce311c0d366e0ea95f48f9b38346f28e032d0238422f2c8c730da181cc3b85ed1b3617943e68e991e063834b408e029e0701140ea938d1e951f363eb87cd0b6e16cc9c545e58bca4d42716c681059e4d4270cc607125237746d3803d2839063e460891b031e37542888d9c831f22ec41085ed0c0e16e42db803130ee386428585110a2e3fa47ee8e4f2d02063c7d14e199182246c6ce8f028aab16e42da857f1f8624a445d88c730da11847fe80950916386202ecf150c0e017445d8dc3081a4ebc2858e2502f23a3a02ec8f500ba13fc26c405d80ba231cc3685ed0c0e38b40bc8e99081a15544604e998a16144474c45559236243c2db85b30aaa367474ccfe91fb238c47dd4e2d9b3639926cec5b50b66165a6cdc3531c5901763038e99007a61dc6e188bb118e20846cd861d1fc601746ce83531ca936766ce85f10bde16e42da85b1008204cc013809108c261e47e2405d8b7216dc025805d08463eaa6cdce991b8622ec41085b90b6e0d4c7288d9b009601742118fa69b37181c01e98771fc204cc0208d9b1b8622ec46385f10bde16e42da85b1004e02442308fc330f302ac05393b0b0ef13fcc3c4e99b0ee3a62c3cc41329b2136270ecff71c3a12047e244d98b6a16dc38284d8b0ef187474e584f8b7216cc261984f081961d60518026b0e7))))) (q (q (q (ReplayFast.packedGroup 6 0x108c09b812b00ba16dc2d9845f08ea136420185b70b6613966bb84df15aa1f3223ac5b70b6604ac211806d08be3c5423a84e50872154e3cc8d7689cb16dc2d9845309b310a46bb44758b6e16cc2238fed1fc2136447b890b0aa61d647a9445f825601b478a845f08ea111c484445f9e2a01740958137084611a422f806d0fb220b421c84af09621fbc10780f301ee503c2118403026e01742db85b315ca3a5c2728419004d20b67f6850f1ca11f6623484030b6e16cc02481330fb2181c214842d15ca009c23f96048fb304cc02485a502a11f5e21495f30fde12ba23acf15025604dc211846900da16dc2d985e5090e11d43ec84f51fc21f5c6e647d9884604ac03685b70b663fb46e887d788724d5c082879916f911d670684f51c21117e211813708561b6c23484ae884723bc41687d7087216e42d9805d00da04ac09b85b71aca2afc56087d908ea357478a85b508fe243426f86050cf6117c7cf8dd108463eea22fc5b90b6604dc78a87d91aba141c22f85a31ba9117e2dc85b300ba01b409581370b6e359455f8ac1105a11d46ae8f150a0e11fc48684df0c0a19ec3eb84390b6a21947df8fa30847014421188cb11ae117a3ebc5b90b6601b409581371aba3c543eb8fec921b162c1038541087224267f684f51fc111d62dc85b308ea3572476c19f004d11d641687d90b7216cc5608abf0b6e359409b812b00da017478a88ed1fda114c27a8431085e11d47f048ed80ba16e42d98ac1157e16dc6b2813711da137c477846f0c0923be2db85b30b72527c6b248ed80ba04dc41684390b7216cc5608abf0b6e3594095853f08de028a23ac4e109be15fc3028475004e01246d38dd2905b16cc2dc813702563c546ae882d11d323a4285850709ea3e1c2bf8f7e91d33e0c27f85111fb215fc7f4482d8b6e16cc2dc8d65026e20b455f8ac102561f6422684550c76017426f88d3904e1812416c5b90b66017409581370fb21154226863b157e2b0423f88650b051f6678a806d025604dc3ec85b90b6635742198441105910ce2198fec905b16e42d985b71aca058c41648658b4604da416cf1500ba01b409581370fb2112c2db85b30b7235945608abf0a8a028c413c46f0b461abc24647d98b7216cc2238fed1aba1f5e28385a31fe91f3674b84af096a11cc107985b0c0904de09585b90b6a16dc2d981370caa361c6b587d70f33150429f820f0fde12d23cad5bb07d919560958628826f04ac09b8629846a156640786a88aab10ac36d84b48867142c7c541378b6616d46bd812b00ba3c542d985b50b7235ac3eb964f19ee16dc6c38fc71a322bbc2048fd30486083c09b938502d612d427684192ec211349aa804118ce094c85c4243b0b6503c3f78745095e063e235860482573c542da85b70b66090c219818f0256361a0fbc4af09621fbc1078546831f063c0368f150ab215540fb84af09621fa4104858a8aab063c2ac860b086601b478a843d086e10fc7c58dd90c2e14442aa8ff48c17168c303c4af09621fa4af645e58b0616143f495fc8b2f0694aaf4559848610cc78a85b70b6616e46b2855f0e4e35c2261c5a30b0510ce121818f00ba130c2dc85b50b66357456a8d7b15b210a4219971309be3a5a261c2430b6e16cc6bb42438ab6090c0c7880f0b425e34b804433895e21ec29984330412162c23fc7950f321812233c6d310f5063e0c784690b6e119c2dc85b30ace3592233c467031e11a42dc85b30ab6157c6b84467831e11a478a85b90b66156c3938d5c831f063c1214461901a4e9a173c0ef0969090e2da85b30b6e581c6c341f7886e10fc21e8dd91f163f84018861730ed063e78a85b50b66156c6bd812b8abe1c9c6c840a38c721d14302409b901a1bf2036c0a31e2a01b404d8ee2814704ac21b80a282573c54036809b0dca16e42d9812b031e3dda095c06d0dca028c78a860b0b7216cc22284c111d22084b528dbf0caa39f2051cf1500da026c37285b90b6604ac3e681f70146090c0c7d6a5031e232a121cf7708f23e5a0fbc6e50b7216cc26088e911de208448d96a51b3a141c7cf40a38c163fa40518fa2831f23b4260412b9e2a01b4372812b0b7216cc26088ef121e1d542db85b30ab104ae78a806d01363e0c305843b1ba21954747409b8dca182c17387cd03ee23a44758821117a5a949d7941d125200dc41387d909021792036cf150c1604ac0368f8d03ee3fbc0c785110a2e13fc7fb8e551fc6358c2998fab2d4a208404d88bb1f8a104401b896a831f182c7c681f71fde16dc2d9840d1176208447a96a509b23eac7f18533031e090c314418f8b6a16dc6ba406d825601b43038ee30906122c77785b90b663c54305818f081a230448d88bb118e16d4432845f08ce19ec26185971d9d063e30585110a2e13fc7df8e4f1fba219404d96a51f465a042fd843f09863754767892911a6119a04dc5b90b6a063a036c60702563c5430585b90b6a11fc247809b00da20b448696a51196208446b88bb0822000c01b84611c0d20b678a860b09fe24242998f150c1613fc48485171dde20b46f28d638266168c27449099c1a20b47db409b825611fc3038d6300db37fc7bc806d11aa232447589091b7610fc04d4d6388fe181c78a860b081a22ec41096a5121a37d420688bd11d622ec463843f1ac52436701882d1f2d11fe303812b1e2a) (ReplayFast.packedGroup 6 0x88cc2086c701c21824252810b0cfe02e405986a711b611926e9c59512c137461d9950a9b9b205ca5c4dc581b64012436c09510d936fe28895929b7722d447284bd0d8e0384aba80e1097a22d4459884d126a042cc2080b10d3a124a6d8c315250936b62df95a09b4f0f3cacc4d9f897a600a6cec18b0725366e096815102e253026c8d369229e08a469997f89b170104c3348fb8a12141c86a451d8b9e147447d89209b0f0384c07457d8ba257042be4d718da61bfa3e7c7cf072d35be1e094fe9ac7473416791329a570f3cac44d19867e452a68ac81b046d051671381451d45240e15f82c1003a240a684c4bf29c6507a633c8171b592d5e15f80a52ec926fe1c493ee92d709d413b901c925340548d349198d922014c1784bf1f352436402982f097e56aa485c21d2ad52426bf590de920717cc2fd83292e6d19b6331866d0c0923de12482f091df123cc13849691db0b7482a48e98be617ac33c48d3a5fe4c1c24d9302915317dc2f7867890df17e42f8867890cb0924c0d482da75a21da413cfc71066598a3ecc5670fa7023c0c147cd8c2a21bc4a641c580823f7c0e293b08f931f2488993310a024d1a3e4d0f70a1a13dc99646dd8d7e1ef232ac37d04a6469a315d7dd208a06c4836460b888e02ea2f2d5e1125116968c08dc28b335ebc452455bb05e4fc4be645538b2657ba211c5932c5a55144ab422d8e8214fa0f9c7c90f8e132c296857b1226240a0f6c3e50dba1fea09bc2212625017609b856700b904de09b85a900b904de2eb805d826e01742dc85b70b6635940f981ed087a058c11685430e1e1d04ae8422d8b6e16cc2dc81371aca017421181f3085e07b421c8ac1157e16d46b5871311a507b62db85b30b7204dc6b2822d0abe1d0402e81ed04cf1c4ca1541ed8b7216cc09b85b71aca08b42af87410b6a35ac0f6942b09c2099c20a84550a7701240a8441580820542133c22d03e6099c21d85b30b7204dc55f85b71aca07cc2178423158218142da88271ad5099e2db85b30b7204dc6b2855f030508b62db85b30b7204dc6b2842300ba08b4103872f0e261c3c2b08542845b16e42d98137084616d46b58ac1157e16dc6b281f3085e11fc11685a30b0d08b62dc85b3026e108c2da8d6b15822afc2db8d6503e610bc23f805d0e2618144df85b30b7204dc2da85a31ad5068e0d188ec83f300fcc3a41f38b6604dc2dc85b71aca01740f9870f2ec507ce2d981370b72108c2db8d6500ba07cc0b1982d0e5d07ce2db85b30b7207e46b241ed826e16e42da85b31ad6169402e81370b7216d42d98d6b0b6e359421181ed157e2b040f984d916ae18143a48419085e08b4b92982908e21ed4249422d89b207e62af872e83e711f4b7141ed83da017409b85b90b6a16cc6b5842315822afc2db8d650b62125c0f98d2b0f3a0f8426c8b570c0a1d243da87a90d821feca1a954283e716dc2d985b9026e359455f805d0b6a35ac26c842315822d5c302874903361f4c2d887b503c2080c1168d390f521e4435b86c10ff635bc657943503ce33a20f6c1370b7216d42d981a90fa607cc0f681f9016203640678caf16da099c34e848d082a185416782d90a7634aca1d83991d9e3b0c76088a903a6213471481070a2624a448c85988a7716dc2d985b91aca2b0455f80c701aa4e142da8d6b16ae16c43ce962b09c2357429d83cb1ed63d742898e38882b16dc2d985b91aca2afc2da8d6b15822d5c06380d5270a03642d884150f3a58ac2708d5d0a763a5473c85131c4914ee1f080d501b2031cbf981d3295a5c545c244158b7216cc65781a90b6a50ec74a8e791cbe0b4c73981d31c4a144c01d859912321052133c5b30b7204dc55f805d0b6a35ac26c842315822d5c302853b0b7216cc06c8caf01aa031c2da8d6b16ae066c5608abf0b6e359474e84832a4e1614a8984e11a560b140138e5f04ce0a6c674453b80ba04dc2dc85b50b6635ac26c842315822afc5ab86050a76120cb71453b826e3e3431585b70b6616e46b28dc3085e22ec7d588210841108e02e86231e1e017430f8423026e0174311861f0b7216cc37d8d6e826f14ec09b805d0f56580229dc137101e04dc2da85b30b6e361c3ef95f289cb11a42148606826f04dc2d49465026d136638887131f11117e0d2859709d6117a09bc5b50b6616dc09b8d8700ba168c2da85b30b6e361c3c884692e0a1c4c2f24475834a117e3ce83a688471b9478442438e82157ca074137884604dc107805d0b6a16cc22f8af115de10a423a84d90a92090a26cc5b30b6a017409b842308be10a407c8cf7042a080410485b10ac2527c3cc8fc726b23464b3b8eb12cc2094c0478c6688eb189c30f85610895117e09b82010ab61aa2211c137041250c209bc56100ba04dcaee84230e2610ce214879888471fbc2149706831f101c0c741379a121fa409b820708d214ec25841378fde503a02ec65500b904ae3f087df307901b633886fe80bb04dc095806d1e2a16dc2d9842308be0174219847509b210a427584e50e4e362a272c42911d212cc33b88330cee16dc2d98cf518c252a468a82531d4d13662118f15025604dc22f805d11d2182a23acf15025604dc22f805d11d2108c2d185e480bb108c2db85b309b20174211812b0b6e16cc2a9405d884604dc095805d0b6e16cc20484e5084616dc2d984d888bf)) (q (ReplayFast.packedGroup 6 0x37c01085fd044a3fdc749810b0b2221144e9941101b250941618a21053638e2532c985016227f455989a9099e29042c685a91d262aba4c2c985155e16a4784498593fa2acc4d484cf14822a8c2c68e93130a168c55349859352133c4fe8ab31fee089452086c90b1a44bc5328805283e56ac7d486091c8a247ca0887090c5e50943408911130a0fe42d793cb13a61e1448e4e39ab5e29fa551c9fd15663e5cc0b8aa70d3a3d6c7f44a6593523fdc11289fd156620142678a410d92037c4c283f90b1a44bca0f8fa91f32247c49295ab0c1218b4a0888df12224e1ca129525021a024c343802b27961a9c2d785a31286274c5538a9f09ae38e24fec403080e1adc24889a90026008480285a9155e3fdc2d789d3043a163454f84cf1482037c05880db1e2a2a5caae89fd021621149c39411124a61142e6882914ca2a8c3a18ab4a00b1adc7fec403080e12327fbc4bf09762acc78a8a969feb08949c485d0954715242a5972715453c5620284071e293fbe338844a9fd3133c52086c91352089425f912e9fb33de45514e1d89364c32267c4cf1c3a3dfe40882369c3b3dfc7ec89d31fd22abc2c882211c3a12dc54b8fed8d3a1adc55986c7097244ba7f4d571099d387626795711c393f862d08f969c3b2a7c7f180b1155e3f644e985951fc2088425b8a970806101c24685a3154e3fa46b38859124220a455a8e1d156612e4c304fe994423f641e089d29fc7100c20384909fc3133c7eec403080e5ed27ecc4cf045603b4a8b4fc58806101c06785af09293f0e06d91f49f7f19dcbdc44cf9f16133a42dc85b1acd3eee53b8d9515cd3ede1e295889f570f146e649a1934236544d94fa79002172c2a78f7913653e8e7d18afd100a2c027d1c7ff10022be2562c4bb097e2b124e5c9cb1b2a27827cfd19922b60ccc8b24f9ba0fa41a419e90509f2f101c2048eb89f1b1b1ca744f8b902251da7c4c6c109193e1e40f883100e53e0e0b185409e1f101420487370e6a29946ca8aa2899f133c20184071e1e1adc2464f0f899e1adc7874f6b81621242787c5af1e1d3d7640998489e1f133c9f380210806004c20380db0921133e7b58ab3096e2a5c4d48f0f1eba01ac4fe84cf0cee15acbdc44cf955e201411286c7097a26141fc8ab51ef22a8c39a854f0ba6574c491891f124a241446f93871be256e40288095005601cc4188a9f02af207c0ab84cf0a593de620284091eef058c2b085409ebb01ac2b397b69e1f2acc78788050ffe2abcc008ab49e1f26a455984b7152e1b1c25e80e10806101c7ae8aaf1eee16a4086884d12b23c3c3764f5d89862a9c25e80e11eb93dae7b582731ef13dfe2618aa69ef3100c20297b7089e15ac4544f77843a55f44e94f6b956626a425b8a97097a03840358f6b2c0e2aba7b5c4c3154e3d76112810d270e2494a0f8f5b8b1e2a7a261c40708121e4426144b78dbe101420380f9096d3d2e14d8f529e2b1b4c2574eff8336583a633c9df05cb3c24172819b15a2066454382092afa2b647a58a9f1e2a20240588eff18ce2adc25d80d9144a0ec4aa94c67880a101c25b86df149259246334f4bab363d2a7a9d5b92ad23dd27a5c2e50412033c4d88eff2afa2b6411280b1080610142038add100a12fc2588ab70d8e123434e945a9dff101420380df01c23bfa78ac0cf13611f1607c87c49e1f1a742464f098806101c2474f0394da36545664eff956e1f145244c6781b228923fed57d15b10b9630085ef080a101c6338ae10e5e1f0c7818793170a3bfc3df82e50ffa1f844068811101e289456e8a9f15b20eeca2084af070a089c45c89b11b762ada781c5ef0c02319c397802506520ce2633d60f15a218040128c6714da0c9cb1a8a870f160c542048dcd0452390454f9821159a0ddc1d78ad90e765ea445c4c6790161804012874318ce2a7ca5483290f262e143e08eff05ca4f4451283bb045205846ee8edf060d3bfe114943c9df359449d981390ee93bbe2f485f50cba5282774c8772c193b8e1148d329dc308a4b904ecf832615f2764c72f1ded3b0e8fa89f09cfb4ec40ee468b8442164442f442f880a10bcb5b8e7c8d131a2434587fa9d8312fc5874ebf86920d0498e4cb1967a32c46654ebb98a212ec6354eb1811e20ca0b3c1671cf93a9e405877e9d3b1c4c2764e998fde1f843bf43f38e561cb430243cd879a0fca74ad1930eae465a747c5510a963192745d2bf09ea4b1215fc2c3057e1a5c1d346438c861d0421a4e83a6ee178273ec7410a850b0634782c089c7101421781670a86138c3024e79901a1bfa739c62f237139a68b3875522d53996c28840c96372c741bf8b1a9cbf31141bf8c2e9cab0bcc05082ea9ca31f7c3f786fe9c9f1ae417542c18b920b04052830e9c971b4cbc2446781de119a720c1630e82158c2a14e398f0a154a71ac6b70df938b611085910ba138a631e8e149c4b1a3c1728dde9c3b204c33894c69c330894b864e1582c25baa708c3ad2fb650e249bc93722920b5c83d416d8e9a05b2706d21106764352703ce691d01380e3178ee09bff013c6ff44d780a21004410881f09ae5a22416c82d295d069e2c081a69bff09ec0394df589961f442a94de98ad61f4a6eac0e1043e0f5c2dc97cd1f9622d4bac8dd49bcb08d40b0967e9bbb1d0ca9a4dd98a9a1d926eac8b3126a22d4472884d100e) (q (ReplayFast.packedGroup 6 0x1cd439b89ca823f2b8c6ca8a72810315247f68080821f532400d40818ffa152408781c9102a2b6404089e9004a004c7cb8af10b26047a0e4c1c90b6e15343fe810f0a92175c56c41c98b6e072457047fd8b6e152c2a78ae10b6e152c04089df1fc622942c885b70a9615247df8a031016043c78280810c020094010801302a21ff43c98a0711de0c9cbd5874330ba524cc1c877f0d8626c456e864b1f51281e08784050812281c29091090676463a503d0fd0676461a477c10f080a1024953852125451ff6300802506522a1ca548a6d02b61cecb0c83150ff922962db854b021e2ad23fec3792e2222922dbcacd021e15242db85d715cd16de04089e1004a004c2ca811f82a2043c2018409200243cc27b93288103152408f810f010216dc7df8ae71dfe2b8c566858f0ffa29c45038379021e100c20492db09e64b0a3fecfbf140e1d0c6ee9367307252ac04584b7099e26cc562838312c116de2a4810f01023bfc0d48601004a1ff463385b729520f2c19447fd821e152420184090a962bc42658fbf141a1ff46ee94ab099e0e0c9b692da8ffb2834087840914ee0de496d8549080610249b645b78a92043c0d48601004a319c5368fbf14060f2c1e98a870652289418a824d1fed07464fe88ee823f074408f45ab8d8e367a0e4d1b9021e07220e8d1b9021e1ff40e4c54d28d22bf208fd1992afa2b9a087c5a920ce047c2d585491fde043c57c81c9080610148a941c98162100c20284071f7e283485c89bb039227a410e8db30896113400d864b00d6536c56084b709622964a5580dd1bba041c53b93f5108907268ad91930b6e101c20481d9039207446e68a7700361cec403822306fa0bf445888ad1136219cb04878306263a6c1d38af10f162a3a087cfef20ce047c2a58add20ce047c2a585ab016216342a48403080a1134035808b021e26c27f7c549080610147f785a920ce047c87b90672372047a82ac9e916d22a3a7f0c2c915db44d4bc79214823f16ac010801315da006c7f0811f079e43a406d411f95da006c82a8aed023e006a7f0cfe10b560764576801b20ab2b9c6e691989fc316ac0ec905515db2bb4573919915da2b9c2c685490c0200947f0832714e243841d783bd151258d44f04fe190161d442d585490e8607443bd89e10f6e41ea0e8c1d503a2572a576d8010b5602c42c6854915da200c1c28f011fc22784bcd8ae29d173a2c28584f325bd4a3611481db23f7081c0c051e9a8661484094870d30e2136a8dcc54b0a9e2b828cccacd0aa22bb27dfc08f1f7d43de87b8afca3270f5c1ee84cf14b1460640386eea2b71b1c3648ac1096e2962874c5492173100c20290b8a1c3438455c97b70116023c4d98a0709760df4a7a4fe3875a456a2d5d0671fc616ac2d789e08b573f8c2d590e90a9616bc4ef50e98b5e27a22d5c5ab0a9a43a22d5d8010b5627b2874c5ab13bd3f8e8748fe30ea215248b3c403080a17748a9c44b089a023c45450e99fc643a42a790f78a9a2b62874cfe320ce16a4573855115993f8e2d48fe2949312dc5244fe38352419c7f1858d004a004c204907b22ce43dc8c0915309e6054487451818a92100c2028ae115b2373400d844b089a19c40458add2a4226c28b3d16722b62b828b3c54b15fa456e6e683bd003541ee2c68acd15da2b9c6e6801b077a373400d88090a92100c20290e11572454c2618ae3031a41ec345515388061024889c4f70a1a4bd287bc403080a102497a852125e54386202840721c25e044d950e1aa423c5457550df880610147f750b98116113283dc4b91fde2baa833c5491fd94156a13801aa0770efc5184fe38f723f8a80aca890b2e2b8a7fbc4050812455c29091529fdb10142048f829fd302e46f34fd9afca450a719c2db22e9137601e861b1c6613727c4d14304ea46b271cc74306dd2ad67cb8ad0925f38e48a1892f1c72100c20387b50f6e1232497c601004a100c203892f06920cbc954933f26660ca46e1838b073622ec55a91fa925f18040128403080e3e2496083291b860e2c1cd88bb272e24ba7c4d3b7251924be967892f23d138e68a184031c724bdc6e188bf128e3e24204930f080e4c0c20192f7004a004c0a890eb0a02563451286c126353e26204930f08064bdc0d485af262e13e46334e399c72450c1a6834121c23d6e012801302a13c3e0aa84bf27ed38e68a184071e1e38e41a092ce9e1f10241a092d89c73450c2d78403080e3bfc71c856f145a3c2606c848e9c730d049704ab5a72e24ba559c33d24ed2abe36486c7159212dc52f4aa78fce1f743bd4aa38c665e7a54fc7e70f792a5e2d795a894ff203435b93da94cb16bc24649d38042100c00984072aba1adc24684910b5e036a4d4c0b1130b1a74833401b93522abc4c289fd1482274c110801b1fb129062618021080616bc477c0cf11dd006e00d891f130a130c55389a9155e022cbdb856b153e2ad42c7882880372444480801b130a27f42618aa7099e290454b80e713522abc07e83dd080617dc04597672f6e192c2a4856b153e2ad47878801099625f42c797bb14fe3fb44bd944113a64dfc201840903de05642bc849b26861844510d03b12ea4c9a4fec405080e5e024d4d571130b00842018013080e261453289a91f12036a4d4c9a92afa2aba4d4ca651f2e2a9c4c280b1099e27f45598a411352) (ReplayFast.packedGroup 6 0x192c3fe8179089d20fe0e88757107d247604080210026102449793410592463424d80db0b4a025484b483f881220fc2248179221520fe012801302a220fa452c0311e4920fe20284070812440c571900b02fa25d41008105096206dc4eb47fd8e46100c20487571211107620484032481103648f89110102248c48281d10e6a14b40f7857b0f0a15e4341852b12ce100c20489b113be103499384bf09762b7478a8ab6881b26240e888010e6a02041fc8617081a22ec46385e70c5a10743b28463012a28ea399c91f12220204491890503a21cd429681ef0af61e142bc8683100214ac4b383f90eba18b43fe8989107e1834399483f8c0217bc20184090e5e4cba3fec08103a21cd4491896710022414295875d0c5a247c488852d03de15ec3c285790d0623f41fc851b0a3200ec30684111176179c0a489808e6f101c20490148e67179cb5a45cb8ace459a2dbc793079251ea2a3c601004a0c9cb1a41c98fce1efa09bc6512dc1043e261810e823f100c2038f08821f2ad40e8810f023e2bc409b8a2d03922bc40e8854714e2006a2a3c801010226dc78a8abd2e8e24ac45b89d3137e28220e4c6b91fb904de40080810806101c35b8f15157a07244db84911f8a123405889e50b1a062c1dc813683930204ba3891f1256504445b9847099e294414d8f74823f043c0e8811f11de1adc3c585b5101a0e2c1ec8403080e1234248858d0b5e02c40e4880320aa215ca9688668393101c20186b7091a16bc248880d0042004c00d8a71046e036a08fc6b70716074404080210bfa100c2038801023e07244ef8a590b22248442c849101624c54a778b69075a289426782c705d5072635b8403080e299208fc6b70806101c53281d112fa047c7bc89e0823f163c0e88081044215f452c410f83a2043c56e8af915e625f47bc8aea821f3e8c1ec81d101020fe40e48ad1131a2bc408f85b3021e2af425b89fd14a226dc3648225097e60bc4868919123e53a4326864f10ce1e1c3c493ca821f16cc08f83d901021b1c2a388670f0e1e2408789e504421654a40857d92422164425410f89721b1c4c6810f01025e5c49588b7124a24d411383f907de53a437783b10c9a193c9e545478972020448f94812f2e043c4f241c99f460f640e88081080a10242da878b039223bc56c915b10ce21a445689071156151c53b8d9515ce132c2a9852d13d207a4a64801b070a5f322a3c5b51f46456c0e888ef10d2241c56c808105ca13467bc8ae685cb132c82641c99f46074404084d10a8e27f40e486c70d922adc522897d0b1e133c452837f0a4d07267d184d10a8e074420284090afa12e40e482e50e6a1cdc78142e58f1616d41ec808110ce525448f89df2f2e16bc17283d1003507267d184d10a8e15f425c89fd0f1616d41ec81d10102163c2e5891f1242219c42c8a4103920884425457d93fa0f640e88081156e25f44528737292a29044eb45478f1616d41ec81d1080a101c20489b112fa163c4d987fd0e6e151c433891f1f4e12e40fb89ac8a8f1b1c36489ad096e2672268c1930f1616d41ec81d10102089425f982f123e134439a8b7f0a8d1346040982f123e16d40e88405081213445668d9514da1cdc2a3c8670d8e1b245248ab689a30204c17891f122212fc11285b50b1e15f42bd84d10a8e262c2db873710ce1b1c3648ab9096e29322dbc081305e249449a891f097e08941fc89c110ce1bb47d487330cfe193c3a993cb0ab6243426785b68a8f0204c17892b123e08942028409107e270443387310a8e054c42880df01c224724e0c6c70d92247645284b70b6d20fe040982f123e089439b88670d8e1b2441f84cf06fe156a41fc405080e10240fb8a44823f101420487350e6e047a0e8cab515fa2b842018407123a2c047d184c315ea163c74d8925126a20fc0e88a5f13da27047498d9f2ce127b60e88a5f107e3a6c4928935123e50442618af5123a2c045578ab51f462bf404089fd15921bb47ba869d1dca0b4c16a93151f8a27b20e8cab51d3624747d18b01155e20fc49289350dda2b8455a8afd123a2c0455784c315ea3a6c48f88df124a4e1c49a892b116e20fc26784b715923aa44e0869d1dca0744a8089ec83a316bc0e84ee58c0217bc2fe84030bee101cbda8a349d53089c2c797cd2f9256e40708df11f520434304802b050e511241fc91d16022ad457e84bf107d3a6e55a8afd15c2130c57a858f123a3e8c5808081305e172c41fc9c1097227f456441d1956a2bf4261891d160202040108403107e60bc0e889c0907f3ff449289350d3a24745808aaf156a3e8c57e8da7138227f441f8ac89b4f12fc3764d9f8d3a3daa48ec4c3200a2bd430085ef0b5e1cbc4f6818d156a2bf41108ae10b1e3c5456480811eb605246d3885710b2244449094810b9a1f1c2a9891d0936367a6d3c6b70806101c7b581b69b3f100c20290ff09fe43ba571c405080e10248809103093643ea55ac5a90806101c246848f0042004cabe95710d82036a539c45d2f2d29c61198da694d30f14a104a5990023b9251dc8011dca248442c82210b2206347548343036d281e8e79135059e4892486c2251219280ebaa8d929397473c89a82cd20d526863ef953491df101420487350e6e3eea452c405081229a46ca8ab88ffb101420489a08b6f10142048a3b1b2a29320e4c4050812)))) (q (q (ReplayFast.packedGroup 6 0x359c527841d07a923de19d81b483430e4c1538a19049223bc0d091e291df0924b2d41a187260a9c7c58a3f049617fc12480b10d6e296c40381a1245e47448ff9137147a0e3c3e789c911520cecbb747cf819e55f44cd84bf14a90e4e1538a191f160eec51f42a784920a9c72788a90f9e27244948a3d03160a9c35d83ad1f1628fc10f977701620fa445a885d072606d2441c69d2eed1dc642c88af07d11a1606c86bb11ed0a9e3b882a730122722153c2a70727052452342a79f1628fc1de821f14b6201c45483ed116624d445688a1116222644948a3d03160b2448e976f072e0d541ac83930f061f443428619006a024c47782a714aa220c9cb884112865aec6de84bf2f9124a612582490792524248ecf8b147e0ef410f8a5b100e22a41f688b510ba527418a8a390496091c2c687710d820584a3e837491df3e2c51f83bd043e296c40388a907da22d442e949d0b1a1dc44078f9491533e2c51f8247070a0ddc52e8ddd1471222606c82e88ee33e2c51f8a5b0ee21f3c4e4821f0e660f243db8a3d111229546e888b510ba0fe452344d58e46091c04788a709aa056452e44d59f1628fc1258247070a0fb4458889912ce1354525816d2cc228e40a08eb4914f180c2f88dc69113180c2f898210e5d20fe05897768ffb1b0417847cf87a61cca066c0cd05d11dc652d8f8b147e092c12481fd309628f411a8a55075e1dc411489c88ee3092c12481fd309628f47c58a3f0462266ca9084bf0b22374452788b50f2250c4b8d88e52aae290a3b5c3cf0e6f0924727473384921c9636082ea8d0721bc8d843678f9e0d9a333c24b04920f14a48441d834a1072315c0130462053cac0960b0182045a300c6510ad117f640096748bef064c3c5839905be222445345ef96522c8c2a78b248b9718f414594548ad3089c25c86c7080914ae3b587710ff50496a46812489a3433447d90ce899f1fbc3f087768987004c3cb879b0ccd12de31594a4883f088410f821d16c1107612582490f3a0eaa206c21f043a269a204c6d300db204c03644078026083c07980f7030a362c0c04405900e3eca201c5691e01074640996aa81032024539401380260744040856b243d0b9639d82e487f3165442541d183a2004c2b58fbe83a3004cc0081d100260fe42b590df00250fe600980810ad65edc497806b07f2265c5068a11044a2014486811f13ee12dc50043f98102004c2b597b700d6100c25b84cf07f226ec5608af92ff6536a201c08129563e221fcc081002615ac2028407096e493c92b925f158a126c4d641d18026022c2b597b682b319dc14a411f81c212eca689746821f02e414d9060804b19dc14b402192d624a200dc7e90f7d004e2e581d10c0217bc2fe84030bee1014261801313fa2904010810f15b227a457880250116006c0c6821f089e200c325811f0cea2be48ad81590d3a1b0451881b7877e1ba20acc6010bde17f420185f7080e5ed42488a3101620efc6f3411f8026101420185cb021e022c227864b0042006c4fe8a4113d2087c0e888ef010218042f785fd0bee283445483890d6e3f7481d96e0821f0744010801313fa290426180810036043c56889df0b225bf2087c0130042006c1138f7913fa290426185cb021e020401294a71242216408f87372ea6278208fc5cb0986004c4fe8a41004a008400d8227080a100c045844f0c96074439a841d12f5006e1188a690035008600989fd148203f426185cb021e07440408403080a10245438a8f139e2a2c2068a83100252047bc808b1246247c544844f120a244439a864b0a5625a44b8841f09361c9451040138986172c08781d1010200842fe8405080e102400985af023e05640db8983151e2a2c4d2840d058a20042c782251ef24cf499d91f710522a243438923123e1cd448289110a5a07bc2bd878507f106de00985af02b2047c2e581d1010200842fe95af0586133c0db89bb09a2154e3938547870a5e620dbc0130b5e047c0db8f05004217f4ad782c303320f2c3c983e10c0217bc11485471b22077c0b0872f27261efc18089a0836f004c2d7811f004217f4ad782c3099e089c0ac810f03a2163c7bc87370e4e36e20acc1a9021e2a1c1e58c668027130c2e58013004a2b444ef859115b10096012858f0b2a2792012c9e90b262bc2009c4c303a205640db8553021e172c5478fb70036074430080250bde100c00984090e5e05441c289088aa702044008829290208944c941b78b9607440408ad113be296456c41598b9607440408159081a06dc4ef855315b106de0db8159081a130c26589e503a2172c2618af10102154eb7e8fb7003514661e283f4836f043c7bc8737159a3de44d989e1031a05242e584d1044a248442c8403080e06dc05880b914521b04248440d8986043c5438a8b09963de454443f98e4e259c47e81d101020fe428c415983a205644918f79159a2784393840d1599056648f89111246259c47e89050986172c0e8808107f21cd4295815915b2263c4f48af112d2154c34187c70f0a1ccc28cc75d0a361464316860d00765262399c5cb15b2107639381d082b30744261815915a2279439384c315a2248c206c8fd01025c620acc733081a248c040890503a21cd429681ef123e24442bc857b0d06107428b8725100205640f481530a56248442c89670806101448e883f1bb2) (q (ReplayFast.packedGroup 6 0xbc450e86b723c5262e83082cb20a10bc617b81a904960924a4886b913160bc2177c2f729920bba444d4c905ed0bbe17b957d11120ebc444824b049252440d089a315222a3411186c9077612fc50e82ef2f9a0e141bb89ac91130bdc1258249292229f41da8889143d05660478158936f008c0088150936705244d742f7ac0e0bda34fd63928260bfa2b4c8031c722bea17cca7d0316274217bc2f70d825fd417bc69f04960924a4881a1048e26cc50e89c5145e062c1108569133646a41c882f905ee0c5450d898d2b12287a2b4c24b049252442b4498d8b6606841ee824b048e2024b1c88b5115a07ec4c6886693671a7c12582492922068414d8a8d04960924a4881a105360a7414f85690492478c125949111de44dc24184890d6e48b49148a91245e12e42d2469fab1226cc125824929221ccc34f8a1e93670b241258249292215a44d9488b8d922014a12888b1b4d1a7e34f91d0936709248e849b19556269c25d8a94935b29844bd8a9285df22cc49a88b5109a068412497c905de556a4cec3af13392696b1c9815137126864569411116a0f7406f82230e120d940fd42a3872e0a8c1cc499d86ee36c24cdc24b23fd265e6ee8a349327235c7e8498d8e625d6a4c5c0d913992626068971692f7092c1238e38923b033c47742ef8d3a0bba441c24b048e5222151c2a30c6116e605888828ad315a450e83c1139915a61da83b713890e360b1986285d32014363944d2b710a9e164801f049200447e1423981b25dda0acc24702b106860d08239054e59a44bd85b9097626244de42a784720684153824b048e0924b34966b27820c243f786c30fc21fa44de80dd041258841d594771346201412489a7044e0ba44cc83b123b244fc167980285d3269c11389a3133e16cc174838d07a626441bb94f508c316544d7438d87b6092c1238249253247bc4c591be85d30eb4444891c854f0684153966b0fde58843f082e928ee298a174c1a12cd6091c12482a705d2092c3f4830904120eac53e831524090ba6b7a966a854f08e411280fd0b6615a40d082a7048e092440482e913260e34454963908c259ac18487ef0d860374b10898d14cd0e36174824b049248141c691d893272624507898f848e5e92174c1a104720ba41258247049259ac9e083090fd25d7454845b9854e091c12493c115850ba64048225054e092c17494f72c721184540841d15761644b1a89d488c316346dd42e9854e09241d68461150216e450e82e905d602c434e95868b7309242dc958705a60b6489545b984920b4416b912a847308e40d082a7157e262457b86c70b72092c12382492cd259ac18489b912f61fbc3f087e901ba0824b1083ab14ea2a344c69477155526361ed824b048e09244038223240a47648d5898b871e0d8e1c8836106c651b24c4c24704924f022b4c1a1048e09249e085689307612c1ea49538e620dd22b4c1a1054e59a44c1856912f626f425d8ac28ad3091c139901710de36cc4c181a12cd61fbcb108249048e0c2406e96690ad226f45588a7910120df4a00806b306d15a64c18805048e405c325824b034259ac3f48249061208241d587ef2c4203743619669280244fc8d586ef00d6110413a89532ec615a4c1b889b154229f4bb48a6293070684b34827304720a9c1238abf15ee26e44bd9401227e46ac80b806b04f221bc6d994db1555260607098368ad308e40d082a7137226ac2b489a692f708e40d082a712f6229e45389b892f708e40d082a712e312fc25e8abe92d745548b08331215d24764d389a307662642454d52129ee229e25c89aa90cb46ec977827922d11f3e3e78aef13ce164c56a47cf8f9e278c2c789da8f9f16442ca8ace8d3f1a7c4e283b314391a7e1d883bf139913561c4865108091186125824907460e9410487e910c90e4e11185aa854f03e436f886484730684123824906120804a9441a1872627241538a191f1628fc0d0960714aa528c52341a183420a9c50c8f8b147e0e4c4e48a5b2a0222cc49a82392c0e2954230869d125e290c8c1899b017212fc83841a18a92177452a81a1148e15442a58a5d149619c434f41a18bba295435b880d072608e40d082a71f16007c3db8493148e15442a58a5d149661240b1824307aa10747b6439384721f3c1c982a714323e2c51f824b048e09242d79635147a08a4abe8a55101222a435b8497148e229c80985510a96297452586710d3e1d0426a961113ea10ec80148a78d6e203422188a72e761bda454d57d14aa296c0d088a907263e2c51f87cf07d222cc49a88ad1142092cb1a8a3d04720a9c50c891d0d3a1e944978a432832541c527899b0f16064c25f839920e20b3489f492f8d8e12e4be44461854e118450c491d854e286411c8461849247d211cc2a70022007c11c80db0f9e0e4c7c58a3f2ae22954404846110b222bc45483ec88c30a9c008801f0472036cab88a55139202c40d083931f16247211cc2392afa295211ccf8b147e033c4cd83930f9e068445483e9115a228445a884d049658d451e81c7047202c412395b9148650c45279619147205b4525846114b612fc5bf8a468f9f3e2c51f8227043e2954abe89c88473068412587b50d6e296c11c89c903a61f3c77b4239854e28647c58a3f0d6e296c0d087af091602c41c9801f002206a4a8080db116a08e442e8a55123b) (ReplayFast.packedGroup 6 0x16642d7820b2a0e1c5c61b81992ca51c5e5918c41101230341d896490f16064cc238c1f115a1b7c07c93bc8cb7318438b83cb186e066c2d7820b0cb62c8c11594ca8cb71e44a648c411012166460685af0416611c45a884d1dc202c4adc865a8e2f066c2d7820b2c81196ea0c8c4c8b3316bc10580d90cb5100eb638c4c84171174a648c4118aa1664405840318c2089c105858d0b1e317c3c890bb304650641d6869d0d6e313463186c70972600a105d4c9188216642018c61044e2024405814d029e08a422e85af1e0a1c5c2e7892b116e4fbc1bb8c2b07c605846ee8743295252d43bd8973043234cc6cd801b04151c5ea648c410806318411388091016152438b85d1125622dc9f783770ef61d0c61547178806318438b8c6303a21adca3e4717897e12e45919507189916662d78c65299231041c28c550e4e117497687172702317c2c785988e2f5324620838518aa1c9c22e944909d61c5cb1a9559252a30dc18a8c2a88bb11742ccd57d18c1117622e880b299231045028229029e05342cc837718560f8c0b08ddd29520944b4187932b5e066452d801312e60ae410c95312d8600b252dc25128a218f4016459984523cb49c08c5f08ba53246208723028216bc9f788b1113216641dd83af181a0f1c61b459986b20c4cb1a94a9186e1664615445da992310411385c31e5a4e0462f8c6518aa04942c7838508ba4de22ccc5992c31295607b802681970eac10c83012985030606080cb13c9294625f822529a5293e25e96ec90c321842124597ac5612042cb4a4d8fde1f843bc462b829a18aa43cc54b2f89196e1e981e28cb321e455145df8cb6177c32c43f38c7e6092009c01307e51afe00986be9497004c7774a498026362a336c0130cd907e600981f88dbb004c36e447f802611fa051c0130145291e00994a08347004c0d14a4580266072521c0132b6d29060099834947f004c6e541eb802607aa51ec013296128ee00998429473004cc0f4a358026558a516c01330bd28a6009964c944f004c56f40af802602ba512c0131d2d28860098f6480ef004c03b4a198026582a508c0132c25283600995809413004c9cf4a01802650d24fec0132bb525ce009897293ef004ca4549f58026506a4f6c01327c527a6009940482cb004c0b249e580264e0a4f0c0132709009e00980268c0b004c3024367916222b444d88a106cd277e19e91b493b7346489949d7848e46c24e9c33b2419273e066892907a627324e4c247049605b457280cd075a05846ee837515f61cc43ef87ef10061bdc3258dd915965b824bac61312e9270653a899f0976299a4ddc7e90dfd266e11182fc87f308841fc46018712180226ec4f909b9265e36491808ab7089c2ad4685adaa1a122d6c6030b590c7e301831e92a72024bcb491d9b5e398a477c5671bc922263c8971a90bf185c6df473784465f3202ec05d1de91cce00982f5034252b2392c4bd2a451a86110885e8d0b1a4c9df45b5870a5e2a2d6c7472ef116ae3898eca863f1d1c18f45a58a1e4d2a034c0f700d10e4610f9752871f537cb7b427b8042447489a827b201d0d86bb5913e853f094c18a91a4853b03341d681a10c06092c011801f0bfe091c1e883d3053e0d842d69507071e0a6c50f8a2f14461b34073869f04a6286c0b6839128de163414e43918496091c0b68a27145e180c2f885ff0bf2153c4cb438f86c2541c2d6824b2c6a03341e883ad0342091c53e8a8d15021b34073869f04a629840b695070c06008c00f85ff0b5e0a7635b80cf053a124a1b0c0cd07a60f441d681a1048e0d8450f899904460e0c1f488b5109a0e3c48a806b28010e3e06683d3101a55f451784bb29f6288a1b0c0cd03420f441259635053e0eb430182470536093453e89a32266088c1c180df07d222d442683610162074c08390a5299e0cfc8a586712ba10d8612482f78d6e47d2177c6130d410a7e12382492246468413a91ce853b11dca239380819b068412482ef053a568c066829d05de0bdc0d083dd0496091c2d786850d6e1cdc4dd95a90b6a064c14f899901be08941c780b10722288c36684bb2b7256cc4228153282222841ba870927d20d8450d4391aafe03321c7c2f70b5e033440686b70f821fa49fd801f0bfe453c1c78477282a12d421c8496871f033435b82f70b5e124a14fc0cd101a0bdc35b93fb0b5e007c2ff9507019e11dc24940cd853a0bbc17b829f071e03341c885a50b56287c50d8725145e58e445688a12caa066cb0c8a2a8e4b55c414f45ab85de0a7c48e82f68b4b16bc17b4391853e0bdc067824b048e0bdc2d7936906d90e3eada829f85ee532414f4363832658a214fc2490e4a0a7a178d23109f248a214fc2ef13360a7c14e81a107ba092c1238249133228cc50f80df0d92088c403950923a246a476e88ad071e0e4441d836310ce054c4a98a1a853f0a7417781a10492568a14ec2ef04960924a4881a11382268c3998a1d05e22a444448a7d226e478c47791d104461a742448483053e0a742d592290b4a48b2178c24b0492524417849c185ee092c1249491019e27043fe8a1c93830bdc06788ef05df0bdc17780cf05de0bdc2d793c92ca926b6077887a85df26b41d782ee8e6f203417b86850d6e4fec51542ef911226b41778737076a287a4ddc2f70d0a52dc51749ad84960924a4882ef05e3))) (q (ReplayFast.packedGroup 6 0x16cc1ee94f31be2025405e85250a9607ec0d5859b122e231c23296a1111502f606f86c9017a2544a08942505fe5a849ca93e0817b1b24b3886ef08ca4e54b444053803203340d089ab00a6269c1e883cf078a26444cc89a305363dd4449885d07f226ba029c9ab0032068400486c9019a0eb44549639044e600c45a88ad11662394a0889352b3e3dd44cb84570c1206444c880530b22268cb50829b118e24ea00cc1a1017a002400c82f50dc65e1c06683ad0c06008c0a183df07a20f3c1e2881113ce27544e289cd0b760d8c14d89e3300a1e442d084570ff620742c18535288d050e0d080bd01be002400c86c9019a0eb4124823b0286275454a83d3303259bc4d48a228477068406f86c9019a0eb41248aab13ce6064b3783d30d3a02c48fa8a2e8287068405e80df0012006436480cd075a55f44e88807303259bcc0a869d016222d447294f308ae16a424940bd80322644abe89b88033068417a80090dc65e1c00f801901f6050c15089ab1372268c11d8999031625fc0d481a10d9203341d6824b047a0f3c20689a7136e3dbc403954d07de26cc30488b5115a21744729411036a567cab08f750d0e18b405e93cb006a0c5c853423b831616ec0d086c9019a0eb414d98051eea203c22b888d2822228c4568951073237443e387830f16269c37689b507be08ec34e85a10b061fec40e87bb0a6a16aa150c00902860a84230821d0342037c2b4810b108a5044a1282f9143e0a6c53e42f9835206842dc829b151a26dc17c45b9aa3a28ba2b4c0b9145e547450f4461843a068406f80cd075a201cc0a8599144628bc2d48dba85f3180c12585f130023b22150c0cd079e00240d48147136e43240a48a9a828f068406f86c9019a0eb40a341bda1aa42fc19e90a4828f60642dc966e828724a41258249028628bcc2581fd2a51050e0048053043a068405c958b108e216400f81a90022036c06683ad0496092447b4053835203341d681a1003e092400883c9078a036c4cc89a7130a5532004c5d912e2014c004814312522a320a1c9cf02861dac4948a7c828703341d694f70b2a24a454240098286014c00489710bb2007c1248011037a0a840a389c50d6e37120a3c225019a0eb40d0814705f202e4ac59387116658e453e87932dcd051e06683ad0b22051ca7b8a1e8543068406683ad145e2a344f380b9083a0874ac58aef108e063442c87cf037506f602985d9019a06f41e28a8c837b00240a18053019a06f41e289cc837b08940d082a105f202e4ac5884710b2199c0de8595150906f606683ad037a052454242f9943a107451542a1819a051c1e28a1c828f089406683ad034202e442d958a8287014c00485d9019a26444dc89a3083a26d42c883c5019a0eb4a7b89a680a700244b885d9019a0eb44178053132226e43b589a708c253da029c82f12e21dac2b482250b66068406f882f071600244b880cd075a0f7411e86b911a20be44e88987152a5ddc058810b2b663d4c42288470542504446f885929ba567c0da8d6700a6051c0a1882491a3068406683ad101220fcaaa4569905e00244b885d9019a0eb41258247157e279c10e818b0ed62aac35c88d114ea235c2b489a491af091c12581a1043a234453a88b52af2054c1b648d18342037c06683ad06ee0fa445a884d107e042a417c00912e203341c5966707a90bde4418a1a801303341e889710bb203341d681a1001226ac4dc89a72c7222d4472959f08ae064606681a107960f4cb7189a3133259244da4009819a068446e8009157e0f2c1e98a8d145e0a6cc028f7508ae2234b7188a32cb22bba004c1a1019a0eb412488092aaa02c400483d305ee288a004c1a1019a0eb440495552c7222d44268915005622b4a0888e529ee5f14366959f2ac23dd4a6e8095001215d44f5882e801301441ff80cd075a58e445b8809044a16cc0d080df07ba08f4496852327c22344465800911ae5a840c8858f131a268453548dd819a0eb40d08a9507960f4c53e8a1f053660147ba8457111a5b8c451953d154920be03581a1048e567cab08f7529ba5a8446e882f28022a8a4f5d59f2ac23dd4c2296a11e82237211cc6bb047125c62ec897113d62b0c57b80cd075a06841e883cb07a62ac45488a332c720a6c9e94971937a176457b8ac3019a0eb44b88ab129ee165456d4971819a06841e783c514662a4405c8f4a904b209446b96a08bb317744de957d13d6087456180cd075a068400f80110bb2036c51980b92b1621149c3941111663dd414d8a91078a2ac44db83e920a20d1c82245d9901e17744de80cd079e2ac456d85a9046a15942ec8aff0a92157439383852f322ba247bd84b0312414447b9068914f25c44534a5d8d921012502c9e502fd25ce33586610c091c5e402950c880716f42dd8c5f18c20634404868b0806318c32dc56b3071166605c9552841716541058b98880712fc59184b9080508ae05686990585082eabe8973164608ac38b8c4d0cb6317c6308599181a16bc10594c91882510406781dd186e06241d89649183e1e2c113880907de22d4456892711420e6414c94f918c612e4502986092e71c5c626865b18be53246208c610b32303425d8973186e0ec4a7b8a058b1e31524b9c717189a038463084bb299231042cc8c0d101216bc10583cb03c602c41dd95528e2f196c62f94c918c2) (q (ReplayFast.packedGroup 6 0xa6e3a18ddd0efe18f4a98826d03064d9c9d54159901a573a0a3c6ad0d6a181208fc6af0d7a28ea05bc4bb097a360204bc8331f8d007eb188ddd26d500460c4878307550006000801f0da638d405b8097003e004412582470fbe206c1b78146816f0004204801e812f007c12386752d09014e3c896e8803f007c029898f048e1a0c4ca4053803e004412594a9012e267a00fc24b048e007c05b8053291229ea029c24b048e522414d801100a602dc00f80cd075a06841238a6314f2051c111838507d209cc459808f126a047c148804f02b2192c4cb429b816e00444418a792a3a29d425f829a816f004404bc09700a6092c05b429b849608f69029267067a44fa0acc1050022014c0008499019a092c0118159229644cc828833f27ae42920acc02f00e620c441c8821118a5b246e18159067a480c21c920082b3495421c924a828f309404b401f82b2007a05bc35f24220d24899401f802236cc029824b295206840a39801003e094c05b8a78828f068406f80cd075a0a6c1298a6314f2088c11e86c9028e58bc832966f05aa286a14dc1a101be03341d689fb141e088c11e86c9028e58bc832966f05aa27c2029c24b048e014a11ec38306ee27e208fc24b0011025e1258019a44e44d419e91fc802300040088019019a0eb40d08249023e1ed411e8097141e26544fd88072aaa051c0588ec2812f08f408f80cd0f6e00640d0824b048e275c325886f0ed2159471c809714ea29e44cf8819044a1b241c18404847b047c06687b5079e0f4415389f113ae21bc4bd8097143508e689f95d5247d0646112810a8287201437740198c0617c400c98010e5d006600c811f848e5a1430185f10cee1cba00cc24b048e006400f89d710de1da41b7809714f2267c05bc4bf14e9025e0d082472bcd007e5078995097e282a00cc00100231b4c06687b501350026807961f2035000600880010032002400f85dd2cce26c2029d1a513be447200fcac3156212eca8e8af680230064004800100222b0c25d960715ed004600c8001002252dc029829d003d014e0088097296e00640d080df019a0eb41e5805314462afc5409639053622b433a94112a0a39e2029c011019a000400c8097079652dc0d08223075a180c2f885ff0bf212ec5188a8d0536014c7ba87c71006223405b88a312f60e5418a89c0812f08e4008401f941612ec4ff40118032000406683ad0022007c35d8097097658e445a955d10ba27fc1c197770df602c432586711ace2b1c55d841d150220343c885a316d21eec2e287232f45025e00880010032177435d81a1044603341d68abf0d9a5574505838307d23ccc458825312ce27244e0401f803200044ea84bb0bba279a008c3e700320004066824b003e092400883d501b6612c0fe809713aa12eca9489e6812f092412583e7019a0f54c2581fd0312007c2ff841d08ee008c00895290d6e124c2c687b702a2025c5178ad5017205248214097819a0eb425d88091fd2288a00cc9af135600244de80cd0342581c4dc80190ed60f141e889991346264414d83f92d3e3dd200cc0011356581c4dc8009137a1adc4d880970032268a04bc22710121adc06683ad00a626641e989910b2a062c41f8de680a703341d681a105364f4c1f74019819a007c124801107960f247e1899880130004b0388a6800303341d681a100121b2400c805301be02f400098192cde58e434f88b5115a22cc4269411126a2454a1289970056013c34082d5012d02f611280df100a1b2447388df2b2a22544278951284a0bfc086810b2ce21bbc027802b0d02025e304827f0d4e252c41b8072800300240298143003208940d088050b661b24a798df1017a0d8c000912f29d215d42bb82f8800306841b2845908b60ffc06f823d0002507c5288e931ada247c01580510c1218b448886a72796250c3c2809709ae15ea000c1a106ca08942c885750aee0004adc8191270e2494b81400187fe08940d080df100a16cc36480cd075a0f7400089192e06047c304891f27ee00ac02894111142219c70382a305fd000620d88050b66068436483dd0496091c2a480010dde4e744ac89510e62148cabc941102a60a8417f40018c96182431689d72746250c4a589451042210441196930cae00042a7842686cb116c11280df100a1b24a128f5311265044493884d12a238b408696710dde00ac3048f2086c715b400c8053044a002440285b30342180c0118249121a56ac2e885750aee15bc0c882f905b60b54276912c85f3152420d81a10d920f7412582471e6a1bb4ad889590e62148cabc815305430d941ba854514dd064611281a101be20142d986c907ba56e417495b3108a192c292941110ce275c17f83650cb102f60298009028653cc00c82250342037c40286c9017a224c4ac942505fe59c4377862f0c9618240c896a10476236446a890d2b56246c41185d113ae166c2a886568323068406f86c911260bfc6f88055284a53cc04c880512b259c4377860907fe064411dcdbd11b65a820c8c1a903421b2440289590dde1824325868111260bfc2d983dd0496007c11e801105920b5416780db1056414c4eb870b0c6221a20a1c0cd03422a541e783d1078a288c4ea890b150102f611281a101be0334426810b017a2a541e783d1144602e44ea40bd844a037c426810b021a201449385d1305e) (ReplayFast.packedGroup 6 0x16343df83c51a5e1b0465b86b71b0216f46bd83ad0d3a1fd410b80b92bf217dc3788cee83271a7406787eb0fc616343df85bb0d6e36042de85c11aba1b1c1d6819322364d340f38b77016e37c4a0386ea83cf1f8c11b41938b761adc6c085bd1af615d42bb856f0c96079c6cb86e71b56094432585c10b76357436385bf1aee16c4117819310d207a4483853083cf17042dd8d5d019e1adc6c086c70fd61f8c2c687bf075a1a742de9549269a0f140f383d91a5d079e11785c10b763574363869d0fc616c43f895b10ffe079a117c5bf0b7635dc3f187f10e6a079e3bc8d82832717042dd8d5d0d8e16fc6bb82130b621fc424e86e72c060dcc6874145819e3f240f38e090b761b040a28beb196e02e40c98b7683cf3a141a9833d1c865dcc79441938b1a085c1028e09091e045c0d7860a828b1adc0a28591081a3ed20a2c6b7019e17045f68bdd09723ed2073c6c709722014a7994071b4d033e0a280cf01ce3f2417c83531d09039e2c6820d040a079c0ee80cf0fc61fac24187ba819f051417c858d041a08140f381dd1e1a033c27e85131f7211f47c040cf845e1ed42c6820d040a079c0ee822f05f2033c05880e70b820a9c1b182cd0812064c7ea83d116b60bbe25d8d36832702c41b185c1059e0eb41e583d11a3e2d6c69b878b03260e64b8795b8859b1634106820503ce0774153814505f23a1474f8e5708fa17ac2fd8e871cf61cbc2e2803b0c261d4474884130ee622f4785802d1cde208c2b98eda854f051417c858d041a08140f381dd019e02c411783ad035216ec2de85c116ee35746bd859d07960f4448d8d2f1a8625243c581931b0e0e547428e9f1cae11f433d82ef1cf5051620e8145054e107416684570b1a083410281e703ba033c2de85c106de356c5ba84bb1d0d0a9e20e82cd05f216ec2de8d7b0ade11640a282a6859b0be427e84cd05f20b347d64459883a115c786836e884f01347c3441d884e0be427e85150839109e2c6820d040a079c0ee80cf016208bc2dd85bd084e0d8c6bd442785f215bc1a9841d868e3d647868f4c88130eb41a3833b117222d4456884d11424fa420495b907962d52204c3cb1a510e561d68b77068e0cec1e583d11a5e350c1cb82232c8e0fa21b1c3ad0b7a17046ad8b7501c212ec1e88d411012554a17cc1e71c5d05f61098205089205f2166c58d041a08140f381dd0b7e16f4717851509fa144c7f38f931c0a139c99c847d0912111479d87031f62110c7e48fd71ffe378c12283fd00a23c2c33f849b0c1215cc43042a380fa009a0f3c22f03a60be420480e7045e074c0f3858d23ea5a6424941e7845e0f4407381e71e32074c1d685bd0b821a7435b82cd1ab6350420682a31af90b3677d8e671bee15bc1668ebd1de10be62c6836283cf16fc2dd82f91aee16f46bd85c11aba3c6411781d301ce16343f587e307960f446978d430f160e543dd86b71b02079c363880719de227c68785bb0fe25a8c62c824d070639ba1cac7b507290be678c822f03a605041e584090176383c27d82f91bf5102678c822f03a6039c2c6841d09e213ec27c8427088610247c944279c263fcc3da8ff105b6515a20ecf19045e074c0738e0f083a3f6c2838fe70f6a5b447f2441d9e3216342218f810a223f9c204c7b5092d0fb62888f8085f3050405d8deb1c420cbcb418df881cf10241f680e7045e0eb42c687f50fd61f8c2dd8205041a17040ee80b1019e036459d8caf05f20f446518d8719961adc3dd8f0d1c9214242898fdb1f02110c73c440981ce08bc78c83d305f23bea1ffc7730175039e1f6822f0b7a163c1ff80e707a60f4465043ff8b7e16f41e98cbc81cf0fb42a588090b1e08bc1d685bd07a6039c6648727070a280a073c5bd0b8232b43fa80e72b1e12e40368cc681cf16f42e08cad0fe20ddc1c18c87181e54d4b51825118f6039c366869e87db08bc2de83ed07a632d21f6c22f07a60eb41e88c9d0b7e32cc2dd83ff10120f2c649878b044e0fb464282130fe20dc4189964b27d10ffe1e98cb685f316ec2df85bd197e33142658cb6845f1634102820d03c21fac3f187c1091208bc73d8f5f06823d0a117c58d040a08340ef87eb0fc607843e084890352595478c84830d6e0ffc058869d045e102417c840509f210342b7836f1ec60d047a3440d8b7a1704b578d5a881316f42e08fb51efa3f342b784f91ab635f4ac38b74845f08342c6820503c21fac3f187c10912120c0ef8f190b7616f41178fb51efa3f342b784f91af508be0d4820d0b1a595410281df1e3207843f587e30f82120c35b848907fe0be420284091f0a13e411744098b1a081410681df0fd61f8c3df81e10f8203642dd82f90d7a16f43b994212c620e9c64a8ede880b3c647c08fdb1d1a186c01e8411087a11244628f4d1f3a373c41c8051050201ca1ffc58d0a920ffc2e2822f09e214147c0422f8fc616ec2e08d81045e12f46ae43ff9f6a3df47e68e870c3600f4282856f3056104a1f6c73b06ee0c54bd483ec872b0e541ff96991da23a7c16a8e6087ff2dac16d836e872b387c6f58e0f059e15bc5fb436f9d0a15bc74643659f7a15bc7ed41458b7e16f478c8e052fc205121b1c205041a07746fb814101750be63f587e3028202ec72d96a71bed0a9e7f383531d190a8e36382a1844e600a117cb77045e2c3214ec5512901)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12416d978f1f2507a60f4822f1e75052e05d82130fe200b430f814b0ee605f4b9e82a68297084c102814b028206020a5c0bb005a1fc410982f906e618f4b97861f06e21c54302801f1e0a3c343f585bf040a08340a58e911d1a389c2b887b702625a0c3d985211cea5a341d48e9f1bd60acc16e8c0d051606120a5c5bf0b821fc410982f906e652bc1b880bb005a187c1a0835f003e3c1478687e30b7e08143f887b707ea052c7b48f611ece58c4290845d1882100c5cc435f8fe2084c17c8371017600b430f86772c610be61098205059b0a9c0c040bb8176052c00f8f050f6e046e08d8ea30696389a08dc3470692396205dc7f1042609441b98241003e3c143f18f19054e07a405d811b0ef210f422182cd06920d047f38f3b1f623e4c7b9840102625854319861b0f720c9c1cd8fff0e063b4c34082cf27950b3615381e9003e3c1478c8e8d1d4639ac73d83450262585427f8e752d1a0e2c1cd87b91bd6398443f8e9e8237007c78280bb0fe2084c1288373054e07a40bc811b1d4639ac1a281312c2a39d4b46839b0f7237ac7308e9f07920f1416a96cc82371fc4109825106e6007c782834906823cec6f18f7302625854027802f0f725a341c5839b00e63ffc7108ed310624e5c74040bb8fe2084c1288373054e0a843f8821304a20dcc15381e91e3202ec1668e8d1d4613d43ac8213040a06142208e7f02362334a1942cd803e3c14109820506920d0479d8f730262075c0a88041030902ee3f8821304a20dcc15381e9003e3c140a080bb059a0d24710974f1e750b360a080bb003e3c146f5974f1cd50a9e00f8f0526d61edc7638e6b065a39d2150cff306923a4211bc78104dd052e0a58f1b1c6e0d0471d414b9cde052c713422f869239aa0f4c333065e3a8a0f3c63b0869064e74883471c99046e29093e0822f04142f240e78e061c142778e8c819f2f1468685911a1d007e067801f01ce00b408d9573022d046e08d8f0a819f039c00f802d1e16064c13c8e66803f007c07380cf0fc616ec10285bd07ee4d340f3877303d20e1476c42178cca18120f3c1e7022e084c102967e83d3007c06785bb093d079e00f80cf0fc616ec10285bd07ee4d341c18ed88327023c08bc01f019e16ec2de8116816f02dc6ae414597d62f9c2a78bee8237094478b827f1b51045e5cb8c590b22315a00fc145003e110c2238eaa803f039c0a2811709e213f408d80cf03d23c342dd85bd1e1602ec717804902a24f3400e801f1fe2384c23e8fcf06ca1b945fc8d8e803f00b412887f10426189c00f83750b7a170422284370ad60a4c8c2872f0bf611dc0c981e706be3d1c7a4849b1e89079e7948f2b09363c9a0c9c5bf0b7a30ac2658c2c828b14a408bc0e71e1a045c7c085130a0a39247ed8f4d02f2373c2028f0b005a3cf4952411781ce3c3406781171c9201240a881311e5e3d341978e8c822f039c06781e91e1a3e942228dcf1f9a045c707847d1f72126c21b8f9c822f085c2dd82050b7a02c40d78105022e2c442c78b0e8237033c0f480e71e1a046c0a28f81091211ec7078fb91f9a126c7ce8439017610dc7d2414581ce1ed4786811b1ece1b0431180cf0fd61f8c102820d0a2614147248fdb07ea05140c983a7201258c41ff8e0e832716ec2de97bf0b1e1654bec8baf07622f320a2c7e3040a039c3da8f0d0236144c72483f50d823a347b386af019e1fac2dd820d0b7a007409883a7058a5efc766858f0b2a0b2c5d7411b81ce1ed406781e909fa13c427c811b028a38bc09881931d8e39ea0c9c489032602ec21c84431f7a3f3c24d8fa0828b13f427c811b09e2033c0f480e7028a12240c980bb087214ec7238e43093638fa0c9ce130886396a0a2c4fd09f2046c36080e70f6a033c2de8f5f1ef638f42b78e7b028a4024700414585ae06cc5d7411b8d82039c3da80cf0fd60834b4c848308f60ea47628f5f1c7a3804b4182d10366417479140e78b1a1fac3f185bf0b7a17043dd8145304e11ec00e84e901ce046c7f384f91f25046e27d83ec81cf1f8c3f5858d0f7605142e0848308ae1a7435b82170b7608142de81931af6356c6be80e702362dd20c9c0cf0fc61fac2c687bb0d6e1b040a284570b82120c0c982170b7608142c88d5d196e08bc05b81e6845f085c2dd82051c1602e40f3c11b16ed064e34e82170b7608142e08beb17ba2fb4073811b1619051606781450326079c11781e983d2164c11b41e79f9213ec0f342378b7616f42e08bdf0b2a35aa117c49b045e13ec27884f91f623fcc21b8f9283cf3ee478c81e6845f08bc283851103ce3c647ed8f9d086e3e02117cfe726723ec20f4c5bb0b7a17045f0858f17bd064e0c98fcd1e323f5c0f3c5151c5d064e27d8fd6828b1a74067858d0fd61f8c2dd85bd0b821efc35b83ad028a064c5f58bdd17d22fb42ba857709721b1c150934d078a2f241ec85c117ba1b1c2dd8beb097220142df8be7042616c43f886ed2b62254439d88a1178a57c41cb41938fd61f8c2c680cf0f7e0eb435b869d0b7616f42e081930b2208846ad840d1afa1b1cc01934d100a16f42df8d7503ce256449385d30a9e36cc6bf41e78b7a17046ad86c7100a1bb20c9c7eb0fc616343df83ad0d6e1a742dd85bd0b8235746bd8d810aea15dc36381930936079caa48d4283cf16ec0f481e716ed07a62dd87eb0fc6) (ReplayFast.packedGroup 6 0xb6c840476da42644d416c922489871db440982492d3a130c24f86971bbd2706708904e937b474c9244467811a19d47c786750df654fc233808d0cea5b724ddd1350596473a4dcd13f059647624c5d65b13160b5c16891229237484c83582d722691ace35586b313d2246a49bc937226e41b416d9238807700ec85249b786e226d43ef87ef26f9182eb77860b069244122e3c09f0b8d26d644a837093672254aac49b1841e08042d58449030126be05496ce93570e6c19285fb1bbd26a634d8604934f107414649a581520b124d1c02d1fb126867f584e328c51e6e3cd879712e5196632c9484933f01e4aa84999808a060a03bc077143252ea4cac7ff0ec9264630b861b2faa467a20ec63d0839263e0c68d22931b0c0c14649878fde1f843bd4985949237241f6497f8c76616a108c7f3042215124bdc69b014525e63cb83aa92e31f9c4b8477794761dda4b8c69b1129205e40686f88197205c065495f8d7a1abc44a495588da21ea3eec7dd1375254684d8757213d252e00e80fa805b049401649498af609a249dc365083924b67d7832692535c14273491b912a0b3248bc3e506164e8402f8906921b017c137490b90161032483c36504dd23de1668365112a09ba473c5130add23762b7851726691d266d687490c091a2e3458d5491b708cc204406187ca0fcc03048d996ce12e45bb48d78afe5a3a468c3ed288d23368428755210d1c060ec8700917351ac24648a9ac9e5a3a453c8a70a26145496248a7a586145c97648a38a22438a44fd0e325da140c96d48958e961d1c302488d88fe222e0d185888d2b1a54166488388b21cba277c22909dd21fe160830a90df1a3c30248618152172242dc7a50f5e0b32427c203042a047241fc0a501f5206640c883f26461d6498c483f8eae1d6c98e482f8452076a412cdc1127920760b881770431206695e92b90eaa4ad23fdc251049e0ffc1b584ed0c091fe640587bc8feb082410081de8fe31f9c3ee877887eb02841fa95f486a342a41a8916a8b2f028434c943b0b2e11da3f5cda309890fd605083950396018c1fa47e3845223e23e7d2bd06a64362190c3210c091efe07695328f2b28ec1af478b8f5211623c0c04f12e91dc68b8849b22dd1daeba08a208e370d2c8be470b9dce1df43118a3a8e07290c10c46f18262009a373c54b1052571cbdd45ff8bfe276a366c80b13d21eea35cc6c71edd1a961a3834b22951a7e4f293c28d170dec6824689a2964dcc9414683a6a64992333c1a30b0d19663d284028c631f7c3f786fc8c170d1c1a5918a8bff0d4c70645f9a3aa494a2fbd14523be0b3c93d45f1a3e248922a0c9e10a8117963f987e50ef5029e05580a70809052e367814a8bc70ffc19345d98d2a11da261c3e109860b322e0c2d90b7f0b5c84e45bd8b7a0d1c19790d68b7b437419d92888b770d0419791fe8b731dec39e83268b67208c2ef45b180c23ac2233c48308cd0ec61d897c48b570804ab345a187c6058410c429b8e8615ac4058ea70ef61984335867700260d7c36c829a8b3b08c407682188b37028cb9243118e660c422bdc06300be086208bc031022d016602c807900ae0e522bbc4090aeb070410c45738e82158c3bd457186ee22e22b7c56f0ae2443c28890f08ae313e427d90f88adf5f3c88a45698f260f143df453b81f251d2298c0a9043114ae181977c81971d042af877e803f007c06543f3803e0fca294c01f0a55148e00f985889df007c73e44ed803e1a2226bc01f1dc5133600f8d9a893f007c352449d803e2d5a0f6c01f03d9071600f81c488cb007cbe84463803e615a230c01f1dd5117600f8a38813f007c04f445b803e1c6a22cc01f3099107600f9358881b007cc2e4409803e3f7a202c01f2761100e00f8fc087ff007cace43f7803e34ca1fac01f14110fb600f8d8c87a3007c4fe4399803e521a183c01f060d0e5600f939286df007c4aa4365803e51421b1c01f12f10d7e00f89f485f3007c9d4412d803e04b2166c01f0ff5086600f8218854f3d44bef402d805a3172150c21f07661e54a4e422f843e0ef43b883908427178c231420d80b60a2ca954205897e313a0f4c18d0d15064e226863b0cf105f62f6867882971ab437e411b8bea1cba073c2db2f1d02ee27995d4803f007c76c402d9d1e31b200fc0bb01ce007c785827d0059007e00f817d0236064a00fc0e70c3e02ec139801f1e0a1fe43f582130fc608343f882a70f6e5cbc1b883730e2a5a0cb188a5b0c0a0ea43b982b90535046e2a480e7042608143f8811b04a20dcc166411b81ce084c102802d0c3e060407380bb04e6007c78287f90fd6084c3f1820d0fe20a9c3db972f06e20dcc38a96312d06296c302829b05720ea2073c11b03d2039c02080bb07060e1c3f887e3026205e43bd82a1003e3c143f185bb0b7e08140a881d707ea351c6a6854b1aa9039e08d81e9026202ec1c3801f1e0a052c75183451cea075c0a880290092039a0a5c3490502378a073cf191d1a3a8c73d80e709fe257a05dc01f1e0a02ec0a5811b1e3207a4098822f1d1a3a8c2b883451cea075c17c817902a236a4014804900a239ec03984ff2c7d0be60a5811b045e3a8c05d85711e323a3410987e30b7e08143f882a10ef614843ac967f18c908be0a5811b03d204c41a483411ee6007c78281d70f725a340a88fff1c42)) (q (ReplayFast.packedGroup 6 0x12ec6544a3183fe076a1facf3907e90a6e1f1829a80b3005402c4599877e16622a9c54d0aa50ba625c82e8880f0804203445d84521172517c3bb2e71286e3ef8a1a8e030b8438049ab85c226aa2d8c6470b611dae379876a817b12fc05e4a11948228fa315c08d142115a63158ed6853b20442b4414790020a72010c021028d28ae25e94f280430084000408dacd20002043c08700fe0234000802686cb09441b2442f885e60b2511c4bd1ba9287e1df8fe88f9b0b6c3e64423876e108a50ec2271b712866114942886a7430489a8353244d27fe1298f328d0f493c8ee925f24ae1a1c8d649f5869a0d3c87249e1984a281a4e8d13924920b6c83749b7a14a434c16d90448643028417096bd004e06760ce8320936b431489c833b24010d76037800106b926a689a90c1067647f2305c60b2cc9026604c8490827f1c5409f416586e25cbc0b2499f936a091c1b648e789fa239c99748dd93ee103237fd4490b1519ceb978a3486cf0c540c583668bcb1e5400985e48643033419083a88cb704e410c462b849e09d473145438a860ef41db8d248a872f641d78bce80df022c037432185660c841d344e393c2150a267ca1928550d764fb89a885ef203452586f90d9e004c26740a981520b1a068c7351bb1022601184e280ef4cd446e949b0add008601080d12f4101bebba802180de08c401080892fc60584ba594bb023203a40228077026218ac4db406f8042022417b82311a2a01bcb6688130ce60d7414a402180de008468a8c0705ee1bfc32d8749870a305232dc7430cb51bfe010806f1a2a301c17b846786ee300a17bc46705ed18ae35686312ab10bde01082f700de30544f897330c9608c404585dd2ebe54cc4d8899f18223034315854f171a27ec60546b3871a058c2b1844103090d76a6386ff06ba5d8232ec7411d4d17fe339880d0dfe1bec3688a4d147a1ed406644c38e920b321aec251049e016caeb857a85ef19c437d971709122742089c3e3101a1acc37e4111828217fa010c2730116130c010863d1c2a0442076ce150225008604584c3123a3454076806f004227d41ae82f704625c5ca9989b12e6a267c04f80450de20db2010c02122690446128824f0462575c088413f8e2604fa261c08b297a28741398833011627fa076c23104e6287c511865d01da1b54a6240ed811609cc50f8a230cba38549cd8a2b29f203b426181149457288c32e8a1f04e608c4a624a238116273a50fc671143b022c8c24a1b848e1f9c44a836294331f9c3a4477794761ddc3cf82cc94170e1c1c18ca68cab321464e865518ed28262bd826c940719a430249ff9f1e113a4fecc8904a631f24fdc8010e4e443414e49f988b257424f1c7e90f810a1e4f1828722f20a0481b428785060a1c80849e3a572457c142902e92f71f9c4bd416d82da278c666854d197d278e4f1854b198505b665d816d196d27d6bf88ca706fa32324f5c5490a9e209c60649e784a209ac1b2c24f06c9278e2a8816d8a9e32ca04bc09702d90ee668f83b917a501be35b806e93bf474491791a924561a1c9164585834616124edd7d92699178e1d4819d0bc60e924ebd1af24c2477c92c868724a12746045856b08a9273e15393c49333118cc2d8604930b09d48e544dda42a486491091fd243a137489a48f3984e0dfc61e48bda27e43241a3921a8fd744fc8d5827524351efe89c924b067a48023c0c3e1043118ce8e7921b234e4864343921680df01bc37d461b808a10222e0cb9f17220dfc5ca406580ca058c21a459da3ce457c16792ba8b0354bc88e44c7a12a462416b930c898b416c2e0908e87f7416416c908c813311dc2c0849680f302ac0d1847680e32664513406f80f24524037846700e21efc419407181fa01e403784390882492481591b30c3609dcb72406f80f2494cb8b914924ca1b8c07e8071088e40ac017805108fa496c24d84c500de23ca038c079249201c43df846707f501c603c926501fa1b8c16491491b8622f447584c50936496c46288390c3600f49d291b304560154038863280f3026403c846729f20feea958017002a002c1238076822708c4088c59d2989026603c82c92e2e0284b79809a80f30fecb8b80790872044408991230d0211f404c43fb80f210e4088836102274e9416486e301fa08ac89e913f223a044c89d4111859e01e421c97170dc603f40888361234217e4089847d23ad044603c84470c62213cb8b93a505920dbc788407980f20fec08880fd137a1e0488e4079822226f408880790c26131c319d7170dc603f4be984491fb212042fb85050b8a3992263c3fb022201e489491232fa6110404c43fb822226f408880fd13a20b3c08883fb088240621fdd71702220b3c8d080790dc6370c80c80fd117a23ac26384490bf2477408985c523ae12042fb423f988a0efc5cd41139d66126c3f54111ae2e0b249d2969d1e2218c41b7407986c244fcb8b82c9274a5a2c788867b00f203f481191ab04ee013cb36923e80f3028412480b1007e044c088844100f244fc91f91ab249a273c013823f1b8618541fd86330736261445d85e7240a1c3492e4099a23a17e404c913c8d0f1a1c04cc099093639b475949d5a3d60b2c95d49d1859e46844de804f04ee59b24e7d13f245e0b64932412d93ca009c09681808b7f4c6c2df9194939b0b5c84449c985b2) (q (ReplayFast.packedGroup 6 0x2bd407681632736092433585ef0d2e10ba160c671022703b47c581130582505ca42949f0c7254d41fa4113858201bc3798001061a197c089430d9f1603b418683f5805a309490f430d85821bcc37a861d02c6502c4bf820300de000401086ad08b50b061608f8b01da0c341cad39b02c2058c267430d872a0b047c581830c962bd40768881061a4d9c1fa91f5123a2be21fac64b01620fd44d18c11182a30346098b1705d2153c48c8c0929be30021fac17d104e4ed458993a0861b3e2c1ca82c10c962bd407688d7099e502c10d82030452588c186830913c2304460a8c071806304c58b8c01097e0dfc52e439585822bd407686e329c20e541fa91f5182230544f591dd24ea450c32c907487eb2bd41ca936703060fd456ec6312a690e567c582c10dc603b4267839523ea30546038c0306fe489489a906b239e196634087cc899f27846088c15180e300c606837f0a9e487a1cac183008a2bd403781632816080c1ca801d281608a456e42c195ea220412484cf02fa2c7c5719417290a5a6c51082c1061e18e432c963d2a6a512c00e8326963f092457a8183022a4e6c02280a113c92b8e2678f8b0306192c57a80ed1636235c9b3891d15c62be66088c15180e30345c6854f0b6b1cd42da4ae3805a40fa48ec161293e19e430f85ee91af3e2c0768af9293e19e4310891d182a301c601837f15d917bea8882051511133e124865f0cd217bc1f18161099e1a3c37a86f30c0a0ffc4cf44cf8bde133c0c18af500de2c6c7c5936700de03b431888d715c655622f7c06f03062bd458d84cf1f1603b4612921f203a41ac90d81050bdd2be67c58af89637092402280a12d3a27941ca4af981da247446bcc11182a303458b854f1e7d133e037818315ea502c10182292bee235c334865f04921a3c37a86f30c0a116e22d84ce91af058ca8886310a8a50ac21c88d695eb0804a6a4af396362ca20f4c80503d10fd6037962307ea5384a9540ed939e03b457a4ae3926e2adc1ea40ed84f618f470a8185045203b400b800b15bb05440c1491d984a17c2076c27b123a091cc29952b01da52a43358add15e6261a56ec7430c7a091c1af482da6ca2b74571923a81db09eca9598530c7a38540c282011102060c58f817d282e2be407693a129be1fbcaac8b1323ea2dac0c1882d092238c424b4b138fd24f64bca40ed84f618f458f86790c3e2be45898881123a03b4a0b817d30a638540c2820103060fd45ab8b6896d73f1c0b64b698306124424b8e31275a05b25abc5f113a21a243ac850b0706351a58fc27b0c7a54ac36a9853048e044a589c9cf046606140af93eb30a609ea587c2cd08061b8257acaf5243d2c0625a80f72a552bfe89f90230502486a57ed42f24352bee201860495f31884a3f474f859a0fcc3a74af7ae6e24ca56cc2d305b244924eac61f0cf125ce4b986978d261a5c17c49cd93aa45a2476c8ed15b227348b449c990661132476cad9139223b2562c45715892336466908a95eb4094140914295e71c545004af18cd61da41af4aef877651ba0b5c82704d220cc135816b30b52bae36494e895d302e46b34ae7866644ca572cebf22ea0d148cb47cf8f9e457a571c349226d2b868b192b5069e4b9a56fc13506512b769b2921295b342048af82db25752b5651284ae95a331b425f8b288b7f2fac6a183b31a5d131619d929685bb16fc16e84c4959f4a6419d90e6898f464485642ef96b60bbc6a142dd85ba38ca1fdc4c707f60b6c16e9172959b32744b08cb6959718743308794959312e47c64ac79c961bda562c18d0af1063e215818e958712ec64d4a31840e28c2473c8e7244516062c091b28cb31ebc32c41cf8dca434a0e3c1cf038e0862546d25f151a49ca4b8c7ef12e12b0619b91fc8cb7575489a4135826a196a473c6e5244915be3f987e50efd01de03b856f0a2a239a55fc79308052af63078eb69577431427c90ca8f035e0c38a8139026a1e04192433fa182489c19f91fc95730d3455a4ab7a3ea0e6c49b4ab5867647fa3bcc80b0ef12ace3da958895631b0417682f307925ae2557c347066244ca555c17d2ba12a9646b82ec9547143486043538d4a0d4a550d74108b11a56348869495372fb458684bf17d513a627493f2952b316462d84bf164129ae1648a6a952711a4bf04a918bb23db42064a8f8afe13a2546c6e524e91a9635290a506924352545d3f309d60442544d13f24ce0d2490d4907881a241a543d143150b2acc9044a838e5a0d7a540c4b1095e593c100820f2f1129f6bd3832894e729cc59a41bd94b612aa088c11103792666a87899894f73ba4b274a79a13206b48884265855e0992525c03d149529de3a5953094eb489490d86e5244529ce65b84bf197129be53796b88e431fbc3f48721144929c66088b17097e304a537c4752d1d29b659684bf191129ae11591f491af124446b849682fb17d40be4a67a44e430428b921494cb485486085012439298ea728a6324861444938477790161dda531c50b0a0e491247dc8fb09a2143c93e4a6196b6149c5bb4a5fa35e49e413c914494b747ccbe392230eaa489a527cbe3162612ec5fd4205963e3aec58f8a4f0409293651284b4949700dc828426584ca181251fc3890955025e9d6871f012d28f64198647071d28e68a1907505ae48ca4e9d0d113a6451a51accb7166a) (ReplayFast.packedGroup 6 0x2662488e5d01320ea21cacb1509762f921b7c9cd15b21672044c6fb0bba0222160c65b24290566745983e8113022431e8e15030a08a46da8af5030603049d5952b04de19a4a7082af0daa01bc0008159136620341ff4265a6de0b045be854d17110566037800104ca5382044c6710112599c0ac921e811309ec04484390c625844016415995ba3092044c27b0cd220346da8183018218c40ac844d274e0dbcbc9802d285602248048aa4861b25e417083a685970b0415ec4bb057a15442a58d68858315442a58b80857b1f2c25d854f1ab1099e955978f22bd082e968875525a5045640787b90ba9044e1b28a0881db14f446840c39376484a060c6291102060c0768db50226030c105811504ce0304066877d0c4650b474c877712161a3c9b5943f05b9099e3da877c8183099c9cd815d0186044c08a877d0c46060c74c8db5019a1ddc347898b01824022133c0c3022604543be86231d3236d400086af0eed06ce356870a822b082c08980ed022a30446038c15036603f49cd816102c6300c606837f0a9e40c49718f5722c506ce0768115182a082c6038c11162e099c0d98b8c84cf03b408a8c150416301c6da8af511021f8c6068553181506ceba28c0a822b099c0d980c302262bd407687b90f6a045424482c084cf03b40d9939b02c600b458f923323ba0b2c8a141b3841636d457a80ed110206cc06182670f6a0eb4105811301da0af452d8c6d173e312462e8b290bde31ba160ca5b14c63172133c20b1b6a2bd407688810366082c061811301da099c0b082bd085e188cb1886af133d099e105811301da099c21782bd8d6e030a133c0010416030c6da80ed030622043d4879f0c461ecc9b583a70d5e099c016921f24e248ccbff85c10b2a0efc1dc426782c6130c4cc87ef04ce51ca105d4c90466044c6da8af5030611540f4c0490811030e6da8af501da060c44082c101864d9c3f182bd03d20eb40e9830d041630446098c07181a302c58b84bf10f10c360618af5030607a40e981148417147481f86b90dea152c6318b231882082ca9041e9857a030c0c1888126ce044c07680cd03d21df4a16936b074e0e5416ecc071806267460241e9819a0af40618af51b6a22043f193670582044c076802d184a07a497192e51822304c60386e501010af6a6480c284372b9457041e9a3c60c3416e40c395ea060c0f48115273605749eb81e904622bd408a80cd018601c20f4c21b1b66060c089877d285a3a641608af501da2204000845b075a0f54753890b0e5a1edc3a08a3b26d63cb4c258775061a0ae415e865903d230445c68c0718161654a7b41e98282147481f86b903d21bd66178377188907a62a581e88d7330a41bb8c3e8cb3560c102445b843636cc1608001022650b474c80ed072a30446098b8d180e2c5c25f890b1806302c1bb8dd2872b478c186893684373e2c10d8b1f0729086e7c5845b075a0b04076821b1822304c5c68c07162e5be4a90421b9f160b04000818308b60eb40898af501da0504440851d184a168410d865918da31245cf8c6f16522b4440496390b3202e445a81f12f85196632c830d2b7e1d6c81f46599fb21d6c8f045ef8b2a548228ec5f11636281a22dc0ed1102562422d91e3182230545c68c07287e3014605855123890e56076839488b7562406682c1022603b40c18141061a24dc6088c15171a5ff4bbf8a5b0e46302c2a885950a3a49d483a80e7228510be52d8c6d165231746248b9f18de16541df952087eb0124513430d95ea060c58d80a1046201c2174c233144d0b0608986fa83674d9c3f183f482bf058c7e3985b04dd044e57a94bb02260b04186815f1b6a2bd407681831102000422d85ef036608a40a78185015e11b451341b38002116c34e864b0366262c3da898710f61a3456541b39822304c58b8b8d1a121644a188c0e82bf0c341608113030636d457a80ed110210bc6d981150002116c0d982290fc6053c0c2815f015e079c11fc47b089906ce000845b040a1a74325823f0366262c3da89870d5e2b2a0d9cc13162e302460382e9171a34240d9839288b718743478a3b10161dec3cf8403002510be57a94bb0002116c1608113061a36cc076820503062bd458d80b10c9608fc174921b227e26e41a4922f0f6a499a186c2c10226192c57a80ed11020c346d9842f29be196408a91f51822304c58b8c07180212fc11286c9132e3ea44ac895b0b1a213445b955b2a120eb40d995c31719196657a94bb0bdf060c000845b0bcb57d400e9008885f044c6d9830d0582192c57a80ed085e04548fa82051822304c58b8c09180e0ba440282250d8e0384a6d8d6d00561bbc4ae895912b6239445b8a2b2a125b049ae886c885f2bd4a5d8001085e116e11480c700e110be07682c1040a044c6d980b1061a192c11f836105d3304c58b82e9181103060e980cd01810c360c18af504922c7c58d845b0452053c51380ad0bde060c57a8b1f16360b0418680ed040a1a0c92f842f1821116e089866b03062bd458f8b1b02260b04186824901da116c32c822b0d32583436f863d0bc919660c180ed02260b041868b1f15ea2c6c22d85ef896210e4248445b9b66116a267d13f2f1e48fa22dc64b040a08fc341925f085f30342a58c0a847f30446358b9b188a08fc35c8c4e83d3318c5cc81e918bd0c3616081131b6a)))) (q (q (ReplayFast.packedGroup 6 0x1e4c40787bc823b1e8417c4119926e21844c540ef91b22e7a011c989004503ae1c183791a05008e045802281d3316461f83b11869008e2b5802280eb269c14b40239efe01d408c823100de0474a0195d701d203ac2d580450de2008c0be88e92e2a57444ae40238046575c1189403023204742d5804501d203ac37880ef2ece17ccb8a811b12b9008e03a811908fa121c118811d0b56110c24495d72806213cb9a804501d203ac378896b129209ec0778567008a15240379009271a3094011858524462154910922524361b945fc4075823208c407e8273052e110c08e884f2806575c07485ab008a37b4146841d0b5a2f849fc87bf00ea00224aec9830671061e4c8818690ab21544ae4c85848e019c0134c6987060de4640411b8bd2046a633c7912e09319665b97c51939317e2ca86a097f75dec5ec4bf997f22fec6a9822f1b1d1316262916c8583281c1604c5786ee0e1468e4c558b22385a4b5c36d06e21914a6245bd8b7a25aa626d3ed244931063d28582986f323c1db8ba6985f08344e44a299452601a616c22b138127f64fe8c1098570cd485f497f84b6583225cc4b91a7612fc4bf4acf8a2213e4937430f959e44fa030c061061d2b0e5618ca2972f002c00b8b968ed72be43b547fb8ff61792614d263227e0a0c90d4a0580fa28120f6c013147607b2613d2b722ca0cd49474c1fa442487c2e2921a833b00740ce82c69583484c56090c098370a0c89b41078446540c08347fb8ff626ca27fd26b09fe49f25fbd3ab04e12fbe180883e84cf0a1c1334be9885629325f3c5510a9a2fc25eacbd5076e34825f2c6770ef92f8e6b08b7b097a36125c0d3ab2ab25d823e2c7c517012f863b995d0861b1e5c18640f781ee57325efc0c72a350c1634983048de3092c378486f849221ba56dc00100de2b6a519c00100de28ca507c00100de283a5e7c8051e1d0c8612483208dff11fc37f49a18bda268200fc3e1003d2f3610e953a92f71fbc4bd47fb84961fea2bbc0450aed1b7606686dc93f715444fd4bc7a3f25ffa46dc3df11b52366634859118d902de74480b711b12f164aa8b97885a2c7a527ccb113c35b5c59d84bd195d235e52788d7097e293c4f088d694872fe42ca858f1d8102de25f80b693eb461410247f3948607821dac3c1145e0ed45e347cfa1b24adc0d790808e3710fc21e82968c2f485483591cf203a489c30b921a8d172e9c5d88bb30ab62c1216bd14b24760b5c83e4139864e0c9409c943e860b0c14b8a43518bea1d1cb9b43458e6628049d04263ac4e098c3f7867285470a8c5cb83450e3642aa1a2c345068642da151c7cf13ea0d42130c0850545064e3ef87f282d3152c345407f83261152034c07f04c205a40344b99844a5c725cbc34706820d248764b93864e0674192420b84164b3a5a5c38907022d2a149d6ad052504d609a83228bb712bc25887e10bb523ee21586db095d134647d84d124ee14549384aa5896620cc5524b91944a21ea5c0c4af0962017cbb04503a4d6433c281927c96ff44449a7850326892dae3a2942a96d3499c93084fb24b92ad68618ab5226d2d5e0e681c307312c7e4f584b4962b491caea9146847308e4864925d0a0248fa4aac02713d6255225cc4b916c52c4e923978f228d076e0e281da9617122ca3445db8402176a051c0a32c212a06b5c8a80897312e45b04acf959e0d3419a90d695f31ccc1844ae590021d82571c7b328d12b86082807492974eac204894b02a102a60f0943d01512ae6920924b09f64912069d80b09fa6042062c0c501a6009a19bc337157244ca550caa10e5d2b761d78cd495b30ebc5c94acb9a3e0edc5e94aa5896212bc07b97ec94bb14cca574a55841208040ed4a0b89e24902504c733274112e625c84bf16b125fe25e8d3890d31b2443446178c2e25fa370c6e1059927ae0798a5480371f8400d41c98fbe07224f0c4b91615273636486c7183526ee36495468dc30d9437049b9a2fe470c13b90389347100ca42499dac2a30c438e8b84835b06b4850497f8126045a48ec2291239256e3ef895a92f31944375495d98b2020461f495b8fce1fbc261491d83c650f4b6948f3a2e23f4489348d7949e2c4425e8be08fe71f9c3f787f30985229e8bb90ab035e415a385ca0b0e152256506944e87530ea435146bba2324cac88584ff21e914765f580b916ed022604486bb0a3a22542b588a385260302044c895052a14742b58088912b19c428e487990f20e141bb8d1290f3340c1bd8d4690db23cc62948278eb21d6c851451d8d6e14723f1c6810cfe47b228ec51d0df51db65b083851711118e0b184628e93489490a913501ce41aa385c749180d1bd66518ccd06fe3222345cd1706ee353232dc68b06ee0e1468d45e5912a54d228ec27b051a599c37a8c251fc21adc14696670dea309413d806f0a3a17c457e8b168a3b196c14680c10a92599c37a8c2504f6192c03785e503a61db46038c0b182a147458b465bacce196c37ad5350e8e18e401086308cb70a3461291351352485480e91a727ca29947c8465993ca513a293c5950a4d14c605285308b83003cb5840d581aa031c4f2459d82e214f604f95f488c304c4230451d8e4e5e8a208c4110df9116e3d18528885f2ec458284bb17510b4683591cf05a2484a208d3a71ed90ee645390db114643921d4d3bb0821) (ReplayFast.packedGroup 6 0x15a4c0084b50ce20814779420387ca093c6da8441042215a477e87e504061aa401643e5849e1fb43f283e50892110c3b986cf1555093e12782512f49279e72982c6938f451483b82db24f521d613f88751ced0c663c383192bc927160ed96309387270c289850d24e1270e8668505219d26e60008bc504090fde114856b06a606041fb928d133b1edc7b841db8452076c41fc1990796514a277cb7729ee2d6a1fbc02300020352158c0952d29076ead7822907c206642b5814d029e0e8c0ed80a1014a0adc15885a109de270a1d1c02300020f4451341db829e05342b58199004600040eb883f074626741d3936b130e076c5e283f683b707540eb814f029a06641f082290046000439982b703b6289a1fbc1d7074607540a7819907c208a4011800113720fdc0ed89e50562270e03a80c09373008c57a80a500ad26761f087e9285a047455343a3833226741d1483f829e05342b5819907c208a401180011bba4d9c2d0857b0e6627ac41f820d285a2e122dcd36b0b7126b625783050961256e18994a892af0f6c1eb8c8089ef463c27b90b49233200c1c496de8a7f256c29f48458402083c0c0459d82ee1672017c60f050a01440174841804605342e0459d8046167241ec841279d0ea630983a890370b3429495c913d91fee30986e51d05138eae4872f13da1c4c27147f18f1e55923c6ca012ef91e2e0a6961a8de71f7c54f46b98d820bca075c0eb0d711b46401875e8d9f0f8c4f380888d6b377c35a46ab84a2093c3d195c90dc119b63dd86ab0f1e1e3433646b5935e0772356d67728ba1e343dd44ff95722b3c27f46ab8fe21eea345d6932b4a36f22ffc1f1020206ea2fec265017205122e9ce690eb61d648ce455d852e0302297c80d0c3e1e7c35586f30f162bea217c6e507510da69f2962b2c390b9e0c694e683a3094412782471505013e0278baa83670da40abc2512c19042e11a80f38aba1562027c04f2c0e2ec2027c023160a170c02780f3097e2eca027c10b0aa2152c5da8bad1c821d0402789c51016284420682cd27ca2e8c1ef83e1174e2e9451783d5062a3c72085c1571766042cb338ba6821707440d98b8d12a6020448f83891222042c5da41d1974606cc5c68157176620340118b05009e0de40408ba71b662ed470c892312ce1adc2fe864b0ded06ce0ab8bb32cce2e9c04085ff176a599c1c28ba682af055c5da80230dc6170c7c58ba7070a1a2a0abc023160a0894b81891f12221b8c2e1810b174636cc5d383770d15042ea54804f12161e4c3c88bab174a2ebc38f858f12ae39045d640f380de2ec402789c5036610bc20c80f3171625542e08b0e809f1fbc4e2815717661b3c368804f176a15ac00981d0809f013c0118157176617742178bb11752042c58241578fc2055ca668bb082af1b8c297804f1752008c58284bd0217038411282e702ae042a297cbb51766174c2978baa809f1fbcaf9804e8ba72ed43f087ef2e4514bec008023160a19dc5c6864b0d861fbc4e28bb1044a12fc7d494fd0a9614145d6829b2ec621dc22084391371013e5d684990da61b7c5d9972d17621ad4297804f0d5914be3568bb5176620145d082252e522e349fb85d30a962eaa027cba90dbe2e8406f87ef2e5a2ec402781912be64e1c5d689250a9e3862027cba90dbe2e8406f86d317661ffc36187ef044a57cc5d6854f1c322464491891f124a4fdc326890528224e1c384810d04a2013c01580732a6a20c45d18821084a14ba0abc7fb044a0b9ca0480e110021b0c70c95d3123e237c253841b00a238644918905012a00ac3f789c713865d8c5d68bab0e6a02fc0ab883c8ff715445d542e781c21b0c3f78845270e237c49284a71c32106c2a79763175903ce5d880f305ce06cc5d986b5897e1ab60118b048a772f9406042e788f211ec29d843708860b9c58284bf1cf22eca29dcbab00462c1425f8bb31eba2ed42a8927081e72ec44d6887b095e2c1407984bf176610a40d98bad083210dc21d8bab01b6152c79b41b3976201bc21781b30da639e45c586750cbe10f4224853b04da02220d9c6d3186e06cc33a80c108823f4c257845708d211ac55f8bae83672e2c36989c508aa112c047842908562e343568bb503663d72356cbad083601bc5828225138a153c9bc89231256241445b852f137e2e8c5d3881b158e1ab435a87fa957f1b4c0378b05044a271433886750cbe19a45da8605018202142208b1f0b3612d429d8bad2e2a153caa79379174a2afc48f4c378da601bc587986f2bea58940c14b0f8b1a1b4c4e28b0f186b11a424795ff11f6105c23f4b0f975e163c5d546958d2a2c3a5fdc68105512fe66d094d91c452afe488953894f35f044cb4a77932e53acb1c49e38fc2278a4d3c45714550fd60c1823507e9264601a914c805f00bc9ee42c38492279416282c30e66135a4c5c605157e377a07dc5af03c5015e02b80fa92d74144803828520f125762d787c291d3200447449499292412453c4949a1d6423c0d7931691d3201466748d9a81a58b2430c4892fdd2156bec8bfa8c7f18fcad3484f945e0ed461b45378a6e23423dec6110c124a0211dc6090475195631782588bb3014c2ec87ba84631dcc55541698cb621e42a881688047022c5b8808b0462008c32a436d86da29dcaac4655ae6a06122c2c1332d19107632a8c0a8763)) (q (ReplayFast.packedGroup 6 0x33cc5a2855b0a9e33ac39b88b5124e1ffc34e81430ca230741d88023168a07f41148bbb0b3238b40708ced2862339a1d8c08f2ebd0a867c58cdf16ae0f1c67382a101b2008c5a28cf1076233bc25f86c11f16337c67981a10ab625842a7858d19d6125c24995f3082e11ac0c943c780462d1467883b119de12fc15082291f16337c6798601183a023c1c287370ab625847e588b10a9216343aa889901b24d9c1e38a1919a233540a08add1d690ec6abe82a199e22dc43608cf305423074328814380462d146788f8b19be1cdc45a892702861634a0f960719dd050e0118b4519e23e2c66f8fcb19ce1cdc45989351162259c1118cf30ffe51a467784bf02865aa43ea8ceb0ebe57cc391947c854333c47c58b7119e61ffc66f8bbb0542023c36083c9134e33bc2b388ef0fb20ec4440936b2895269e0118b450e6e22d44728927097e156ca0f8e2d0a92163467688812a2650c44d342a1811e337c0118b450e6e22d44728927177633541508cef097e156ca0f8e2d0a9216346768881286253b44d3c9a719cd0a863ec9469028216341504b719f16337c5abc38519e52c5e0538a489587022c5b847cb804e13843334649877a0eec02745778f96360a281cac3166113debb1816c88eb0b2423a89c089e313dc2788509216113f6ad486490aed13ee28184fd219613ec86a4095a5ae4b4c04a92cc8b4b2c5c2d297f721a92c6e027821f043a2cc258bc5a516fe435427d910689fb140c27e851524dd130e6258c5b187e361c5904275898609d414191c88987466c13e911e87c30f84261483787c220da2bbc3e10aed14de1f08536842b0f8410a43a387c20e8a053c3e1014d2c3e1f08b568a630f84298481b87c2206a297c3e10a5d14fe1f0853e8d2b0f8434a498b87c2262a550c3e1154107a61f081e88c370f8430d411d87c2047203ac3e100e904d61f0813493470f844d146e187c21b824a5c3e1129511861f0846093f30f844fc40ed87c203b22e3c3e10b8d044e1f081128e9f0f843a74af187c22bc256fc3e115bd1a5e1f0869691a30f8446841c787c2071a483c3e1120d216e1f0885a8eef0f843bb412d87c204b240ec3e1103924ee1f0893a8f2b0f843ca457b87c215ea1f9c3e107e514a61f085288a470f8429144ed87c213b2266c3e10999127e1f0849e893b0f8424e41c587c20712232c3e108c9027e1f0809e88b30f8422c440987c2102247cc3e111f110161f0840488070f8420143ff87c20ffa1f6c3e107d90f461f083d087330f841cc435f87c20d7a17cc3e105f10b361f082cc84330f8410c4b059382293a4b9c18d18a923de1f088f684930f8412489729603301ca7a8c10827304e4a484afba3c60b72435c00d10d52bde2b58ea6959f01046f64ac78046000414d4abf8ad6060a381ca7318c90b668a382d924fd182e1f082290e0516f630596970b790d9620d97ba852b0f8420183650529116e1f086930f46116c17c855c9573556443c4a9f88fa0bb2541c4790bad28be3d583e10f420b32505cb7b1b0a12fc6c1418f831e2e42275c56109d526b61f0876f0ed2198c2768012923b24746f649a1ac9e08ac4d647978da6593c580459d8b3a56444a6419d819a18141638797033926668fa926520e244fc8ec8965806a185434548eb8092011424b43b187920ec2434c3dd10d123262e98e9522c521d63178874881f231420748c7ab5a113a452c0df03210f8e29088a487c33b5c1f083e311923b54b4b88c91daa36dc4638e2a91930cbc73148c786963c4a1d4c681075122a63899680914b5accb434883896a235a430c63d15ed20de201877e8a6714cc6f0465393d612c20d8c54f26f106be97d8487264106b60d681b1035e42420d6c1ad263d169632985a50a2a13f49a442138c12084a23ad43b045611d44544823906654ac22747f7a42620b489b85bb068e5a0c86142ff8d920bfa04ac051012915de30289e909da1f021a2c5fb0689080e10185768f1b09243c647f3806237fa173c59305cd0ed616483b481db07fc076478b80462c6a02cc20300b1180e0ae878a8aeb017c5f741cb808a036c0e582030ae9089e113802317310c861128bce857b0c8478840fd81fa0af22f1c3e10bc5171e3138882842308444cc43458c062682046c08d06890cde1d683368a7b080c29e44638406171a076c20f01d90086369949f0ac21f5c21495f302560844235846303260084334965e8fe3008c58b47ed819a08a43f947e58c625d8a3e6c0492719085e337821689871af44f484c28d9f30b424846a98b5e453a019d213183648da014c02901b600ca267d017099d194e2d28b7e84271b9424d93c70842251204ac0950056041410996da8c27380ca218dfe884318b4464882311d61084329854f0981167630786e527321f322b7c32f242115a614783652f21109684181af21b9084e463882100a2126c10984248a6f1c4c29b4371841e0dc4486450584061672269c4d31416490a269c4f90a0a49a21f2c613114907560ea87c287bf1b643f8432ba9be023cbaf94af03ce0a52127c4d312c908563ef87e70fde206a101c0b1042a0cac1018e632d8a3c4a10ac2030fda1f944304003927224fc9cb88370552000c03942039dae080c12783e307be08540bc856f184908561278db507c60f7c2b58c248407008c1f28db50406093c22087f7042a) (q (ReplayFast.packedGroup 6 0x263209ac28f052e4dd420240bf80f601dc3d187ad017e1fbc057971e817f01ec0e180770f461eb40a785af0d9608a4b1b8ac300025324aac82cd011e09cc14b80750c3e1b640f680be80f7053c2d780770d9608a4139963715860004a6495a90fda24dcaac801500f6289c14b8773017f5b3430040af85f227e2054cab5014b0cdc61590a480ef60242d78353015e02a43e183cb03aa2b0c03b80a52afa06a4249943b14d60722057c0a90f862b0c00080bf1bae51f403b80af026a003400e8954826b02fc03b80a90f8651f40578ac300022832078c6f102c902be0e681c3047d02a607881cd038601dc0549585015e02fc5618001026a1fbc5ef8a0d047f2c3c106cf5500e904d603b80a92b0a02bc561800117be2e5c50640f1815e2b0c00d8001029a053c5e240a980ee56bc1e593d10d1e08a405440af80ee2b0c05280bf000255f441680af051a0a3c224844714c602dc54440af8d5e1ebc0e181cd0f4a1b844af893a814b02fc40686752e7653c203bd637015e16bc05f8ac3000202946eb807701e20c2a03bc0bf0b5e02bc05287c328765b8c09a8077011e24ba03bcac3017e00042d780af014a1f0c106943b026a0a5411486b505760c144d5823f299201dc1b9423f8002011c0478658826b074c24940af845216bc5618001033256bc1e582b70562077c9ad8a0c814b029409a80a5045216bc05f8ac300021fbc3f087e900360d4c0e981c3029a053c57c873304ba0c1c202881d065608fc0574295845207747b882090106519a09ac0bf1586000443f80f1a742097410780f1011e2252052c305045216bc05f8ac300025324abe868f287638940528d35135e5b8c0ee8405026a1e943d788f9103a119414b8295131a18743ca887b083a21e4b19865b16d20b2c79b441d95fa09949dc437390f21372182c2290b5e02fc561800102c257a4b5195eb0e8e1d2c298947d05621afc2e442b18f263ab2106c80b0cd9075e561800101aa071a0e4ca4f133107161148d34817f0ac4a649637017e03d63858ac718d2119c60340bfac6e03d40e2820d079602943d7835303ae07241588ac3000206a491091cf226a489c8358093006a1adc05f8843118a217c90a8019009204c423096d30e6627acba0420d83921aa40e241c986a6074c41641c5856258dc1a994c92afa0c14ad781c50e1608a40a7880b158e15cc634882d099a58540758c11181a152c54341c5a99258dc91382b106a608a40a6814f06e6030490f820d038a0054587805b003607249108673148a141c20e4373899a20b2182c305079620b2182c0f50d1e58dc1a989a506090ac6b1b8353105a070c1588305880a240a158c82d07960d4c07a81d32c6e02944e5814d0561029605285c8856320b41e582b106a603d43d7846110b61e940e181cd15860004a64814f0e66044ca44811f184904660e0819902310ac6158835329920f2c0e681c3060a08640b0961500321f843f78c25103a1dea182c353038607340e987e90fc21fbc07a963715860004a64820f060a18644e58373184a05340a7877913d61daa30cc30702250ac62d7801a81eb25741a981d52c6e53240d483cb01ea279c405870b226a489c912906b006a18644b291cf2876486415893a293cf03d41a981d728fa58dc561800129921eec4f3870b14821de24f3c3530796075c6eb84610031240e40e80c081eb0d4c0eb947d038607341e581d52c6e2b0c00094c923ea17c4a1d80f510161de43bd8443092903d661281610b42240c07a845c934f281caac8c2481a7034c55d980a83ab074c0ea4979a5da459419e928e86030824180944b13cd24be114944f0b56058c232491d8daa0d448e380889233008c59d47d58b3207c450f479789e648c21b8c371274221823b7c61f08b218123afc6230f521abc1f986048dd7008c5b646cbad061c546f683cb1239182e3b787a10806004a300c5f115fa489480e91350e92185421c93df00a2485a1e3d80727a90bde005801514090a4e39b97511be108360118001029e05bc305408380460004041807b0c15050e01182f719e2050c5a2980119de12fc1498677183a2bfc0a182930cee0bdc011980119de2d146788c1d097e08343f54293828615ac1498c1d078e46c4b3987431d4d0f1e2b58453106646c2149c1430ad6023c6f4845308aa106414993671bda52a217bc1430ce25cca150c67105ed050e1508cdf2cce050a1d8c43d08861e5c22480888543050c15085dd19dd0a8601182a1183a2d14111814319e606841d884bb19ce1b4c0108ceb0e6a153c48c864b1cf10ec60a18b7100460a849f788b511ca213460e8cf310061b8c5a281a112c202042c685490a9e33aca4f802119ce03844c095b900d602c41d882c90d82124c22b84a509461b2c20d96871f8e232c13589470bc240f21d8c023168a2dc49f788b5109a06840a18cf30102153c675802119ce56e40588c770d6e1a0a150c2a1011e050c33a8cf316e20ec42a4854f19d64fbc45a88e50286008c5a281a10042114c673841b01c2129c3618e7887632dc404042a1828619d40118b450976339c3698e78828733cc7c58cdf070a008c6788b452c0e33bc25f8cf11f16337c011960719de33cc5a2855b0a9e33ac2a48737116624d40a1892f0dd625e4673864b183a10a40478452828733c47c58cdf00460a8463b960719de) (ReplayFast.packedGroup 6 0x12b430f8adf01aa09cc0698039162a037489c92491d4a48f206ec7fb2f1e452206ac26d2362034c11a8a94813b1c541948017003a1edc77c824b013a03547b68a250db6537c30f826d099d035638a832527665a0c0e4836b0fd608e204ed3b32d0609cc11c4083aba20a3a03dc7ad0f4610345168a9080ef01bc00089f680e30bd40d08a008077020c114807b00ee00ec38a809d2b5e5944b4b8adf032a05742d787f50f5a1e8c03887ef0c3254d2038c083158658dc03b803b013a56bcb2885af27661c54b4b8ac70e5e189c069822915be1fd43d695d1003a003c038807b00025324abe81c90df20dac34f91b10a92302c54a80e8813b027404182292c6e01dc05080d52b9220fc6ef40d580ee1c54405872d158e076c3c6852280770274b1b807715860004b1a80dd0076377c2f985eb0d260d7cae440bf984a26a201dc0dd00760274041807100f658dc03b8ac30002532405481d901da011c06a80c7017e1a7c22285aa81db26a407a89bd134e270c3b98af681bb01c454b80772c6a0274041963701ba377c1fb95c881bb1fbc3f3809d00e201dc561800101ba189c23e869b13d9037604e81d90fbe01c403b87e70fde02bc37c870f0076020c114807b15865324abe80d301da060429a97e126e255ec25c8205070626a201dd635013a037401d80770e2658dc56180012876377cb7185f30bd61a4cae484e70e820d7a01dc08300f6532401d80fb81d626a201dc07701ba1c4cb1b94c92c6a4cdc041822900e201ec561957d158e0584aac93b52fc652243a595d103021fbc4689531102e152407c803a81bb58dca649635013a020c114807b00ee180c4d480eb158e5564bf194890e9657243f7803f2a62377c50440bf838e02a204ec083045201c403d963700ee532404e80bf09ae08640ca81132ca203ec0e4868501b9044e04180fb045201dc3878083013a02fc26b8adf00f65324b1b80710432065c3db81130016046406ed1f501b904663f787e70fbe1ad47fc89072b91044e03b87b70fde020c04e8229017e08640cb819509ae01c4b1b811323ea1ad424e95c9148a116a089c07704521c3c041809d017e135c56f807b299258dc06ec0f5135102fe1048a550f6e0772041c5af2c6e01ec0e2814f029a08a40388077299255f40d480bf0d9658d406e811313c6453c0f0819b032e020c69a8ff90be60744ae44083926e020c64a9239226e41b44b291d0822758d40a0807100f658dc03b872315860004a64957d075a1eb43d181c903861864361868504322be41ba91f513d603d4089811918ea323c14f8c808233046459d89fd1e6631f208cd3ef116222641ac835b02320c5463989ff165d04669f788ad282220246418b2d18e212ec4c082770e11044e07a8c11180e300c60293ef112e3ad206ec14f00ee02fc36596352c6e01ec0e2814d045201c45618001299255f43ef87e70fde56a405786f9075a070c10c80dd0e6627ac089849d236247d410287f1181630446038c131802302407a8b0114ee163c4e680bd137658bc11d84a4817f58dc03d81c500e2074cad481c103a6053c0a6822900e201ecb1b807715860004a64809f040628341e887330af60464ad781db2b9202fa08cd68b2ca20dd413d8afa80e301dc3118071138a58d2038c119091208a403b86230f6a1ecc03d8ac300025324038945f28c2077c0c0809f007e066c0ca821509063a74b28816501a603ac26e4071823208a403b807b2c6e2b0c0e0814d00e207160b78171018101c602286230f52000404f82030d5e1adc1e880710e6627ac4f6823115ee2a8208cc22900ee1ed43d9807b2c6e5324abe81e303c250f40cd811901ea04d69108c95242502363cf87a90a5e268a041d145246a0cd4905407b811a2b0c000807700f61ecc3d4879f0f6a188c9b4914f026a1fbc11480831036061209ac07700f61ed43d981e3038a56bcb4181cb04e658dca64957d04ba1c4c39584d9026a0664aac84432d9a2bb209ad42b02da04d212ec07700f61e7c3d482cd09da188c56180010c0a2884320828e838b01dc03d87b50f6658dc34781c4839701dc03d87b50f6658dc04681e326d2453c08c82290431023612f807700f6188c3da879f0f521ecc561800103961cac56389ad060a15a40a6814f0119072e03b807b0f6a1ecc114825f0c461ea4b1b8ac3000209740b095e9060a027c0a6814f03961adc4f58aa084bb01dc03d87b50f66097cad796371586000415d82b704ba0b0c182d46128be1fd404142c381aa117215dc22900ee01ec3da87b3011e51840e08074856f411cab7820f08ba1fd212fc07700f6188c3d49637158600049e88e250d1e58d438a886f1316097c147405d80ba21a2158c05d2b650a5602e8862847f017442941fb80ba07ea106c05d107507b602e885083af01743ed41d580ba219a0e4c7ad0f460b3209ad271192a48ca04ec99d146100ee05b83610e0500e601c803b227100e601e8039218901ee03d809d03a604d404785aa826b01ec0eb809dac6e16bc03d8229158600044f195a9026a070404e878b0b4210149d08074813b07040a7814d045202743998a0d07a208320ccc179052d04d62d780770452077c0cc81952ca202a203dc5af00f60a5205fc2290a620b0a03dc14f0b5e01dc3659635045258dc03d87ad0f46070c05f91f5026a02bcbab868502de))))) (q (q (q (ReplayFast.packedGroup 6 0xdac1af843b088e0b24179847d26c6078c3ad8c1b0bbe24e44a0893d104221cc4a385e122f64c04982860f229a3874002403586d60d7c0d6843b088e010c1b9836f016245cc97e833506b60fec01a862d15790dce058917b25760d241979325253e072e0e586ca86df0dac21d8447226e48ac0198dfc86d7111c91b435f888a48ca0f1d2b125764ae49568213255d06b60d682a30c4e58c455a41ada18610ec22284471d320dac40a836f03c6122423d84af0d6e06b20f1c4470876430c1b7844506d62054021877d0c4e50b474c8f5d03c611f425783f7019a0d7c03e838d11165f820f1ce991eba2054066849306e606b42358a3b1d4d06b60f190c30116235c3e788a7035a0a0c047820486e70dbc861436b888a121c946836a86df45cc1a392b086d7430c2238485090e3734179893706d62b1c634921286d74d8c37d808f18b605245ce4361897a36221afc08b11ae4be405b435ba61645cc14192b086b31df4223853a847f08fc7fd4337818e283219ad2b10eb64c2a195c48500921224365432980461c02192d13f24360d24197834124ce481406e922e861b00ec3e642f18c4e1d9a168ca8924360b44313913f0ad658c4197920485a30b4490d8be10e2a4814197913e85a348fc45e8c29243644fcbc7832f06920d049029267245e04c49eb87b50d0508fe46288390fe5079611f8891054904d63da95890f6a1abc0f2872b0269079635e86af0002289430281e504b904d636087b313421af438a937b026a176c2588607041e267c3e289df192a275a09ac6c113424dec38a87130e1e00ec3d487b308f6120c23494cd2ab20b44b66813485a30ed4168923505e221e212ec79f04b90a2e0b0964483bf02e4158413f8d9231d209ec7b90f6620b204ec8d7149e0efc25c4083844e107c5ec406385763e7a02bc0011402015a00bd135002e614c2e5806306a6020c1398023013a09cc14586010f6a246a04ed5d52429020e2e5809c80c7018c04181df027e04f44848487113d04fe031833e8107018c00b985304e6172c0ef8601067e04f44848485113d018e00b98530106018c2e59467027d0a2e164803b0b81077e860858d03be110c1dc4171841e07fc062c03b03d1018e0b8801900c638a40b8820703fe0a2c0ae8163041e09cc0418de10e22031430087b50f662b8c55983a7184e161c64a87f6818b00ec30d89a880c738a43378171040e07fc145816100ea0574011867500c6083c12383250c560314186861b0fb2060c860843d0b7a593c05b814911ad05c601d8e2902c2057410781ff0f024f940b1802304e619dc1a9900903d205c40ac8629243e41ac2fe9135243e485405d921c864b09cc36086008613111c22180c0860f11a43eb430590061d944b688b713350b8e0fe8982858f1dc4479423985b608e2161c79f0f5211643af42bb869215ba15bd3a12d590a7e40787b30ba90a46047888084f32bcc5a5827884fb593c540427996522d941be8b5084bf108446a425d8f520b32125c2850b3908ee171849b1326232a11cc1050c2a26449ef8871000e20f2116c517248d0856221808884071f441524025811e0092065c2330d66032a0fcc1fd23f507868de92f083bf142428a92e683bb46dc13c929083a709f489041d18c5a0f8a0e5c0490b5e37b20e3cccb2f8a32920e2c22d0e265c1a0e1c9c3218a142492141a180de00044aa419ba5060b3c8f2419787fe29f20cac2c911da0dbc0a7c0a12c490536396872b1402242a08cc119172a0edc6194119877a2b6202bca2500ad044e1de8c9c820f007418d82c681bb008c3da80dc81db14e43a740dd81ba01ec75740e988d62b5206ec71501ba0c94313824b05361cba06ec0dd0e2a189c12589f70f5a1bf206ec7b701ba04c41e483c50736189c03d87ad0f4600ec12580e90392206c4f696070d3611ac8fa804f149e03b43e980f481db109496a40e98e2a5b643db80dd027a1dd400e862700f6092c5128f6d0f6e124a06ac4ab070a12e2041c6772ba101ee38a803b00f60f242e083270f5a1e8c125808301aa1cb446e40d581061c54b65872e810700ec03d83c90b82588c1e2839b01621edc125900901d2035430f872d0106537ca8a871f01a6050c08980ed2362317461f8385020d03b60768290820f46c46058c5d18b630fc59089bd23c216043ff80df16e6041a089c0e90f6e00ec03d83c90b820e6c04194df01aa187c2f49623049609b4076829681070354396861f01d200ec03d83c90b82402438a83272c460f141cd80b10f6e1eb41d6824b01060dac35595e901da03044e784c301a6297446340ed83f21232041c61f079217048048715064e0f141cd80b10f6e0eb48d880ed03921d341479447010503b630f91b10b82402405883ad2ee22be4184803f0522130c06995370ac2511a06ac715007601ec1e485c101aa0c9a074c03b00f60f242e080dd8e2a0c9c31380d5958e1cba041c0d3098501ee01d8715065217041708325002e5a0c125807b0c4e11f44b881c9010654d4b8f828b013b110c0c140838c4e01c4bf68ddd0e5d01ee01d87150652170417082c9003a1edc77c832527665a0c3d6824b091a104403d809d01aa07241b5874b0106034c4ea91b128ca2a5206ac03b0e2a0ca42e082c905c21edc24687ad1df20074208809d0496005c9d996831eda12a451286db29be) (ReplayFast.packedGroup 6 0x8cc4258519187113660118b27043a316c63585950486032c62d859509af311c1de946e848731ac0b18c5b00462c9c507855101de090c0658a1110161d041c68c51040a311c166841b01c220243618f9889a7087c2c88e1a899f5fa481444cd9b060e2462c44c798960e246b044c196f62d6c1c48b2087c75274a0694a686c35a4406940fd8046099407e83611ac90dee5f38bfd0a962fd21a2d2330f2e48a219bc08500fa008c00089e514920602185c56b158e0c2ca168e991016245a185c56b01822b1c2e58337130e0c2a19bc6610002004c36c8af082c30584b3942e78efa03ba172c419068a51e2150c6c93005080e5bb8b0d0b222dd20e3c3e31b8d06fe098803b02a1068e0d196071995068e01181c70b86293c519803b009e06fc66385a308d250c407b81a3010a10640f9c4c1091d06fe65c85950046071c2e18a4f167a12ec0df8cc10a9608940c68203199e2b1c645815b05ca07cc480891f2901080e0c681bf1982132c2ca854b028e1cd44be86e71246247c20d890528222444b27852d0af20b9c63f81f5129e080a0e3c1c70076013a0e3d60700462cf410e8cb9037e330466585950a9617344908859038e08cc4258a691931071e0df8cc11996152c0d482a1038d063e0c78a4c837f06fc0858cca837f32e401d804f0b2a0dec65281bf066e2b1c1bb8c8a86f70dec6d98cce86f705241bd8595028e1544393892311fa146c264974886f71cc43a687411916333c0a385511246259c1bd872715c9118e3938df2866f0e1466741bf866e06fc660854b197106fe19b81bf0b861d0401195f3149e258219bd6bf00761922150c6491949083e22782a10895006e257801b080e1b042588201041e0cdc2318352880f189423d8419000212c401d8407088a16ac3e68034880f12c410782010302101c01a42a1811e0b4200dc13d003500862d187f1182216340108c13283e24ac45b82a1180e03d439b42a18b1a30440278c0f031a302c0108c13097e0a841d69588854320140a486a08043302c60889f10b1a1adcb338c07098e53dca3785490aa20a8401044c7980e0ef4027422da50208b486844c3ae923ddc21c965e8983008c0fe82070a7a519a04ad08b012a40d2250d1b114b603ba24ec54f1b26520c0d842f78046000417b4467840a0c92232c3252362081216ac02b05a911866c08d5d1f96350a22ec46d092108ee958902f255e479c95c823b2559066e0cd914a87c717b41f14399811e0e620d6c3b70359116e2798bf883431b4c0d042638016098a217c4bf1149109639f883687ef17a41fb43458e8a0d121efc6b107bd0b5e03782d688430b24367441d8fde2e021f0c6af07c104de1c481368823183421742d585aa1a2a169c2d31bb509d613a886486db08742ff416182c20db208ec11d2ba10fde2fa8be887e3083c29b42d185a205e41a941e192121aec14184c683a711a4552415583c2055414181d285a3159c22486b707e2008c8d882d1040a10fc09a43f18c46016c6e382470bea09bc1f1c5fb0e2a26ca0c2d7cb20d501961198065030905564c2919c81df03bcb038c6c81df170c1f18c6f00462b442088c4907e20fdc60a803b0792055477680ef173e0fee1de94f682ab0f8c1f883f7182a008c6378b29079200ec5cf8a171426308c0aa83fb283d10460118b2907e20fdc60a83c90f260f8c6378a171426552c6118155283e163439c43f780762e7c1fb83fb8b2a31721fbc3e318de00ec5cf80231ade2ca21f8c03b173e088462e859518760f8c6378023165215f4a0f43e380762e7c62e85952cce31242e183e300760ef45cf43e3901a31b40378b2929ee12eca7d8c52804301bc5948c6d0976314c50a802100590b7e1df80b905bd0f56964875525990f4655291b087970284bb643c58fce02bc37943a380760f520e0caa3243d03661a383412185031e06c80c70d3e08a40e0884107450ee6269926b24e213cc92243b58cb612fc1da43998ad60e621dacc572de10e6633b84548647273c57642bb84f62bb20cbc0450d82012424b80450d721b0417683c9001e00343db87b1003229f40cb83230e3214aca9a401980320aec573914a86eb21641fc4373882e112a1b7c65f14050dae3fe8b0486bf1c1427a852109b50d6ebc080010ca5047e405811f05990cde247813d09210cd639f8ea68657198c57842d98e2624a2031c06312f10866a9597ed0ded02aeb2e80ab04310b5e36a86d32e15097e00a800b07e2008c467839883c7200c3ff8ca4835f293c55291b114e106b60c59616811720cc8e384b480b30b6491b4033806648ca01ac4af0ca604c43904033a4261d6c91b4005835a001423d84850c4a122421d8445088e010c019913724260d2416b832b0b7500ce314808b0d8200d474c84af011e01f41c687ed009e01640d7825f03c600cc608425f981628d41ad41e38a96165459b84bb261106be6548caf0a9632aa02cd21f2632234c2509174806b18a436080cd00fa48cc0b684f71eee527c3a2888d28b9001601a906d035e00141b5835f035a10ec0458447019a11f402c81e3066e57da0f1d3630c12478c3f1825f03c61a8c141875b058f16cc4a2425f8c1245bc8b98771058e1b9412f41af806a0dac1af843b088e102c8bd92bb26024c3484981af0c1e0a0c3ad8e7108fa171449f930511e2126c9b184c0800b)) (q (ReplayFast.packedGroup 6 0x7ec189818903160a7c69841b581e635e40118b7900762fb410e8adb077a37a42b5829b17ca0a449b58d11053e056c698836707d103ce07981098ac619dc32e40f380462de401d8bed043a36144018211116a249c42688e501e607f411a8d810ac206d46be84310ba216343c8858902120f820dacd81124e008c5bc803b17da08742698591031a06d405b40f39b0a084445a80f31b0a200c4938d810ac22394426802316f200ec5f6821d056235f421885d10b1a1b0408483e109190ac6493802316f200ec5f6821d0b2206340da84a48423200c01d974d17d907ce6c283850101077e404802316f208940a180df302a51bc45a854f03f636140ad8ddd1a2106462b580230b8602dc01d8bed0b2235f43c8843108d23ae4aff82d9130d04ae08096071b0200ec5f682111b0a008cb0380b70202360401d8bed019635145bc821d032222d449394a7036204ac3eb8d788323361401d8bed01963514b038d81070a5cfa080c03b17da032c6a296071b02008c5bc821d0b1a168c6be818d032202dc0808d85036a22d40fa93ee836b249c45594a7036215246bc84290fae3e0c22b84c90af104060119607032202dc01d8bed16f2032c6a28d81101216342d18d7d031a0f5c10e8adb05360dd41de8d111af215c41bb815b115a0404ade419180762fb40118b7901963514b038d811012163410e8adb0ba224ac45b819105360ef42b88d108323008c5bc803b17da08740658d452c0e3604404858d0ba224ac45b81f52e9905fe08483e10929032e23180cb1a561142065c02316f2032c05c8d2b1971032e231823314d234c40118b7903e6357c07080cb1b0a062c1ec83b72a3a360410e8adb05622f340c881530b22211c9c38d7d10b224943c881b51c3258140a085490a9e05fc17b84dd1af1032e0c583d900462de410e8adb0536032c6958d111af2068c0ad81de83e707cc6d98d8483e708cc5348d31076e118ca8e8d810ea220042378d7d0f220c1c23481f30b0635e430389050992153c1b2446f80462de42c88e2d124221645749309079e32e2231cd2b09ae581c6c08db308c61634108c5c50b2208446be446383460f04b038d811b663614231802316f202e46c094ef1a6202dc10e8b6f15d207bc0c48d7d0f3a10c42348d790b161cd40d8854f29ad118e42c892110ae24440118b79043a170c05b8db31b0a4de40d885491af210a43cc84310fae13245628d7c88a3068c1e0951d1b02008c5bc80b90b4635f46b38859124208cc22894231b0910c60118307016d0f860118b79060e357c07084570946106c1f0808508990f860b185450fce11c456d87cb00fa1132084c02316f20c1c6af80e1293e058c56d8419082e11fcb0287cb05ca10c4237810881ef36040118adb12a602dc36083e11afa11a407b88fb091a124c023841711190f8652c84d683eb0e146c241b380462de40fa80e108c6357c68888790365084601185c3016e36140f9830708d2181c4828d792f7a3ae2095c46b08da2b6c2a4854f1af2058ca4f951108520b94a07812b042212b422587e707c2187c3dd445190021142252c8010046170c05b84519c5a135a0f9cd851002248c47085c300462de456d87910b4658140f9845708d211bc6af80b701c25d1c7a784a50a92153c20d86c31af258440b1949f05ca064c3ef86bd0bb21dbc228807d09bb02143e541f39112168c75c87910b4e3614400892300462de456d84dd2e8e357c183960101ee0b6444580530832021436081f289bb22240fe85a30f2258146c2884900462de411285c315b615242a78d79060e357c05b80e1021210c43e580852ebd04262d18eb909be527c44482070f2215143ef87ef07c21eec05795ad092a1144058806b0211129e405802316f2038426e84a70d86242c1668d110e82139e0ad8d7889bb106c292838d1af10406080820c89b32de46af80b72811135e01d8bec88c7037c070814312fe357a20ac7c70fa21bba12ec9ed04b903f62a680fc87c704d420343a58b2602e45c143758e8257ca181d801016d0a7e1e4944a84d312f4a04408b94f6017e134805f0115070e36080c9092506f60de83248353270c0e1924482cb24dc179882f009d030e33b80230f6a00043d98ab3018605940d487ef14421c4c38a80d315722b020d4c6770f5227e20b2c6770f5227e401186c10f6a2acc01d879f00021fbc510871527565e94aac976106060e940b240c38cea19dc01186c115661ea43da84390886111c14f828d0b8e04d4192900d01aa030c52741078076105206dc03b020e036a0b2c84f0fed041e3f080c90d821f7c0b28001035212bcb278b1f08d604c408382eb048703741a941a98fbe203440780c91016204401d832511ae12e40b280d5077a484c06e8ded06a5042e085803b1739042e62d8023164e087412180ef07c630e40858c6b0b2a20a41ba892082175474623824301de0e1412180ef2a3a311c0d483e320be042c631873518b615340118b27043a118a1f1c10b18c6090c077873518b615340118b27043a1c9c1f1951d188e0ef41c28df287c7090c0778c5b0216318c2a68c6b0b2a5bf47db8c468487090c62d810b18c66004635854b0b2a3eac26b424398b6042c631980118d6152c2ca8c3902920f8c6d98c468217042c0118b27043a316c63585950486136407788292dfa248462388591022) (q (ReplayFast.packedGroup 6 0x3734a25884f138206b413980f5242506b60118001007605d40b7853d158e4dac02084092756054400e812f026605e40b3872b0e5a015c03089c11b9a512c04782dc80c3512c396880b0e560b1418082bf0b921a5c3c791b100c20a3c49b802109f906ae21e89a083231cbcae487130a7d06262fd87110e2a58ea0bfc6d710f5055e685837d1a7905362608157029905161bd814481371b446d28d2c80f35f9c85240298c3e008c000809b087a01e404e870f0e2a593c3328449005205fcb1b93ab2ab25cc20bfc0290046026c21e80791fa6110c061817f0312125a0bfc1910ee6187c0118001013619d421e8079013a1c3c38a84430f5616a4aac817e832301e404d843d0052187c0118001013a1c547e984430186062424b84910f6e11d20c4c03b2be900a604d843d00f23f4c2248443018609cc011877303120b244d0803b00525f4c4de85f923c65b043db883906c2103a0c4c5670c3e008c000809b0cea10f403c84430ee6071c4d884b50fc205fe1398aed28ee0c94084c3b52c650276074821680f3192c39185490ee6008c04d867500f2159c04e9637064a035425584b911ae1d8cbbf97ac80f3027403c809b01860f3c175409d9f160274abe809b0cea008c3b985490e46192c19284ab09720354527977f0ec60eec1f5409d80f2026c061867500461dcc30f87230c96042404e832482131cbc40787110e2a16a4a9482e30f8102762a484ab0972235c527809d2efe087c1f788b112ce1d742b08735016e528c9c88d8880f3026c224828d013601e433a8773201a1eac4fc4079889237bc221809b087a030c01180010c3e042424b848d0bf61c4438a80a102fe0b8453784770b0e035c10382092e5601e204dc09b046105fe4d085968137008c0008773011a197c22184490046000404d85fb0e2a2474406876e8137187c03b809a82af0bbc25d84cc829b131c69b412b8c620dc2084c6651171036ea95963727560d4a005c00b0bda0064b6983528017262430e97b3048e17ac2f68217106654ac1e4800b12660bcc31e810922ba036a084c79307921b72080c06f000207ac17c40f78076000e040800116ee36cc6a180031a5e2fac2df8dd11162226444d88b5109a22b445088b3126a040428e8cb701ee343c4ad8beb16ee02046d980031a5e16fc080851d196e1b0440580011a8637444588899113622d442688ad114222cc49a80f71a1e02cc472818b15a62b5c1cb93e90f061f443c387891af610340298a2d029a02dc6ae979d2a921054304882a81ef201c1118377062a5864bb48d7b1aee202c36085a300a6042407b872318b2357439283568203350c6e888ad114222d442e818b16ee088c00081bb0b1a0a6c6878377062a58646bd836923f903de4058377035a5da43c18d770f821eec3a08011945a0722001cb771b66350c00080810ad6000c18183751aee00440a1964f09661b7c215846b05361e5400984170cd62f9411b960c8023088c0ed8beb077a542445694111162226c45a880707ae1b2406f8709284a094414c8ddd1a1e0ddc0ad873b2c1207ec0ea8313002103ce3cd942c80072ddc0008db30102000c0a180f301c235741ba8d771a86088c0ed8beb077a5424458889b0536343c1bb81572b8903ce6a182230102076c5f583bd2a1222d4472884d1162226c40387510b32554c0868cb7016a0a6c68783772bc611846ae83931be2182420d9445071a09fcae28d768007076c5f5838b1a86201c5bb82230ea21b2406f8599077a5534a848a79116a22b4304884d2822000c48a88750e11000e1118a790c12037c364880706ee58bcc1b8f330d0209fc12b82550006195a065c9870ef62a9c08f947c8103032c040802316f200ec5f6821d1a8a03cc1de810b07060fa445a884d10ba249c45683d715b6581c6c084d901ee35f42698591031a04ac1b6829b06ea08342738d1081ef581c0118b7900762fb410e808101e635141de810b07060fa445a884d09b236041eb830703a650c4a8c8d790312050c0ef819112290206b0380f30216008c5bc803b17da08746a283bd07060fa445a88e5115a0f5c56d8d81020216342c88d7d0f22064404081b1016202e40d580ff1972083436080f7094e60cc6af8a2d186903de01d8bed00462de46c085911afa06c405c8cb9016203cc0858d45070602042a4858d043a0ef41f488b511ca21344938d8501ee05fc6bc41b180462de401d8bed043a351407983bd02160e0c1f488b5109a56e4aad8d5f2a32050a0c8c58d032204aa080cd451b022024079810b00462de401d8bed043a0ef41c183e9116a21744b080b7020a468c6b381011a6254546be40f381e660040d840f380462de46c0803b17da03cc0d180b90196351440483bf302a22d442695b91abe25cc6be87910362202c56d8109036628b4395872d065614a41668a3b05220cd423986ff1bd106ce0d8856b17c9032e01d80cb17d906c60d896071b0106c60958d85100203cc0d1803b17da0f040118b7901723e2c6a2897303e6554c6be854f01c235e41838d5e81e703cc6958d4481e703cc01281f481e70f9c0118b7901e635e40da8d850e6a084445888b51136249c07b829f01be06cc0a140f780462de401d8bed043a36042a781b10b1a03da14fc1b51b0a0844458889b116a03cc6bc83d700462de401d8bed043a23bc688815b2c12) (ReplayFast.packedGroup 6 0x2c1a16ec02316550b660118b428597008c5a342c580462cca161c02316b10afe0118b88857b008c5be42b180462d9a14fc02316190a6e0118b4c8523008c5ba428580462d6a13fc02316a90996011826484fb008c5c3427180462d8a12bc023164909560118b4e849b008c59c424780462dda11dc023169108de0118b368463008c584422f80462c42114c02316b9087e0118b608423008c5b2420f80462e0a100c02316bd0006011800083f3485489c82812041059e8b5828525e1036e4098a46817f04cc083407bae66042a01ec03d082101be06d80bf02ce00fc406807b0f42100c53f861f0f6e01bc35b814b05d601f415e4167817e01ec53f8029090e19d44e4808881b701ec2d4806f0b6e02fc33a807b101a1adc240848701ae03249d393e70dfa036cbbe86b70c6219d40448673088219c4224976302cd06861c1838501dd01be01d806f00f6121cb1180bf0cea068453f952b0111068605f86710cd2197c33a803b00de01ec00086b7145212042d485c12c46203401f814f089211040d0835d0bf607e436a88f7062107e60378001014619d4a9585e502cf0c9403786332cce1a1c0a682cb178d02feba1807b901a1adc9ed95410d6e2034037800114521f049ea807b2e66197c3348671005253ec31886fd0c525cdc03b80bf02ce487a05fc71310c200a403780bf27ae2dac097970b080a09ec01640bfacce02fa0fac383045d079644e976883bf1b942ef86091049072e42a934c83871824015861280c71adc011806283772064173415790da055c1c083891a01059eb338c2482c3412c16d911682bb31147678c42825b000444595272c4503ce58e94f7164903361ee81e481871abc046820f012b1adc0118063064902363da80cd0f3e1ea4061840300260232031c6c12c0e1894357806308860c2421c867707c6025490f8f8b01a9025605b84ab0002028c07e406380c60f8c21b806307c610ec36080c100c6595c1f1406380c61f843f79607012a10ec2229679011e02547c5807d02cd025614b89cf0409018e03181b3090a122423d96070c4a018c079887b012a00ec46b812d01ba12da096c00110f602dc09684eb09f504b635786c108a6228c1618647146e169204ad60708f603cc43d80630d5e121424480010c4a10ec2228777007612ac05b800111ae07e4a76871f0a7e169407e809481e716ac2228844812b03744a44067872a2ff2031c0f3012a1adc3128049061a018c23d80230d8200043cf87b50076581c35792a102a227b457b958913660074097974902120e9c42785c9000a08ec21b806680c70c3424286b70672018c096843708f6122401186c1064a101c7cd8c412c0e293c05b803b11ae290c1d2412d812a1b04096843b0ab904b618686b708f6008c00083250c5202543be80490c4a00d425580b711921abc542853f01f902560ae8443025a111c11e830d00921adc31280230d8218a421c83590002030423d803504e612ac24480b70e4e1abc90880950a7e0cbc07e919682bb0444096c0c30052111c0dd40f3814a2ad43da8110818b15ac22540a7814e05d40bb8049045208040fe81650aca008c00080c51bda52a41868e410eea04b407983a707561ed46cc84932d1e1a641fb8012825b01240a8801d2756000409686610cee10e41848af130a61b0413d815d08fa12c4233415d89260bb413e8f6c825b4eac313800108a60cd421a872b031d0316053817502ee059401180010efa14ec31086610d821b32053c1650aca008c2b5803b014e37a40c08183108a10ec0ae81630086111c3be8e991bc212d406283251372293c44180b7049a052427890b2818b03142b580a70306010c17b81650046000442281c3025903162b580a70306010c17b8165088e008c000884508763a6425a812d039611f423d80ad05da15ac0c18de90aca008c185816108c9029e01d856b0396008c0008049018a077c3be81f500fa029c0138335025e087c10880571b66260a10fc77d00021a640094211818a11f423d82ec83eb2bd420441df807615ac2238af503d10316062856b15ea111c19a856b15ea10ec2238e99095e023c0e594a902ca1594011890d08c9072e0d9856b03961c5414581808397077c0c141658ad6059433b8309090e07cc4c38aa71216072a0f9c7b70d71072e0b284390ad6111c57a818308f212c401186710cee1984c00803b275609bc192827b04090596b8f83250ad61df40b28211090e072ca548e99090a3d7423c980103e607d2108c77d0f6e37320fac02315ea114c43d887713e907ce2b58e99090a1df47ae847900766004011843b095e235c25c87b7077a00120b2c56b1d321df40c18485108a10ec25a81f93002121c01187b71b9a001435c893702ca0ef4281832483d72f6c6938d072bf635420f1c80703c6329a0e5c0490395019e21d88a300ce191ca5784b304e1019e02d806708a5077e223877c83b7537cb5641d588fe199a0ddc6c1018106d604780ee836701240df41b1832e1bc20d6ca2b11c6507a0b7c4b9147e08120b3c4b9016e081425591b10712057c07e921e823f037c52840cb9016032a030c77d0941015e0ba81790ab200ec0208151003a05d4204802300021cac396805700c21e7c08f40618046000401d817502de14f4563936b008210249d58151003a04bc099817902ce1cac396805700c2)))) (q (q (ReplayFast.packedGroup 6 0x36e2c894fe8107089c06d8082821f36cc64e40c3806602562b38002806718a4001401b919a209c4a8400380661b0435b869d0076064c04a813d025a04d419281c5043a02e40f88081000602dc6c181370186593c4d0801b0286120c364810f030a34bc325829d036e350a09bc6b70d8200cc04a813d064a04d40c981c5017207c4040812d0076000c6c180b7043a15242148d770e6a3e2c6a183bf026e1c6c1da41f183e241dc83785130a2213e4822907d20e622a406141f180760fa4282904101a614cc06141c5825a04f404a8193007600cc360824703e2123c28281c5208107c609686b704fa064c09a8095048e3e2c10f9501116a22ac1df837d0066152434e84570ad6158415f82bd0e6a25a409b820f04ae11a404786eb0d8e1ba432596ff2d0904d6192812d00763e2c5ec822f17d604f401985490d821adc1d382370e46030c09a842917fa151c5f8412d827a02540c9803b0066152436086b703e23e2c10a8325074e093425f8231025a11c4577412d807611a4a1884e51d72067c6f0812c849b04f401d86b717b608dc39180c3026a10a45ff8a1d17e508de04a85610259085601d81f10d6e0edc19241f19f161b0401d81f1064a00cc2828483016204f404a81930a921adc10a94a32082034c12e841e842b1adc34e8081016e12fc10484b312e6050c14888852a2a09fa0f8c221027a02540c9803b0066152435b869d03e202045648f8b038e0a1415883bf28de123c234820283e304f42a48595294641dc05c8595044204f404a85490d6e1a742b585611f1609c4114821115924de4161891f1222123c22b846912d208020c9c6c103260c2401985490d6e068c48c88050076013ca40891f12221a741108ac9058a025409e81ed091e1414820825d01a507b622b8469049a25a42b0823683271b0435b81a30326071e25f832483270c9435e813d012a1b0465b80330ac215ac35b81a300760fdc0968ab30f6a071c65186f50c92484a096c4ff20823c1c28295d8811b25dc0f88ff4806700ec19286b7006602dc03186c1011a120c24583e90772298c0d48e9d0f3e0114096408d864a1adc01980b7032604f41928063091e298c346808c83270c94031844b027a0ee4531879f0e261142019c6c103da00cc12e86b7064a018c09e8a63086a296c30e864b1f16020410484070d3a00ec35783b706fa08541df842903261ba4361983a84bb188c38983650d5e0972019c13d006509562208af4806710cc0f68f8b064a018c36086b7077210d404084070066296c104821500760eda10ac64b0d6e020434e837d2a020efc45786e9110e1b240a1960d29be505c14c825b05be21e4132921e84130a1425f8d4280671adc3608407086a00ec357808d0f6a0edc1e0803283db04f406581358e561e7c2288134839f065c0df41c58f6a00ec11783c12b12087c909846f06ee2b1c12a41b19caa06c20d3c43f2c9d06960e790d082ef1d04c3183690abe081cc198589038905ae224821482a300ec171414b87ba037c0f640a38cd219d435b856102a229fc0b5814b0146022418684c28147158403e844102ea3ddcbb180a3066e119c15a83a48297158435b814b030505462b086750d6e03040a5c4410fc904ae0b185612a6e544207cc4472e65003e0a5836e801b19d41d8803b275619d42248443011218f4014812b02ee03e4136951f02a200340d2820909225a3ca70400d805219d42218449011204ac01d817701f2547c0a8800f001a12440d3849682a3207420291f5032e03d430b412b8cea0ec413040f98c7a19d49d58151081206fc13680f905ae101409542618076141406480450cea112422180890c7a05dc13087df275603c41374261808a00ec9ed83ea84332034a5f8218839f073c19240db844608ba000c00101b5019e00082608023000400840238046019a096c023025903ce01180f283ab00040ea419180020642238c02314850276000809c8213008c084414d804605320b7c02302dd03de01180f68607008c18142e980020ba20dec0230379000e011800284bb000412e40cb8002032a237c0230ed9006e011801a85cb000417242038046080a063c001018d071e00081c681ab008c06a436b80460daa0d7c023035d00d6000803486df00041b740e9800203a21e5c0230795020e011808288cf000458b4135804604d20a7c023029d0656011819488cb008c6cc44638002182a230c02316351146000875e886f008c2bb44358046282a0c7c001031d085e00082168863008c277442b8002138a1fac00107e9107e01184b8882b000444544118002199a207c02317c5101e0118a72880b008c2ba43f780462782051c00101450fae011894a832700040c943e98046170213cc02304f10f8e011962287c3000452643b780462a6a1dac02315290eae0008540874f008c46b43a5800225ea05bc023016d0e5e0118a60872b008c536438d800226ca102c02304090e2e0008794870300042cd437d8046107a1bdc023149d004e000801286e30004a3c436d800229021b4c00114210d9e0008a3a86cb0004512431d80460c721b0c0232c490d7601195f486b3008c2554357800227a2195c0231681009e0008026862b008c591431380462c62188c02316050c2e0118b1c8613008c59a430180462cc217bc023167d0bbe0118b2e85cf008c5a942e38046) (q (ReplayFast.packedGroup 6 0x2a41e88124811711f421d84471f8e58443ef87e70fde0d8c25780bc803703e400d921f1506022c0b1843b0a8a1d147e3896f088e0dc423580bda3620812045c7510152049402dc43b2c9e01f4021844708d611b420b91b1011654c450d80f1108a155200dd21f0876006c314805b0c4e10ec3a88191088e46c4092405b954a016c21d815f0ea2111c0ce8629043202a607e80b68037487c22387bd07aa174c00d820b09360b6c72240238126407405480bd24320314abf84471ca23b9c077803b0bba010c0ce847900fa086421b80230fba297ca3881f105e21042062c0c5018e11e401d85d706b20e9c053830302924302063c43b088e0674b2785f111ce2ac40d140c588fa02a490c40bd811e4072054c0a90876487c22392230426485a054c043033a0b240548a07018e053a054c19d0be1029637282c7278d024e80e819d244901ee3728077852e273c03d402f84d23f2c017829280e300043be402b8d02024c01580731f0e20c441a93970bce0b4c18c8bfa80db08c45ec84bb097e2f44abf8bda80af000440596e8807b014c5eb4013862e4f2a008c56b000200cc55387f88003202c0098057005200cc000836d0f81000602b80290002060c02b8001005201dc06082210ed200440e4872b0e5a01c440587a308064ffc0198013007a00ec9d58197014e105403640778cee015e2b5800100ae060a036c6ad0771015e0098221014e00f4395856b0cba51241dc400180021114014843f01890006009872b0e5a202c01980010fde1fa41b2807100ee3a64b3d869509190006000880b06da02ba000c013007a1cac3968ea70cba0cd43a18367011e515400091b10aca015c1dc94490351015e21d80e9040a0c92009c72b0e5a040403680570f661edc01e872b0e5a15ac56380a50026047409a824900e2471c34881830882277a009c0570f6e430c405803d064a2b1c2b581650f421ecc3a880c507e621dc009867b017a4f94054850d098902a691b80a9263502f691b90c322261f24054d1c103bd0296192856b300205940528455017e0d12052c11d04920d141b2858506d501b60b2839880af1edc395872d0076015c1b280771b9a600419283a7077a107a02bc7b71b9a1cb43d0880b059a1d04294840d0f6e00f401d80570c920ebc1de822f17962f0c1bb80a880af1e8440582cd0e7e10343db872b0e5a015c5c980a50f4214a401d803d1016103439687b700ae08bc166873f0e562e4c3a08bd502ca512403680a9a43e152c2d4854280db0d04196915922a213cc8ab40578e5a1e8440582cd06ce1d04294840d0f661edc01e872b0076213c09c82990d320ae422f806d0152512c10381fd0302015c44040a9864e0fa455b406d809e31d44ab830108c2320464f8ca101be056c0c68295019a244c6fa403d8e5a00ec4058db3041e02f403687b7007a04345e98acb078208bc089403d80da1edcc00872d041e202c05e82cd06ce19ec6d9852900661cfc17c840d0e5600ec91b80cf01d64aec2c6816503064aac8af80a9032a2e4c01e8acc81d71d04067921f0ea204f4a2493ab250a4acc8f492ad0c8635c4040935f2561033e0758165011e1152036d8010e5a083c40580bd059a36cc29480330e821cfc17c840d0e5600ec3e083ad00da03ac6f4814128924eac0ea810f03960ddc067410f821e0ddc14d8d0f2a423944040410f81060a145e98d031a7e350c6a081b907b6056c0c6885710b2083449080e1283e34dc6b8808080db1cb410780bd0a52202c166873f00761d0401987c101ba487c087872b28924eac0ea83670cf60be40bb92e9251e4bac96d860902521c340368af520660744963818f0c8501b690f8175008210248b28203258601b405342038e1a10041228e2308b622ec96385e70b6239ca0eac58703aa01044404177807602f4c00820300da02040e380f6821f083c40580bd0a5200cc3e080dd1351043610a822f0c9102f6c00872d0e560d94061820f1016043c2c687c1075a36cc03880770102050c36187ef0076020c05b80f7100a02f40bb83ef054229e414f88b5115a182406f966f109a504408682d5054905de1d697c50a923dbc3258ea6817b1cac3968077010203dc087858d1b6601c40a18365018600ec14289db1a6e02f45158df108ae106c0bb8c66821f36cc395872d00e201dc040814306ca1b0c01d8751021e089cc008083016e03dca7b8431017a20147d48717225e53fc69b8a2b1be218249fb867f1ce255dc3534227821e36cc395872d00ee020401d829f17a65484c008bea821f1cac3968077010201c40a183651b6600ec1d6810f053e27644ee8bd317ba088c10a88070776192425e822728b22faa113c3210ba1043e1d68db30e561cb403880770102050c1b2803b077a0f0454c8acb153a0a1469b810f097a516411380f6845f103416685e305660d9a113c3210e2d0886395872d020301dc0808000843b085456541b99a8635040dc8bd2842b0ebc1de8bc8841f1cb41ab87e7101615ac330877e83ff200424e41858fde0612000c6b70001078e37181e283e31adc1e3400d8d6e0032005c61f001503a62f580e8802b005413141c583fe0fc20dbc6b70c61067600184450c51064ebd8821e830b1f7c1e2413d826216e2076c0ed059904de00e819c826b118cae840e98bf603a2096c221043a2462041c37d0105) (ReplayFast.packedGroup 6 0x5c4ae4886b085602120a5c0331d5d04fe01989b70be202241648f8b07462adc19880ec823f28e43da903e81e726dc28b89d081db44cc16d906881bf450416791da815f0cc41a18347226e037489940a7897e20147168925126a4e1c48f88a1282224ac0c68591044a1b2406f814b05fe5094217811f27ee59c47d4804d0c5e182401540a383220b7425f8c7c813306446518301193a619425f8595193644c4a6f813e81270a5c4e7809880b30a5c04a8089064a02c408588e70dca451c92383492f1e0d1c197809300b1026604a8089064a042c47386e5228e029c1a381a480e3042c01d80993002020c0518805000202f400887a70f6201c44c3858d075a1094325866b071603cca908d6d1f522e5461e87d10d9253fc60c8c0707be0f2422b847302ba30ca051c10b0106095c6228b9b100e000405e80110f6201c43bd858d075a192c33583670faa29e47b78c1118421b1c1ef846b189d0266c008145000202f400887b100e21dec335873d06ce063c12a80e88043042c5cd84bf0621007623c85a30f421eac3db87b30002046c00e8029030a5744057816b0e26023c22684a902be5a3cba4838e803b1edc00e84810d71007623c801d08aa02642d784810b521edc3d980a3045610840af8a2f0a720a5c51e91b10041028e3db87ab0b460004ae4809908f2007422a85af09021e843d9893703224d8cac4884f1cba11dc36f845901da5c244e780f50e91007604c85af090211e42d185a90f421edc3d9843f014605dc00095c9126e0644546816d30625a3c00e4177887e0004ae4822b08420644546816d08520072051c48103e502660d184790b5e12042d185a90f421edc3d9858d05e601ac00095c908ae028c4e0804f025a112c0bb8cb7198a007422e964f0132325c0c49491032a590a04cd5392a8a212a00ec4770302026400e886b2ca20c3a0bbc549025a028c22b81770b9e247c490891110b206a418481ed1096026417741a9923e24440c881ad023e06a4b278cad013254e464841a9923e24440a18c7b031a25a42bc8c7909923dda0d1c479089d065618d8066801b00340f54109801a04220b7c00d02dd03de00680f682170034085408b801a022a0c8c00d0345035600680d4830300341b5417d801a06ba0bbc00d11d105ae00689d482d300345554165801a107a0b0c00d080d01fe006807e82bf003431f415b801a0eda0abc00d07690536006817c816f003405b4145801a081209ec00d06f504e6006977e826f003431b4135801a0c72099c00d06b104a6006947e823b003433c4117801a338a089c00d04e1043e0068bda821b00346ab4105801a354a080c00d1aa103f60068cfe81f3003466d40eb801a33ea052c00d177d01de0068d4a80b7003467c403586b603a4b2788fb026d006e00d80f101d6010c21d837308fa121ca34800d064a296c3be81bd086a00d4268401b803605041a9401b81e2296c3be80eb036a0034075819d0036124c078877d04e6175c02d81bc80370034075843b01e20dcc1928a5b0efa01ac00d8043033a01dc23c80f906b2103c2cf80a501fa409c1418037250213d493640fd81e203ac3be8a5b0369029604490d1136e431c14180a481f300d442284b081e31114075c07701d6488c1a4928081d700344e7829702160c94031c06301031b940444077864a451c03180890dca01dc222800d064a451c03180890dca01dc021913522961d5c3be9143087603ac8a28507010103ae006913b22960c94075808109ea450423c8133227a0d6c24d8d7281d700348a590a50a1e0202067c039136a4d443409123217a0cec8e6403586b604cc01a40cd801a0202022c0cd008a00a406240cd81860224192843d08860244807913920a244ec082805112e9029e02281bf064a05e400c802900ee239c1979360812303341a4906b019a1c8c04881b30031024604880cd014e0d241914091888603341a480890c2a02444a688711186577c90a4091819a0d2480e800d04e60c9422180cd014e0d2439180890c2a07e413d8019105a185c08b839b01225b4c295871d093e05f2066c089019a033c81680eb2496039c140922681d740b4221928104960c92067c00d0052273c14b810b01120c9411c84ce819b0034044907d005225ac83c8297021602e63728324814f022416d80a70d120154835832f20d1029e04482db069241aa051c9a12d1d02269128089250645241a0832f247203749074089a2920d249124085933e05a2037c00d014d015655b9682801f00340858315097e3182006d733001a110cb338055019a29fc2238183083220340079541037e0d4202ac00d0886111c2ee867100de487c0518afd04c900de783945d0e8a5d8a006ca7f036e00dc014800d02d611242a496670d6e01bc24b858d0bba19c4192957f2a82218427593f3029a50bc1cb4037acce1adc03784910bba19c401d95410dc606dc53f8c2f011254d4220807d010a0334b08921f244a41ac90b9215234e09940a297d7006e02cc1fe8055048202e445d83a9103e473c09080ad004d03362ee8671064a55fcaa08bc704f212ec0ab40cb8316263a063c1c1004503160df8018817b000406540a980762f62049d1e1012605848518ea120fd024e23290d0811702a41ac4023a42a006e80e8093088a0c94011808f243e006c24380f90bae11f4223808b0ea2))) (q (ReplayFast.packedGroup 6 0x17c192400b801604a202fd6070156059402f8113020a0434112813900fa043c1c380cd0aa2051c2ca8727124607fc4b380770ec210a4398976280fb017c00f96370321017e055801f00be12fc18082110ca201f414289fb2c6e08c203ec05f097e08441c380aa80bf581c0558d55070e581c0548d55015619440b2805f3062352439a808500fa2652042d60702ca60c46a495191a9e1b7c4b180b7041101f6b03816500be60c46aa948f0411017eb03821f00ce040c01d80830152355409c80ab0ca22ab455481650006007c670808907ba1b24049825100be074c384807d1a9e223c44988911a92063443e89670e6a07ec14481d7132a149430a86350109024e8d380ab2c0e338403380a9043e355409c8651003e328c0b2800304ee094c682807d1a92350ca4780d112c65044a12829905d60eb404940b78996153448089112f7625a420d8457095d02ae0559607188902be07f820d0246109a055c10b038e0c2a049c1490e4e093c3b1408788d210a40748fd303ee12bc26f84e106ca085c04396fa80f7168cb0380032c0201ea02ec3850ab5001e11286c909aa2014a0f8e93012654844b0891f124a249c02e83b306fe504449a800681431b2444989590e121bbc128864b051d0176364891f124a24aca089387126a22dc3848915132e1bb40e182fc800f2014364899715d6193c3a9805d0cfa1a9c4a19397271e0284154800701c6195417f40a1854a0bec0728258813f0f0cac440938c9a1b14ab640858cfa1e149e5408188523dda03ec56127f901ee234943100a6168c75c819f09ca3782028c00100a500ae39b8fcb052618b40288609115a22840154067803a407202ac0c908b900fe0a48c5e803b007489a90c106760d341a991fd01ba484a00ec039006600740358023007e05d48b480bf25ba388c45d88f5003e575401d8041243e2b3c20492931b4259f4965851f088216c413a401da26a00e4019806b004600fc0ba803b008206fc0838409025e0154033807b1c4622fc4a387b7003a512ca1088ed2b1a0874957407b80d6008c20580390066125a033c041007605d401c8033007e102402a8107019a023c0a58067302629d40b48c1f01ed019e01d81bf019a1edc95096071a56056c10483bd242501560358023007e041c0908041037e02fc033814b0592575402a922680cf00fc03580231c4622ec47a8039243e3e6c073805525be484422d967d259a147c22085b102a9015601f806b0046388c45d88f50072487c19e928b0e0a0d7c26d92870a3e11042d881dc807f01ac01c80c70046487c27980bf243900e601f8445089205e42b3807d185202dc01c81e109d6044201cc03f04e601f42b3844900f60b442228039092230a405b80c900ce15ac0bc805514ca34ac0b740558ac204ec44497e0807301f401f82730ace05ec0b9856102f211248d8807b05920b4422280ab00ce00e461480b7003a313406984eb07da1014067403980aa078401c904080fb00fc139807d0ad605e422491b1034e09b408d835280f700fc13982d1088a112400f832502f215842b3807b02fa058409e980d152608b203dc01f0102064203cc01f0321011604a8080807f023c19282d1088a1124085801f01121b9458940398afe3cc454785fb1e3d009ebc7801f807e00e40138045003e02e403c8689014203ca03cc0b90072009c01495bf008a26dc044803f003e04cc3db89c70a262744222807b064900fe01c8084803f3e2c01c80270266011416483a3003e00a404a8ab70221007e01c8133008a007c8fa87b506a5007e09982c907460e6c022803f2e3e007c08d864515720cfa00fc04502660b241d1839b007e0e841cf80391c2a007c11a80030be226dc05786a4807f0a3ca4480fa8073053c01f803900ab02dc19240398072009c16481ab012610fc4d0403f827e009c022803f0ac22a2a01fc13f004e0114014803f01a61584164814b1bc100fe01c802702660ca401f80928073009c01c80290592045409f89bd008a022403c813300aa140428980df0bee07140ec809306c205ec04f4055822a009c01c802923c201540444039822a00e48f08045011201e409f89bd0336145c02a4039822a066c0228115011201e409f89bd0a2e4ebc45d88c5104220e41648115029e011409f8039004e112421e83252fa617e405b96c10932537c13996c90b0200ec1f18822829f159c013413f804e047e0508445023d0286221801a80ab0c9437280cc804f01141648055022a022409f803f0266097c0a58027014201e450383310696066c06e8d62829700ec1f4413f808a060a099c0450266060c05c893723c60284164803b06c104ce19280b923c624dc02282c900760f2c1f4814f2c0e047c3e185a3012606ac2b084e9016d047e01480928173000c05c81159616000a05cc56700a901161648045007621ac1ae404580aa025402a8179008a01540bc85f101124c440cc82a70172042a076c449008902162b58055810a045407689d10c52015434491f5207e0b242f8801b0eb2111c0c1806f08720c944d0813281db021408a808900aa1a2430891f5207e00ec164850b1496104c4608931023e1ca438380ed1f16565a08fc055010a0454344903f01121d648f84115822a000a02ac055010b00cc49b4055823e00cc2f8813f00aa00ec7c580010f6e175c0a586270092) (q (ReplayFast.packedGroup 6 0x6fa01bc01f001e5e3c01b403f93520cbc1a390be806f01ac0118347218900be94e80bb253500ae035802306820cbc94b4021828a10a4092400f803a09cc1c18f8b0019001e7c580030076581c04186c10112042c00680ef064a051401086e500f6001c2a485610b6a003a003c32502ae03bc00680072e8a095a003c32502ae022408586e5028a03bc00684bf000e154c6304007801a025c72f805a80073e2c00f801300f2581c01d8003009e00ac00689ef13e61fc460880a7097e303c3c8805701de5be4003402b804a00ac00f96070a9205b4192808f027a021c219812b085200da015cf8b00f2007c0f196070076013c009802f007e00ac180838505ed00fe009801f00f2581c01d804f005e328c1c28ccc805f078c90f8561008a00bc48c8ca3199a32dc65f87352f320c14391864b01e2299a017c02b0602149c184402b897e60bc49380a08027581c009802b005e0eb47c5807700ba33941e983c917720204028402f8056004c7c582d9022e12fc4028143005e02c401d8bb90b2a0524046402f802601dc00182f2805701b40098ce1013e00fa009d60700ba004c0428cfc8027004c1c2805f00ba01f4032855a802700ec5de82cb070a017c00981ef031a288c67b807b19d1004e01d8bbd077a0164024808f07ce007c63e801300a20f2480f838500be0b2c39b88b510ba294c52b8083005601fc674402b8e6e22d442688b1113222b41de83d71b0e288c01780b3016a02bc0268355024e3e1a009c38500be0b2c39b88ad114222d4472884d10ba00ec5de83bd07ce294c52b8083003e01640458ce9097a0e4c6c38a2b1be250247e5802b0cfe18b432780131b39022e5de807f80f633dc1c8814280bf050cb0380eb00b2012401d80a52e8a009407e405d80b20094024403f80a2007cb0394c92b1234ac02783ad18fa0644051818b100a00fc0a1405181f2014466e832b2c0e33647c5805d19a50146b0380031016014402f803b176d017e00883ad2c0e3364195805f00fe34ac639405f99a603e4195960700be3362042c07d01fa3e2c672814300762f042ca83bd2a410176032805c8103525c0a1407f81f2036c66b407d8476050c03e82d92e8a054203ec01f1a560b7203bc01f18e90166139805880db007c63e406984360114151405980d201641e7958900b101a602c801f2a3a028c19240658aa2050a02fc011075a17bc0a14059801a01640248383000200744e7405980b20034024814300be01940e3823a80cb0e242a8855b0a4e054202fc143001a0164403960700920b2c67e82230ca20e246968fcb116233a44b380d119ea016e21480e91fa61584af983070102058c398803705ca026c391906280b3581c006804901d6016407e89bf116a249c0a1814700b50166b038003001a012402c805b8076029202cc80b00a2050c0fa805a80930124b038c2080930c4c08584bf0092003401d8b8f07f600ec5c78595028501260a18313021612fc112880500922e3c2ca85d1124221641fc8fb7182d014e90f8045218101261e6801f1801000633b80011b6600e400e800b80e20e0c0064001957e19dc07680c1032e00040624009801217b4337861f0092014c0a2800b04f5014e004866f079e0b2400681a100a6002cb064053806a30bc15d4049a9660a2c00c4009ac0e00d4226807f00a610b4024821704e600cc57a818300aa01643db805f092212a43d883ff0011017e06b82e1051a0c7c0ed4059891a23ac24b84a9063e0b8415b828c80a709cc01a844d0c760b240294049806a01fc139844d0c762bd4164804900a7019406a8aec809311ac0bf4035806a014c221844700920f3457a87d3046607a2024c0350cee110c21c844700762bd43e98049064a0c347bb805900be487c04581bf2c9e12d420e828c80bf111c22180350fa60164192804915ea19dc02980330872188406a810907c201a4258831f015a2a7a02cc03b10d60fd201ac035008f10640628352806b00d43108047026e047431c81c8808f111c0234035888e00d4023c06f157d00d62218033006a0bcc029403580a6110c21c8621008e34ac01a4047808e0ce40df82a2806b00cc72a804705e20eac019832505d6011cb03847d006a022c06a921e80a7110c22380c10fa6012401d86772c0e10e4310864b003e0c940c8804f026a04f409689a11fa603a404e82e9070216b404c816d072a0dfc90f4009830e00247cd87bf15c208f2022c03900a603b414b89cf0216011419240538072025407689cf228e024408f8058807b0684006c06d00ee017cb03801f002200ec006830104620f24173818b007a0594142854b06ea08a201ec113100a00441d6803f0509003602f803b0002202c03b96070006007c006803d00a6040201ec0011016000c01e84bf100a00441d680011016014c65083c91a82032c01f400d80be00ec03b9607003e15b41928083001a0042036c07700be581c00f80110076020c192816500da01ec03e800d897e064406683c9158e003203ec011075a044c1008285100a2364a404077ac0e01dc1be801f1946041410f805f000601f469c80e10ad600444058001017a0f2469283d90316064c42b88df041a37c40a980530836618c07b8d4f0846352203ec0772c0e007c651805f01560dd42b58d4900222b1c05e83c91a0a34941bc81e5032501deb0380a880bf) (ReplayFast.packedGroup 5 0x1f16000400f80090025000600f8273011e0094009828d000a001c00080028013000407a4005ad9a00066958005003a002c000808f00790016004800b000200e401182730026002c01a86c10112005c00a800507ca0cb402581b1003100260058001001a00a40048324801b006c00580350d8201140cb8013002a0014008802100621d647fd823f0a162314460800f1072243c19985570032147c098802704e65b04039800d0096079c02a8c8480370d4c06e801b0025009e0058001004700f4009400b9a56002a00dcaaf0035002e011856b0026009c047800a804f15ac4e7829700e1008e009971f0079000e17a8002800b001489c4021800a450a00dc005214900660029132802f001489b4015800a403a009c00522690046002914a801f001488e400d800a44ea003c25b002500160618015001a001400389cf04f6003c00c4007802200540858005002e011406080350036189c03780ef000e032422983f5151a00841924007802a001c002804515ea00ec06081970282003417982ed0f6e0ab415788db085651a41c68c25005a014a00bc00d007d0056002829704e600d4008c027001a48041979214801b003400a862701ba004200ac047001b00dc0118005001a00bc019801501820bac155882d2d06060a00ac023001a00dc002828d04b620b49b5978301b2005a006c01f006e008c002829700560114ac48033018206c4006801526d5003600680050efa068480e8041050e0d3c0b34041837600ec44088ff023100460089630806f00ec0118005003e00dc416804102620114b4180c100664024bd34041800a00ac01cc02f030500de0028297051a18f401b8715125a2b1cae84037804620b2017c549005201a2015c00501b243041a682668047090c0228005005600dc12180232c2a0e6c9f2936b003e0114019800504e600bc57a93a10fc2261ca3b96cd02b20b0201bc24300460e74618936b008a001401c8075039a00da01cc5f504d60184000814c806f090c0118c310bea00145fb828c805f073c12140238046090c02280050057073c0604023800a0a3412d8273048606fc0cb8002801f187c0008128800b01ac01c8041001e00ac01183410009003e01b80bf008a010401c801f001e01ac0338341065e00ba020c041006f00e40078037006a0674002834d009d00e6007806b0072102c01a819d009a010c1928023065e4d840244043808606fa026c03906a6003c06e804c809f0694024404d806a274c19280630093023c0854039807201240358067065e00dc05f801f001e480490480bb240d012601b80418082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37889 : (runProg 6 (evenMask 217) (s37889,get4 s37889 0) p37889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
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
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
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
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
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
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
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
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h76 h82 h88 h90 h92 h100 h102 h104 h106 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3270 63),Z6713,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z4224,(R (R Z7491 u24 24) u88 88),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5193,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6064,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3521,(R Z6971 u92 92),(R u76 Z178 76)⟩,⟨Z984,Z4482,(R (R Z7565 u24 24) u88 88),Z984⟩,⟨(R u102 Z1959 102),Z5341,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2707 49),(R Z6202 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z357,Z3716,Z7146,Z357⟩,⟨Z1167,Z4724,Z7703,Z1167⟩,⟨Z2145,Z5600,Z2145,Z2145⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6386 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z3902,(R Z7251 u82 82),(R (R u76 Z614 76) u92 92)⟩,⟨Z1403,Z4892,Z1403,Z1403⟩,⟨Z2330,(R Z5847 u106 106),Z2330,Z2330⟩,⟨(R Z3123 u92 92),Z6548,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,(R (R Z6796 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4272,(R (R (R Z7508 u24 24) u88 88) u92 92),(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),Z5218,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2570 113),Z6100,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,Z7031,(R u65 Z226 65)⟩,⟨Z1037,Z4530,Z7587,Z1037⟩,⟨Z1984,Z5368,Z1984,Z1984⟩,⟨(R (R Z2774 u38 38) u62 62),(R Z6230 u82 82),(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩⟩,⟨⟨Z406,Z3759,(R Z7187 u82 82),Z406⟩,⟨Z1280,(R Z4777 u106 106),Z7728,Z1280⟩,⟨Z2191,Z5657,Z2191,Z2191⟩,⟨Z2961,Z6410,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z658 79),Z4000,(R (R Z7293 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1482,Z5073,Z1482,Z1482⟩,⟨(R u126 Z2377 126),Z5956,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3209 126),Z6584,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,Z6881,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4328,(R (R Z7525 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1854 100),Z5262,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2633 113),Z6139,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z275,Z3637,(R (R (R Z7083 u24 24) u88 88) u92 92),Z275⟩,⟨Z1071,Z4636,(R Z7647 u92 92),Z1071⟩,⟨(R (R Z2051 u36 36) u38 38),Z5405,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u126 (R u102 Z2799 102) 126),Z6307,(R u126 (R u102 Z2799 102) 126),(R u126 (R u102 Z2799 102) 126)⟩⟩,⟨⟨Z459,Z3800,(R (R (R Z7209 u24 24) u82 82) u88 88),Z459⟩,⟨(R u26 Z1299 26),Z4801,(R Z7818 u104 104),(R u26 Z1299 26)⟩,⟨Z2237,(R Z5733 u106 106),Z2237,Z2237⟩,⟨(R u127 Z3050 127),(R Z6454 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z702,Z4044,Z7348,Z702⟩,⟨(R u26 Z1517 26),Z5100,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5996,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u126 Z3227 126),Z6616,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,(R (R Z6932 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z951,Z4422,(R (R (R Z7548 u24 24) u88 88) u104 104),Z951⟩,⟨(R Z1893 u38 38),Z5299,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2681 100),(R Z6176 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3683,(R Z7113 u92 92),(R u15 Z309 15)⟩,⟨Z1110,(R Z4668 u106 106),(R Z7678 u92 92),Z1110⟩,⟨Z2122,Z5460,Z2122,Z2122⟩,⟨Z2855,(R (R Z6362 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3854,(R (R (R Z7231 u82 82) u92 92) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1355,Z4855,Z1355,Z1355⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5821 u106 106),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3094,Z6500,Z3094,Z3094⟩⟩,⟨⟨Z721,Z4168,(R (R Z7408 u24 24) u88 88),Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5168,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z6026,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z6663,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3274 63),(R Z6731 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4236,(R (R Z7496 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5200,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),Z6072,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3531,(R Z6980 u92 92),(R u76 Z184 76)⟩,⟨(R Z992 u24 24),Z4492,(R (R Z7571 u92 92) u104 104),(R Z992 u24 24)⟩,⟨(R u102 Z1969 102),Z5348,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2727 113),(R Z6210 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z375,Z3725,Z7159,Z375⟩,⟨(R Z1176 u88 88),Z4757,(R Z7714 u104 104),(R Z1176 u88 88)⟩,⟨Z2149,Z5606,Z2149,Z2149⟩,⟨(R u49 Z2927 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z618,(R Z3946 u106 106),(R (R Z7276 u82 82) u104 104),Z618⟩,⟨Z1412,Z4899,Z1412,Z1412⟩,⟨Z2345,Z5857,Z2345,Z2345⟩,⟨(R u63 Z3139 63),Z6556,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨Z35,Z3325,(R (R Z6803 u24 24) u88 88),Z35⟩,⟨(R u79 (R u76 Z785 76) 79),Z4292,(R (R Z7512 u24 24) u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1796 100),(R Z5240 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2593 u82 82),Z6111,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z237 65),Z3595,(R (R Z7041 u82 82) u92 92),(R u65 Z237 65)⟩,⟨Z1048,Z4537,Z7626,Z1048⟩,⟨Z2015,(R Z5390 u106 106),Z2015,Z2015⟩,⟨(R (R Z2779 u38 38) u62 62),(R (R Z6240 u24 24) u88 88),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩⟩,⟨⟨(R u1 Z426 1),Z3763,(R Z7194 u82 82),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),Z4782,Z7755,(R Z1286 u90 90)⟩,⟨Z2204,(R Z5680 u106 106),Z2204,Z2204⟩,⟨(R Z2986 u62 62),Z6420,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z671,Z4008,(R (R Z7309 u24 24) u88 88),Z671⟩,⟨Z1497,Z5080,Z1497,Z1497⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z5964 u82 82),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u126 Z3214 126),Z6594,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3394,Z6896,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4344 u106 106),(R (R Z7529 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1864 100),Z5266,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2645,Z6148,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z283 102),Z3644,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u102 Z283 102)⟩,⟨Z1076,Z4644,(R Z7657 u92 92),Z1076⟩,⟨Z2083,Z5410,Z2083,Z2083⟩,⟨(R u63 Z2815 63),Z6319,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u26 Z478 26),Z3814,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u26 Z478 26)⟩,⟨(R u26 Z1303 26),Z4811,Z7836,(R u26 Z1303 26)⟩,⟨Z2242,Z5739,Z2242,Z2242⟩,⟨(R u127 Z3061 127),(R (R Z6468 u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z706,Z4130,Z7395,Z706⟩,⟨(R u126 Z1535 126),(R Z5131 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2469,(R Z6002 u104 104),Z2469,Z2469⟩,⟨(R u63 Z3233 63),Z6628,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z139,Z3467,(R (R Z6946 u24 24) u88 88),Z139⟩,⟨Z964,Z4440,(R (R Z7552 u24 24) u88 88),Z964⟩,⟨(R u102 Z1899 102),Z5305,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u100 Z2685 100),(R Z6182 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3689,Z7122,(R u79 Z328 79)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4682,(R Z7682 u92 92),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2131 u106 106),Z5484,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2881 u24 24),(R (R Z6367 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z555 79),Z3861,(R (R Z7236 u82 82) u92 92),(R u79 Z555 79)⟩,⟨Z1366,Z4877,Z1366,Z1366⟩,⟨(R u76 Z2287 76),Z5826,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3099,Z6516,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z727 15),Z4176,(R Z7429 u92 92),(R u15 Z727 15)⟩,⟨(R Z1627 u24 24),(R Z5173 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2525 113),(R Z6035 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6675,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R u126 Z3294 126) 127),(R Z6753 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4244,(R (R Z7500 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5204,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2546 49),Z6083,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z194,Z3540,Z6989,Z194⟩,⟨(R (R Z1019 u82 82) u88 88),Z4502,(R Z7575 u92 92),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5355,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2738 113),(R Z6216 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z380,Z3733,Z7163,Z380⟩,⟨Z1181,Z4764,Z7719,Z1181⟩,⟨Z2153,(R Z5635 u106 106),Z2153,Z2153⟩,⟨(R u113 Z2943 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z631 15),Z3978,(R Z7282 u82 82),(R u15 Z631 15)⟩,⟨Z1465,Z5060,Z1465,Z1465⟩,⟨Z2352,Z5864,Z2352,Z2352⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6566,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R Z6824 u92 92),(R u1 Z39 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4300,(R (R Z7516 u24 24) u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1800 100),Z5245,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2609 49),Z6118,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z247,Z3616,(R Z7047 u82 82),Z247⟩,⟨Z1057,Z4542,(R (R Z7636 u92 92) u104 104),Z1057⟩,⟨(R Z2025 u104 104),Z5394,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u126 Z2788 126),Z6275,(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨(R u65 Z440 65),Z3773,(R Z7199 u82 82),(R u65 Z440 65)⟩,⟨(R u26 Z1291 26),Z4788,Z7761,(R u26 Z1291 26)⟩,⟨Z2215,(R Z5690 u106 106),Z2215,Z2215⟩,⟨Z3018,Z6434,Z3018,Z3018⟩⟩,⟨⟨Z690,(R Z4024 u106 106),(R (R Z7317 u24 24) u88 88),Z690⟩,⟨Z1502,Z5084,Z1502,Z1502⟩,⟨Z2401,(R (R Z5975 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u126 Z3219 126),Z6600,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3405,(R (R (R Z6903 u24 24) u82 82) u88 88),(R u1 Z92 1)⟩,⟨Z917,Z4352,(R (R Z7535 u24 24) u88 88),Z917⟩,⟨(R u100 Z1868 100),Z5289,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2665,Z6159,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z289 102),Z3651,(R (R Z7092 u24 24) u88 88),(R u102 Z289 102)⟩,⟨Z1084,(R Z4656 u106 106),(R Z7664 u92 92),Z1084⟩,⟨Z2089,(R Z5436 u106 106),Z2089,Z2089⟩,⟨(R u127 Z2837 127),Z6344,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3826,(R Z7217 u82 82),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1307 26),Z4836,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2254,Z5744,Z2254,Z2254⟩,⟨Z3071,(R Z6480 u92 92),Z3071,Z3071⟩⟩,⟨⟨Z712,Z4146,(R (R Z7400 u24 24) u88 88),Z712⟩,⟨(R u126 Z1542 126),Z5140,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2478,Z6011,Z2478,Z2478⟩,⟨(R u63 Z3238 63),(R Z6638 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3495,(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z164 u36 36)⟩,⟨Z969,Z4448,(R (R Z7557 u24 24) u88 88),Z969⟩,⟨(R u102 Z1906 102),Z5314,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u100 Z2690 100),(R Z6190 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3694,Z7131,(R u79 Z340 79)⟩,⟨(R Z1127 u82 82),Z4696,(R Z7686 u92 92),(R Z1127 u82 82)⟩,⟨Z2137,(R Z5491 u106 106),Z2137,Z2137⟩,⟨(R Z2885 u24 24),(R (R Z6372 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u76 Z595 76),Z3868,(R Z7240 u82 82),(R u76 Z595 76)⟩,⟨(R Z1390 u92 92),Z4881,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2301,Z5833,Z2301,Z2301⟩,⟨Z3109,Z6528,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z732 15),Z4190,Z7440,(R u15 Z732 15)⟩,⟨(R Z1631 u24 24),Z5179,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2529 113),Z6044,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),Z6684,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3298 127),(R (R Z6779 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z757 79),Z4254,(R (R (R Z7504 u24 24) u88 88) u92 92),(R u79 Z757 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5211,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2550 49),Z6091,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3566,Z7027,(R u1 Z213 1)⟩,⟨Z1023,(R Z4525 u106 106),(R Z7581 u104 104),Z1023⟩,⟨Z1977,Z5360,Z1977,Z1977⟩,⟨(R u113 Z2745 113),(R Z6223 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3745,Z7171,(R (R Z402 u88 88) u104 104)⟩,⟨Z1254,Z4769,Z7724,Z1254⟩,⟨Z2157,Z5643,Z2157,Z2157⟩,⟨(R u113 Z2953 113),(R Z6402 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3986,(R Z7289 u82 82),(R u79 Z647 79)⟩,⟨Z1471,Z5067,Z1471,Z1471⟩,⟨(R Z2370 u38 38),Z5922,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3164 127),Z6572,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R Z6841 u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z4318,(R (R Z7520 u24 24) u88 88),(R u79 Z793 79)⟩,⟨(R u100 Z1847 100),Z5255,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2622 113),Z6127,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z261,Z3620,Z7058,Z261⟩,⟨Z1064,Z4628,(R Z7640 u92 92),Z1064⟩,⟨Z2038,(R Z5400 u106 106),Z2038,Z2038⟩,⟨(R u126 Z2794 126),(R (R Z6294 u24 24) u88 88),(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨(R u65 Z449 65),Z3793,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z449 65)⟩,⟨(R u26 Z1295 26),Z4794,Z7768,(R u26 Z1295 26)⟩,⟨Z2223,Z5728,Z2223,Z2223⟩,⟨(R u63 Z3031 63),Z6446,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z694,Z4034,(R Z7339 u92 92),Z694⟩,⟨Z1508,Z5091,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5990,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u126 Z3223 126),Z6608,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,(R (R Z6910 u82 82) u104 104),(R u65 Z116 65)⟩,⟨Z941,Z4356,(R (R Z7542 u24 24) u88 88),Z941⟩,⟨Z1885,(R Z5294 u106 106),Z1885,Z1885⟩,⟨(R Z2672 u36 36),Z6168,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u102 Z293 102),Z3666,(R Z7107 u92 92),(R u102 Z293 102)⟩,⟨Z1094,(R Z4660 u106 106),(R Z7673 u92 92),Z1094⟩,⟨Z2104,Z5450,Z2104,Z2104⟩,⟨(R u127 Z2847 127),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z530 15),Z3831,(R Z7222 u82 82),(R u15 Z530 15)⟩,⟨(R u26 Z1311 26),Z4851,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5817 u106 106),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3087,(R Z6492 u92 92),Z3087,Z3087⟩⟩,⟨⟨Z717,(R Z4161 u106 106),(R (R (R Z7404 u24 24) u88 88) u104 104),Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5144,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,Z6019,Z2503,Z2503⟩,⟨(R u63 Z3244 63),Z6655,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3505,(R (R Z6956 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z974,Z4458,(R (R Z7561 u24 24) u88 88),Z974⟩,⟨(R u102 Z1955 102),Z5321,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2695,(R Z6195 u82 82),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z346 79),Z3703,Z7136,(R u79 Z346 79)⟩,⟨Z1142,Z4712,Z7693,Z1142⟩,⟨Z2141,Z5500,Z2141,Z2141⟩,⟨(R Z2907 u88 88),(R (R Z6379 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u76 Z606 76),Z3884,(R Z7245 u82 82),(R u76 Z606 76)⟩,⟨(R u26 Z1396 26),(R Z4886 u106 106),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2317,(R Z5840 u106 106),Z2317,Z2317⟩,⟨(R Z3119 u92 92),Z6539,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z739 15),Z4202,Z7481,(R u15 Z739 15)⟩,⟨Z1659,Z5184,Z1659,Z1659⟩,⟨(R u113 Z2533 113),Z6052,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3262 127),Z6696,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3271 63),(R Z6714 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R Z4228 u106 106),(R (R Z7492 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5195,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6067,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3524,(R (R Z6975 u92 92) u104 104),(R u76 Z181 76)⟩,⟨Z985,Z4484,(R (R Z7566 u24 24) u88 88),Z985⟩,⟨(R u102 Z1960 102),Z5344,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2717 49),(R Z6203 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z360,Z3718,(R Z7152 u104 104),Z360⟩,⟨Z1168,Z4751,Z7707,Z1168⟩,⟨Z2146,(R Z5601 u106 106),Z2146,Z2146⟩,⟨Z2912,(R (R Z6387 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z3926,(R Z7255 u82 82),(R (R u76 Z615 76) u92 92)⟩,⟨(R u26 Z1405 26),Z4894,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2342,(R Z5848 u106 106),Z2342,Z2342⟩,⟨Z3124,Z6551,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,(R (R (R Z6799 u24 24) u88 88) u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z4282,(R (R (R Z7509 u24 24) u88 88) u92 92),(R u15 Z766 15)⟩,⟨(R Z1787 u36 36),Z5220,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2572 113),(R Z6102 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3591,Z7035,(R u65 Z227 65)⟩,⟨Z1038,Z4532,Z7601,Z1038⟩,⟨Z1999,Z5369,Z1999,Z1999⟩,⟨(R Z2776 u38 38),(R Z6232 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z408 1),Z3760,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z408 1)⟩,⟨(R Z1282 u90 90),Z4778,Z7731,(R Z1282 u90 90)⟩,⟨Z2197,Z5658,Z2197,Z2197⟩,⟨Z2965,Z6412,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z659 79),Z4002,Z7304,(R u79 Z659 79)⟩,⟨Z1494,Z5075,Z1494,Z1494⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5959,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u126 Z3210 126),Z6587,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,(R Z6884 u82 82),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4338,(R (R Z7526 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1858 100),Z5263,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2634 113),Z6140,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3639,(R (R Z7084 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1072,Z4638,(R Z7648 u92 92),Z1072⟩,⟨(R (R Z2052 u36 36) u38 38),Z5406,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2806,Z6311,Z2806,Z2806⟩⟩,⟨⟨(R u26 Z465 26),Z3810,(R (R (R Z7210 u24 24) u82 82) u88 88),(R u26 Z465 26)⟩,⟨(R u26 Z1300 26),Z4802,(R Z7821 u104 104),(R u26 Z1300 26)⟩,⟨Z2238,(R Z5734 u106 106),Z2238,Z2238⟩,⟨(R u127 Z3051 127),(R Z6456 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z703,Z4125,(R Z7355 u104 104),Z703⟩,⟨Z1528,Z5115,Z1528,Z1528⟩,⟨Z2454,Z5998,Z2454,Z2454⟩,⟨(R u126 Z3228 126),Z6619,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,Z6935,(R u65 Z128 65)⟩,⟨Z960,Z4426,(R (R (R Z7549 u24 24) u88 88) u104 104),Z960⟩,⟨(R Z1894 u38 38),Z5300,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2682,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u15 Z314 15),Z3684,(R Z7114 u92 92),(R u15 Z314 15)⟩,⟨Z1111,Z4676,(R Z7679 u92 92),Z1111⟩,⟨Z2125,Z5461,Z2125,Z2125⟩,⟨Z2859,(R (R Z6363 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3858,(R (R Z7233 u82 82) u92 92),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1356,Z4856,Z1356,Z1356⟩,⟨(R u76 Z2278 76),Z5823,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3095,Z6504,Z3095,Z3095⟩⟩,⟨⟨Z722,Z4170,(R (R Z7409 u24 24) u88 88),Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5169,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z6028,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),Z6667,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u126 Z3291 126) 127),Z6742,(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z4238,(R (R Z7497 u24 24) u88 88),(R u79 Z749 79)⟩,⟨Z1712,(R Z5201 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R Z6076 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3536,(R Z6981 u92 92),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1006,Z4496,(R Z7572 u92 92),Z1006⟩,⟨(R u102 Z1970 102),Z5349,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2731 113),(R Z6211 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3726,Z7160,(R Z377 u24 24)⟩,⟨(R Z1177 u88 88),Z4760,(R Z7715 u104 104),(R Z1177 u88 88)⟩,⟨Z2150,Z5630,Z2150,Z2150⟩,⟨(R u49 Z2930 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z621 15),Z3950,(R (R Z7277 u82 82) u104 104),(R u15 Z621 15)⟩,⟨Z1447,Z4901,Z1447,Z1447⟩,⟨Z2347,Z5858,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6559,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,(R (R Z6804 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4294,(R (R Z7513 u24 24) u88 88),(R u79 Z786 79)⟩,⟨(R u100 Z1797 100),Z5241,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2594,(R (R Z6114 u24 24) u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3613,(R Z7042 u82 82),(R u65 Z238 65)⟩,⟨Z1051,Z4538,(R Z7633 u92 92),Z1051⟩,⟨Z2016,Z5391,Z2016,Z2016⟩,⟨(R u126 Z2781 126),Z6244,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨Z429,Z3764,(R (R Z7195 u82 82) u104 104),Z429⟩,⟨Z1287,Z4784,Z7756,Z1287⟩,⟨Z2210,Z5683,Z2210,Z2210⟩,⟨(R u126 Z2992 126),(R Z6424 u104 104),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z680,Z4018,(R (R (R Z7313 u24 24) u88 88) u104 104),Z680⟩,⟨Z1499,(R Z5081 u106 106),Z1499,Z1499⟩,⟨(R u102 Z2389 102),Z5968,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u126 Z3215 126),Z6595,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩⟩,⟨⟨⟨Z88,Z3395,Z6898,Z88⟩,⟨(R u113 (R u65 Z857 65) 113),Z4346,(R (R Z7530 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1865 100) u104 104),(R Z5285 u106 106),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2647,Z6151,Z2647,Z2647⟩⟩,⟨⟨Z284,Z3645,(R (R Z7089 u24 24) u88 88),Z284⟩,⟨Z1081,(R Z4650 u106 106),(R Z7658 u92 92),Z1081⟩,⟨Z2084,Z5412,Z2084,Z2084⟩,⟨(R u63 Z2823 63),(R Z6322 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z481 u12 12),Z3816,(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z481 u12 12)⟩,⟨(R u26 Z1304 26),Z4827,Z7839,(R u26 Z1304 26)⟩,⟨Z2243,Z5740,Z2243,Z2243⟩,⟨(R u127 Z3062 127),(R Z6471 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z708,Z4140,Z7396,Z708⟩,⟨(R u126 Z1536 126),Z5132,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2475,(R Z6004 u104 104),Z2475,Z2475⟩,⟨(R u63 Z3234 63),(R Z6630 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z141,Z3488,(R (R (R Z6947 u24 24) u88 88) u92 92),Z141⟩,⟨Z965,(R Z4442 u106 106),(R (R Z7553 u24 24) u88 88),Z965⟩,⟨(R u102 Z1900 102),Z5307,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u100 Z2687 100),(R Z6184 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u79 Z331 79),Z3690,Z7123,(R u79 Z331 79)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4684,(R Z7683 u92 92),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2133 u106 106),(R Z5488 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2882 u24 24),(R (R Z6368 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z556 79),Z3863,(R (R Z7237 u82 82) u92 92),(R u79 Z556 79)⟩,⟨Z1382,Z4878,Z1382,Z1382⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5828,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3100,Z6519,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z728 15),Z4178,(R Z7432 u92 92),(R u15 Z728 15)⟩,⟨(R Z1628 u24 24),(R Z5174 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2526 113),(R Z6036 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),Z6676,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3295 127),(R Z6762 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4245,(R (R (R Z7501 u24 24) u88 88) u92 92),(R u79 Z753 79)⟩,⟨(R Z1736 u36 36),Z5205,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2547 49),Z6084,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3542,Z6990,(R u1 Z200 1)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4506,(R Z7576 u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5356 u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2739 113),(R Z6218 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z390,Z3735,Z7165,Z390⟩,⟨Z1235,Z4765,Z7720,Z1235⟩,⟨Z2154,(R Z5636 u106 106),Z2154,Z2154⟩,⟨(R u113 Z2946 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3980,(R Z7284 u82 82),(R u15 Z634 15)⟩,⟨Z1468,Z5061,Z1468,Z1468⟩,⟨Z2355,Z5866,Z2355,Z2355⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6568,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,(R Z6825 u92 92),(R u1 Z40 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4302,(R (R Z7517 u24 24) u88 88),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1808,Z5247,Z1808,Z1808⟩,⟨(R u49 Z2610 49),(R Z6122 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z249,Z3617,(R Z7048 u82 82),Z249⟩,⟨Z1058,Z4544,(R Z7637 u92 92),Z1058⟩,⟨(R Z2027 u104 104),(R Z5397 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u126 Z2790 126),Z6280,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R u65 Z441 65),Z3774,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1292 26),Z4791,Z7762,(R u26 Z1292 26)⟩,⟨Z2217,Z5703,Z2217,Z2217⟩,⟨(R u63 Z3023 63),Z6436,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z691,Z4028,(R (R Z7318 u24 24) u88 88),Z691⟩,⟨Z1503,Z5085,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5976 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u126 Z3220 126),(R Z6602 u104 104),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3408,(R Z6904 u82 82),(R u1 Z102 1)⟩,⟨Z922,Z4353,(R (R Z7537 u24 24) u88 88),Z922⟩,⟨(R (R u100 Z1869 100) u104 104),Z5290,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R Z2668 u36 36),Z6162,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z290,Z3661,(R (R Z7093 u24 24) u88 88),Z290⟩,⟨Z1085,(R Z4657 u106 106),(R Z7666 u92 92),Z1085⟩,⟨Z2095,Z5443,Z2095,Z2095⟩,⟨(R u127 Z2840 127),Z6348,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z512,Z3828,(R Z7218 u82 82),Z512⟩,⟨(R u26 Z1308 26),Z4838,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2263 u36 36),Z5747,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3080,(R Z6483 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z714,Z4148,(R (R Z7401 u24 24) u88 88),Z714⟩,⟨(R u126 Z1546 126),(R Z5141 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2479,Z6012,Z2479,Z2479⟩,⟨(R u63 Z3239 63),(R Z6640 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3496,(R (R Z6953 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨Z970,Z4452,(R (R Z7558 u24 24) u88 88),Z970⟩,⟨Z1911,Z5315,Z1911,Z1911⟩,⟨Z2691,(R Z6191 u82 82),Z2691,Z2691⟩⟩,⟨⟨(R u79 Z341 79),Z3696,Z7133,(R u79 Z341 79)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4700,Z7688,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2138,(R Z5492 u106 106),Z2138,Z2138⟩,⟨Z2886,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u76 Z600 76),Z3875,(R (R Z7241 u82 82) u104 104),(R u76 Z600 76)⟩,⟨(R Z1392 u92 92),(R Z4883 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2302,Z5835,Z2302,Z2302⟩,⟨Z3111,Z6532,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z734 15),Z4191,Z7442,(R u15 Z734 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5180,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2530 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z6688,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3299 127),(R (R Z6793 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z758,Z4262,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z758⟩,⟨Z1765,Z5214,Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6094,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z218,Z3575,Z7028,Z218⟩,⟨Z1025,(R Z4526 u106 106),Z7582,Z1025⟩,⟨Z1978,Z5365,Z1978,Z1978⟩,⟨Z2750,(R Z6226 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3746,(R Z7173 u82 82),(R (R Z403 u88 88) u104 104)⟩,⟨Z1273,Z4771,Z7725,Z1273⟩,⟨Z2159,Z5648,Z2159,Z2159⟩,⟨(R u113 Z2955 113),(R Z6404 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z648 79),Z3990,(R Z7290 u82 82),(R u79 Z648 79)⟩,⟨Z1478,Z5069,Z1478,Z1478⟩,⟨(R (R Z2373 u38 38) u62 62),Z5943,(R (R Z2373 u38 38) u62 62),(R (R Z2373 u38 38) u62 62)⟩,⟨(R u127 Z3165 127),(R Z6574 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3365,(R Z6863 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z794 79),Z4320,(R (R Z7521 u24 24) u88 88),(R u79 Z794 79)⟩,⟨(R u100 Z1848 100),Z5256,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2623 113),Z6128,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3632,Z7063,(R Z269 u38 38)⟩,⟨Z1065,Z4630,(R Z7641 u92 92),Z1065⟩,⟨Z2039,(R Z5401 u106 106),Z2039,Z2039⟩,⟨(R u102 Z2795 102),(R (R Z6295 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3794,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z450 65)⟩,⟨(R u26 Z1296 26),Z4795,Z7783,(R u26 Z1296 26)⟩,⟨Z2230,Z5729,Z2230,Z2230⟩,⟨(R u63 Z3037 63),Z6448,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z695,Z4036,(R Z7341 u92 92),Z695⟩,⟨(R u26 Z1511 26),(R Z5095 u106 106),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5991,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u126 Z3224 126),Z6611,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,(R Z6912 u82 82),(R u65 Z117 65)⟩,⟨Z948,Z4358,(R (R Z7544 u24 24) u88 88),Z948⟩,⟨Z1886,(R Z5295 u106 106),Z1886,Z1886⟩,⟨(R Z2673 u36 36),(R Z6172 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z294,Z3668,(R Z7108 u92 92),Z294⟩,⟨Z1095,(R Z4662 u106 106),(R Z7674 u92 92),Z1095⟩,⟨Z2107,Z5451,Z2107,Z2107⟩,⟨(R u127 Z2849 127),(R (R Z6358 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3832,(R Z7223 u82 82),(R u15 Z531 15)⟩,⟨(R u26 Z1314 26),(R Z4852 u106 106),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u100 Z2273 100),(R Z5818 u106 106),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3091,Z6494,Z3091,Z3091⟩⟩,⟨⟨Z718,(R Z4162 u106 106),(R (R Z7405 u24 24) u88 88),Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5145,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2504 u104 104),Z6022,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3247 63),Z6656,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3506,(R (R Z6957 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z978,Z4462,(R (R Z7562 u24 24) u88 88),Z978⟩,⟨(R u102 Z1956 102),Z5322,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2700,(R Z6196 u82 82),Z2700,Z2700⟩⟩,⟨⟨Z349,Z3708,Z7139,Z349⟩,⟨(R Z1151 u24 24),Z4714,Z7695,(R Z1151 u24 24)⟩,⟨Z2142,Z5503,Z2142,Z2142⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6380 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z609 76),Z3885,(R Z7246 u82 82),(R u76 Z609 76)⟩,⟨(R u26 Z1398 26),(R Z4887 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2318,(R Z5843 u106 106),Z2318,Z2318⟩,⟨(R Z3120 u92 92),Z6540,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z741 15),Z4210,Z7482,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5187,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6056 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z6700,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3272 63),Z6716,(R u1 Z7 1)⟩,⟨(R u79 Z746 79),Z4230,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5196,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6068,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3527,(R Z6977 u92 92),(R u100 (R u76 Z182 76) 100)⟩,⟨Z986,(R Z4486 u106 106),(R Z7567 u92 92),Z986⟩,⟨(R u102 Z1967 102),(R Z5345 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2718 49),(R Z6204 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z366,Z3719,(R Z7157 u104 104),Z366⟩,⟨Z1171,Z4752,Z7710,Z1171⟩,⟨Z2147,Z5604,Z2147,Z2147⟩,⟨(R u49 Z2920 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z3930,(R Z7256 u82 82),(R (R u76 Z616 76) u92 92)⟩,⟨(R u26 Z1407 26),Z4896,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2343,(R Z5850 u106 106),Z2343,Z2343⟩,⟨(R u63 Z3136 63),Z6552,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,(R (R Z6801 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R Z4288 u106 106),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),Z5236,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),(R Z6103 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,(R (R (R Z7039 u24 24) u82 82) u88 88),(R u65 Z232 65)⟩,⟨Z1045,Z4534,(R Z7617 u104 104),Z1045⟩,⟨Z2001,Z5370,Z2001,Z2001⟩,⟨(R (R Z2777 u38 38) u62 62),(R (R Z6238 u24 24) u88 88),(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩⟩,⟨⟨(R u1 Z415 1),Z3761,(R (R Z7190 u82 82) u92 92),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),Z4780,Z7732,(R Z1283 u90 90)⟩,⟨Z2198,Z5659,Z2198,Z2198⟩,⟨Z2979,Z6414,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z660 79),Z4004,(R (R Z7307 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1495,Z5076,Z1495,Z1495⟩,⟨(R u102 Z2383 102),(R Z5962 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u126 Z3212 126),Z6588,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,(R (R Z6887 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4340,(R (R Z7527 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1859 100),Z5264,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2635 113),(R Z6142 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z281,Z3641,(R (R Z7085 u24 24) u88 88),Z281⟩,⟨Z1074,Z4640,(R Z7651 u92 92),Z1074⟩,⟨(R (R Z2053 u36 36) u38 38),Z5408,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2811 63),Z6312,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u26 Z469 26),Z3811,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u26 Z469 26)⟩,⟨(R u26 Z1301 26),(R Z4806 u106 106),Z7833,(R u26 Z1301 26)⟩,⟨Z2240,(R Z5735 u106 106),Z2240,Z2240⟩,⟨(R u127 Z3056 127),(R Z6460 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z704,Z4126,Z7357,Z704⟩,⟨(R u126 Z1530 126),(R Z5120 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2465,Z5999,Z2465,Z2465⟩,⟨(R u126 Z3229 126),Z6623,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,(R Z6939 u104 104),(R u65 Z129 65)⟩,⟨Z961,Z4428,(R (R (R Z7550 u24 24) u88 88) u104 104),Z961⟩,⟨(R Z1896 u38 38),Z5301,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u100 Z2683 100),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u15 Z317 15),Z3686,(R Z7117 u92 92),(R u15 Z317 15)⟩,⟨Z1112,Z4678,(R Z7680 u92 92),Z1112⟩,⟨Z2128,Z5462,Z2128,Z2128⟩,⟨Z2871,(R (R Z6364 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z550 79),Z3859,(R (R Z7234 u82 82) u92 92),(R u79 Z550 79)⟩,⟨Z1361,Z4857,Z1361,Z1361⟩,⟨(R u100 Z2285 100),Z5824,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3096,(R Z6508 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z723,Z4172,(R (R Z7410 u24 24) u88 88),Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5170,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z6031,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),Z6668,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u126 Z3292 126) 127),(R Z6749 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4240,(R (R Z7498 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5202,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2544 49),Z6079,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3538,(R Z6985 u104 104),(R u100 Z186 100)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4498,(R Z7573 u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5350,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2732 113),(R Z6212 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3727,Z7161,(R Z378 u24 24)⟩,⟨(R Z1179 u88 88),(R Z4761 u106 106),(R Z7716 u104 104),(R Z1179 u88 88)⟩,⟨Z2151,(R Z5633 u106 106),Z2151,Z2151⟩,⟨(R u49 Z2932 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z622 15),Z3954,(R Z7278 u82 82),(R u15 Z622 15)⟩,⟨Z1452,Z5057,Z1452,Z1452⟩,⟨Z2348,Z5860,Z2348,Z2348⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6563,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,(R (R Z6805 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z4296,(R (R Z7514 u24 24) u88 88),(R u79 Z787 79)⟩,⟨(R u100 Z1798 100),Z5242,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2597 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,(R Z7043 u82 82),(R u65 Z239 65)⟩,⟨Z1052,Z4539,(R Z7634 u92 92),Z1052⟩,⟨Z2019,Z5392,Z2019,Z2019⟩,⟨(R u102 Z2782 102),(R Z6248 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3765,(R Z7196 u82 82),(R u65 Z434 65)⟩,⟨(R u26 Z1289 26),Z4786,Z7757,(R u26 Z1289 26)⟩,⟨Z2212,(R Z5688 u106 106),Z2212,Z2212⟩,⟨(R u126 Z3002 126),Z6426,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z688,Z4020,(R (R Z7315 u24 24) u88 88),Z688⟩,⟨Z1500,Z5082,Z1500,Z1500⟩,⟨(R u126 Z2390 126),Z5970,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3216 126),Z6596,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3397,Z6900,(R u1 Z90 1)⟩,⟨(R u26 Z875 26),Z4348,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u26 Z875 26)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5286,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2652,Z6152,Z2652,Z2652⟩⟩,⟨⟨Z287,Z3647,(R (R Z7090 u24 24) u88 88),Z287⟩,⟨Z1082,(R Z4652 u106 106),(R Z7659 u92 92),Z1082⟩,⟨Z2086,Z5413,Z2086,Z2086⟩,⟨(R u63 Z2826 63),Z6328,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3817,(R (R Z7215 u82 82) u92 92),(R u76 Z486 76)⟩,⟨(R u26 Z1305 26),(R Z4831 u106 106),Z7841,(R u26 Z1305 26)⟩,⟨Z2245,Z5741,Z2245,Z2245⟩,⟨(R u127 Z3063 127),(R Z6472 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z709,Z4142,(R (R Z7398 u24 24) u88 88),Z709⟩,⟨Z1540,Z5133,Z1540,Z1540⟩,⟨Z2476,Z6007,Z2476,Z2476⟩,⟨(R u63 Z3235 63),(R Z6632 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z147,Z3489,(R (R Z6948 u24 24) u88 88),Z147⟩,⟨Z966,(R Z4444 u106 106),(R (R Z7554 u24 24) u88 88),Z966⟩,⟨(R u102 Z1901 102),Z5308,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2688,(R (R Z6186 u82 82) u92 92),Z2688,Z2688⟩⟩,⟨⟨(R u79 Z334 79),Z3691,Z7127,(R u79 Z334 79)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4688,(R Z7684 u92 92),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2134 u106 106),(R Z5489 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2883 u24 24),(R (R Z6370 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z557 79),Z3864,(R Z7238 u82 82),(R u79 Z557 79)⟩,⟨(R Z1388 u92 92),Z4879,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2295,Z5829,Z2295,Z2295⟩,⟨Z3105,Z6520,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z730 15),Z4184,Z7436,(R u15 Z730 15)⟩,⟨Z1629,(R Z5175 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2527 113),Z6040,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z6679,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3296 127),(R (R Z6765 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z4246,(R (R (R Z7502 u24 24) u88 88) u92 92),(R u79 Z754 79)⟩,⟨(R Z1737 u38 38),Z5206,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2548 49),Z6087,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3543,(R Z7020 u104 104),(R u1 Z201 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4522,(R Z7577 u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u102 Z1975 102),Z5358,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2743 113),(R Z6219 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3739,Z7169,(R Z400 u88 88)⟩,⟨(R u26 Z1236 26),Z4766,Z7721,(R u26 Z1236 26)⟩,⟨Z2155,Z5639,Z2155,Z2155⟩,⟨(R u113 Z2947 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z645 79),Z3982,(R Z7285 u82 82),(R u79 Z645 79)⟩,⟨Z1469,Z5062,Z1469,Z1469⟩,⟨Z2361,Z5869,Z2361,Z2361⟩,⟨(R u127 Z3162 127),Z6570,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,(R Z6828 u92 92),(R u1 Z41 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4306,(R (R Z7518 u24 24) u88 88),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1817,(R Z5251 u106 106),Z1817,Z1817⟩,⟨Z2619,(R Z6123 u92 92),Z2619,Z2619⟩⟩,⟨⟨Z258,Z3618,(R Z7049 u82 82),Z258⟩,⟨Z1059,Z4548,(R Z7638 u92 92),Z1059⟩,⟨(R Z2028 u104 104),(R Z5398 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2791 102),Z6288,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3787,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u65 Z446 65)⟩,⟨(R u26 Z1293 26),(R Z4792 u106 106),Z7765,(R u26 Z1293 26)⟩,⟨Z2218,Z5705,Z2218,Z2218⟩,⟨(R u63 Z3024 63),Z6438,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z692,Z4030,(R (R Z7319 u24 24) u88 88),Z692⟩,⟨(R u26 Z1505 26),Z5086,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5978,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u126 Z3221 126),(R Z6604 u104 104),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R (R Z6905 u82 82) u92 92),(R u1 Z104 1)⟩,⟨Z934,Z4354,(R (R Z7538 u24 24) u88 88),Z934⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5292 u106 106),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R Z2670 u36 36),Z6163,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u102 Z291 102),Z3663,(R (R Z7094 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1086,(R Z4658 u106 106),(R (R Z7669 u92 92) u104 104),Z1086⟩,⟨Z2096,(R Z5447 u106 106),Z2096,Z2096⟩,⟨(R u127 Z2841 127),(R (R Z6350 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3829,(R (R Z7220 u82 82) u104 104),(R u15 Z524 15)⟩,⟨(R u26 Z1309 26),(R Z4842 u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5748,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3085,(R Z6488 u92 92),Z3085,Z3085⟩⟩,⟨⟨Z715,Z4158,(R (R Z7402 u24 24) u88 88),Z715⟩,⟨(R Z1547 u90 90),Z5142,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2501 u104 104),Z6015,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3241 63),(R Z6648 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3498,(R (R Z6954 u24 24) u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨Z972,Z4454,(R (R Z7559 u24 24) u88 88),Z972⟩,⟨Z1917,Z5316,Z1917,Z1917⟩,⟨(R u100 Z2692 100),(R Z6192 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3697,Z7134,(R u79 Z343 79)⟩,⟨Z1129,Z4704,Z7691,Z1129⟩,⟨Z2139,Z5495,Z2139,Z2139⟩,⟨Z2896,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u76 Z602 76),Z3880,(R Z7243 u82 82),(R u76 Z602 76)⟩,⟨Z1393,(R Z4884 u106 106),Z1393,Z1393⟩,⟨Z2303,(R Z5838 u106 106),Z2303,Z2303⟩,⟨Z3114,Z6534,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z735 15),Z4194,(R Z7472 u104 104),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),Z5181,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2531 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z6691,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3300 127),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z4266,(R (R (R Z7506 u24 24) u88 88) u92 92),(R u15 Z760 15)⟩,⟨Z1782,(R Z5215 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2568 113),Z6095,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3578,Z7029,(R u65 Z221 65)⟩,⟨Z1026,(R Z4527 u106 106),Z7583,Z1026⟩,⟨Z1981,(R Z5366 u106 106),Z1981,Z1981⟩,⟨Z2753,(R Z6227 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3756,(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1274,Z4773,Z7726,Z1274⟩,⟨Z2162,Z5650,Z2162,Z2162⟩,⟨(R u113 Z2956 113),Z6406,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3992,(R Z7291 u82 82),(R u79 Z656 79)⟩,⟨Z1479,Z5070,Z1479,Z1479⟩,⟨(R (R Z2374 u38 38) u62 62),Z5947,(R (R Z2374 u38 38) u62 62),(R (R Z2374 u38 38) u62 62)⟩,⟨(R u127 Z3166 127),Z6580,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3372,(R Z6867 u104 104),(R u1 Z45 1)⟩,⟨Z811,Z4322,(R (R Z7522 u24 24) u88 88),Z811⟩,⟨(R u100 Z1852 100),Z5260,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2624 113),Z6132,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3633,(R (R Z7068 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1069,Z4632,(R Z7642 u92 92),Z1069⟩,⟨Z2040,Z5403,Z2040,Z2040⟩,⟨(R u126 (R u102 Z2796 102) 126),(R (R Z6296 u24 24) u88 88),(R u126 (R u102 Z2796 102) 126),(R u126 (R u102 Z2796 102) 126)⟩⟩,⟨⟨(R u65 Z452 65),Z3795,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z452 65)⟩,⟨(R u26 Z1297 26),Z4796,Z7804,(R u26 Z1297 26)⟩,⟨Z2231,Z5730,Z2231,Z2231⟩,⟨(R u127 Z3045 127),(R Z6450 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z696,Z4038,(R Z7342 u92 92),Z696⟩,⟨(R u26 Z1512 26),Z5098,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5994,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u126 Z3225 126),Z6612,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,(R Z6914 u82 82),(R u65 Z118 65)⟩,⟨Z949,Z4362,(R (R (R Z7546 u24 24) u88 88) u104 104),Z949⟩,⟨Z1887,(R Z5296 u106 106),Z1887,Z1887⟩,⟨Z2678,(R Z6174 u82 82),Z2678,Z2678⟩⟩,⟨⟨Z300,Z3670,(R (R Z7111 u92 92) u104 104),Z300⟩,⟨Z1096,(R Z4664 u106 106),(R Z7676 u92 92),Z1096⟩,⟨Z2108,Z5452,Z2108,Z2108⟩,⟨(R u127 Z2850 127),(R (R Z6359 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3847,(R Z7226 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1341,Z4853,Z1341,Z1341⟩,⟨(R u76 Z2275 76),(R Z5819 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3092,Z6495,Z3092,Z3092⟩⟩,⟨⟨Z719,(R Z4163 u106 106),(R (R Z7406 u24 24) u88 88),Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5165 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2505 u104 104),Z6023,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3248 127),Z6659,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3510,(R (R Z6958 u24 24) u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨Z979,Z4470,(R (R Z7563 u24 24) u88 88),Z979⟩,⟨(R u102 Z1957 102),Z5323,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2705 49),(R Z6199 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z353,Z3710,Z7141,Z353⟩,⟨(R Z1153 u24 24),Z4716,(R Z7698 u104 104),(R Z1153 u24 24)⟩,⟨Z2143,Z5504,Z2143,Z2143⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6382 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z3886,(R Z7247 u82 82),(R (R u76 Z612 76) u92 92)⟩,⟨Z1399,Z4890,Z1399,Z1399⟩,⟨Z2319,(R Z5844 u106 106),Z2319,Z2319⟩,⟨(R Z3121 u92 92),(R Z6544 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z742 79),Z4212,(R (R (R Z7489 u24 24) u88 88) u92 92),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5188,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6060,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,Z6703,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3273 63),(R (R Z6717 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z4232,(R (R Z7495 u24 24) u88 88),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5197,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6071,Z2541,Z2541⟩⟩,⟨⟨(R u100 Z183 100),Z3528,(R Z6979 u92 92),(R u100 Z183 100)⟩,⟨Z990,(R Z4488 u106 106),(R Z7569 u92 92),Z990⟩,⟨(R u102 Z1968 102),Z5347,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2719 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3722,Z7158,(R Z374 u24 24)⟩,⟨Z1174,Z4753,(R Z7713 u104 104),Z1174⟩,⟨Z2148,Z5605,Z2148,Z2148⟩,⟨(R u49 Z2921 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z3931,(R Z7261 u82 82),(R (R u76 Z617 76) u92 92)⟩,⟨(R u26 Z1409 26),Z4898,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2344,Z5853,Z2344,Z2344⟩,⟨(R u63 Z3137 63),Z6555,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3324,(R (R Z6802 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),Z4290,(R (R (R Z7511 u24 24) u88 88) u92 92),(R u15 Z768 15)⟩,⟨(R Z1789 u36 36),Z5239,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2575 113),(R Z6104 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3594,(R Z7040 u82 82),(R u65 Z233 65)⟩,⟨Z1046,Z4536,Z7619,Z1046⟩,⟨Z2002,Z5371,Z2002,Z2002⟩,⟨(R (R Z2778 u38 38) u62 62),(R (R Z6239 u24 24) u88 88),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩⟩,⟨⟨(R u1 Z420 1),Z3762,(R Z7191 u82 82),(R u1 Z420 1)⟩,⟨(R Z1285 u90 90),Z4781,(R Z7748 u104 104),(R Z1285 u90 90)⟩,⟨Z2203,Z5660,Z2203,Z2203⟩,⟨(R u26 Z2981 26),Z6416,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z669,Z4006,(R (R (R Z7308 u24 24) u88 88) u92 92),Z669⟩,⟨Z1496,Z5077,Z1496,Z1496⟩,⟨(R u126 Z2384 126),(R Z5963 u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3213 126),Z6591,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3393,Z6888,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4342 u106 106),(R (R Z7528 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1860 100),Z5265,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2636 113),(R Z6144 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3642,(R (R Z7087 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1075,Z4642,(R Z7656 u92 92),Z1075⟩,⟨(R (R Z2056 u36 36) u38 38),Z5409,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6314,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u26 Z476 26),Z3813,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u26 Z476 26)⟩,⟨(R u26 Z1302 26),Z4809,Z7835,(R u26 Z1302 26)⟩,⟨Z2241,(R Z5736 u106 106),Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R Z6464 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z705,Z4127,(R Z7381 u104 104),Z705⟩,⟨Z1534,Z5127,Z1534,Z1534⟩,⟨Z2468,Z6000,Z2468,Z2468⟩,⟨(R u63 Z3232 63),Z6624,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z6941,(R u65 Z130 65)⟩,⟨Z962,Z4438,(R (R (R Z7551 u24 24) u88 88) u104 104),Z962⟩,⟨Z1897,Z5303,Z1897,Z1897⟩,⟨Z2684,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z320 15),Z3688,(R Z7121 u104 104),(R u15 Z320 15)⟩,⟨Z1122,Z4680,(R Z7681 u92 92),Z1122⟩,⟨(R Z2130 u106 106),(R Z5481 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2876,(R (R Z6366 u24 24) u88 88),Z2876,Z2876⟩⟩,⟨⟨(R u79 Z551 79),Z3860,(R (R Z7235 u82 82) u92 92),(R u79 Z551 79)⟩,⟨Z1364,(R Z4876 u106 106),Z1364,Z1364⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5825,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3097,Z6512,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z726 15),Z4174,(R Z7423 u92 92),(R u15 Z726 15)⟩,⟨Z1606,(R Z5172 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6034 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),Z6672,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u126 Z3293 126) 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4242,(R (R Z7499 u24 24) u88 88),(R u79 Z751 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5203,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2545 49),Z6080,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3539,Z6987,(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4500,(R Z7574 u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5352,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2733 113),(R Z6215 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3729,Z7162,(R Z379 u24 24)⟩,⟨(R Z1180 u88 88),Z4763,Z7718,(R Z1180 u88 88)⟩,⟨Z2152,(R Z5634 u106 106),Z2152,Z2152⟩,⟨(R u113 Z2940 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3958,(R Z7279 u82 82),(R u15 Z630 15)⟩,⟨Z1464,Z5058,Z1464,Z1464⟩,⟨Z2349,Z5863,Z2349,Z2349⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6564,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,(R Z6818 u92 92),(R u1 Z38 1)⟩,⟨(R u79 Z788 79),Z4298,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u79 Z788 79)⟩,⟨(R u100 Z1799 100),Z5243,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2598 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z244,Z3615,(R (R Z7046 u82 82) u104 104),Z244⟩,⟨Z1053,Z4540,(R Z7635 u92 92),Z1053⟩,⟨(R Z2024 u104 104),Z5393,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u102 Z2787 102) 126),Z6272,(R u126 (R u102 Z2787 102) 126),(R u126 (R u102 Z2787 102) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z3769,(R Z7197 u82 82),(R u65 Z437 65)⟩,⟨(R u26 Z1290 26),Z4787,Z7758,(R u26 Z1290 26)⟩,⟨Z2214,(R Z5689 u106 106),Z2214,Z2214⟩,⟨(R (R Z3015 u90 90) u106 106),Z6428,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z689,(R Z4022 u106 106),(R (R Z7316 u24 24) u88 88),Z689⟩,⟨(R u26 Z1501 26),Z5083,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z5974 u24 24) u88 88),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u126 Z3218 126),Z6598,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3399,(R Z6901 u82 82),(R u1 Z91 1)⟩,⟨Z887,Z4350,(R (R Z7534 u24 24) u88 88),Z887⟩,⟨(R (R u100 Z1867 100) u104 104),Z5288,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2658,Z6155,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z288 102),Z3649,(R (R Z7091 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1083,(R Z4654 u106 106),(R Z7662 u92 92),Z1083⟩,⟨Z2087,Z5415,Z2087,Z2087⟩,⟨(R u127 Z2834 127),Z6335,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z496 76),Z3823,(R Z7216 u82 82),(R u76 Z496 76)⟩,⟨(R u26 Z1306 26),Z4834,Z7845,(R u26 Z1306 26)⟩,⟨Z2248,Z5743,Z2248,Z2248⟩,⟨Z3068,(R Z6476 u92 92),Z3068,Z3068⟩⟩,⟨⟨Z711,Z4144,(R (R (R Z7399 u24 24) u88 88) u92 92),Z711⟩,⟨(R u126 Z1541 126),Z5134,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2477,Z6008,Z2477,Z2477⟩,⟨(R u63 Z3237 63),(R Z6636 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3491,(R (R Z6949 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z967,Z4446,(R (R Z7556 u24 24) u88 88),Z967⟩,⟨(R u102 Z1905 102),Z5310,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u100 Z2689 100),(R (R Z6188 u82 82) u92 92),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3692,Z7128,(R u79 Z335 79)⟩,⟨(R Z1126 u88 88),Z4694,(R Z7685 u92 92),(R Z1126 u88 88)⟩,⟨Z2135,(R Z5490 u106 106),Z2135,Z2135⟩,⟨(R Z2884 u24 24),(R (R Z6371 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u76 Z593 76),Z3866,(R Z7239 u82 82),(R u76 Z593 76)⟩,⟨(R Z1389 u92 92),Z4880,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2300,Z5832,Z2300,Z2300⟩,⟨Z3108,Z6526,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z731 15),Z4189,(R Z7437 u104 104),(R u15 Z731 15)⟩,⟨(R Z1630 u24 24),(R Z5176 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2528 113),Z6042,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6683,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3297 127),Z6777,(R u65 Z25 65)⟩,⟨(R u79 Z755 79),Z4247,(R (R (R Z7503 u24 24) u88 88) u92 92),(R u79 Z755 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5210,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2549 49),Z6088,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3564,Z7022,(R u1 Z211 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4524,Z7578,(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5359,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2744 113),(R Z6220 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3742,Z7170,(R Z401 u104 104)⟩,⟨(R u26 Z1242 26),Z4768,Z7723,(R u26 Z1242 26)⟩,⟨Z2156,Z5641,Z2156,Z2156⟩,⟨(R u113 Z2952 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z646 79),Z3984,(R Z7286 u82 82),(R u79 Z646 79)⟩,⟨Z1470,(R Z5066 u106 106),Z1470,Z1470⟩,⟨(R (R Z2369 u38 38) u62 62),(R (R Z5898 u24 24) u88 88),(R (R Z2369 u38 38) u62 62),(R (R Z2369 u38 38) u62 62)⟩,⟨(R u127 Z3163 127),Z6571,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z6836,(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4308,(R (R Z7519 u24 24) u88 88),(R u79 Z792 79)⟩,⟨(R u100 Z1846 100),Z5252,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2621 113),(R Z6124 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z259,Z3619,(R Z7052 u82 82),Z259⟩,⟨Z1063,(R Z4624 u106 106),(R Z7639 u92 92),Z1063⟩,⟨Z2029,(R Z5399 u106 106),Z2029,Z2029⟩,⟨(R u126 (R u102 Z2793 102) 126),Z6292,(R u126 (R u102 Z2793 102) 126),(R u126 (R u102 Z2793 102) 126)⟩⟩,⟨⟨(R u65 Z447 65),Z3791,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u65 Z447 65)⟩,⟨(R u26 Z1294 26),Z4793,Z7767,(R u26 Z1294 26)⟩,⟨Z2219,(R Z5725 u106 106),Z2219,Z2219⟩,⟨(R u63 Z3025 63),Z6444,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z693,Z4032,(R Z7320 u92 92),Z693⟩,⟨(R u26 Z1506 26),Z5090,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5982 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u126 Z3222 126),Z6607,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,(R Z6906 u82 82),(R u65 Z115 65)⟩,⟨Z935,Z4355,(R (R Z7541 u24 24) u88 88),Z935⟩,⟨Z1871,(R Z5293 u106 106),Z1871,Z1871⟩,⟨(R Z2671 u36 36),Z6164,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u102 Z292 102),Z3665,(R Z7100 u104 104),(R u102 Z292 102)⟩,⟨Z1093,(R Z4659 u106 106),(R (R Z7672 u92 92) u104 104),Z1093⟩,⟨Z2099,Z5449,Z2099,Z2099⟩,⟨(R u127 Z2846 127),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z525 15),Z3830,(R Z7221 u82 82),(R u15 Z525 15)⟩,⟨(R u26 Z1310 26),Z4847,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R Z2266 u12 12) u36 36),Z5750,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3086,(R Z6490 u92 92),Z3086,Z3086⟩⟩,⟨⟨Z716,Z4160,(R (R Z7403 u24 24) u88 88),Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5143,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2502 u104 104),Z6016,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3242 63),(R Z6652 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3501,(R (R Z6955 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z973,Z4456,(R (R Z7560 u24 24) u88 88),Z973⟩,⟨Z1923,(R Z5320 u106 106),Z1923,Z1923⟩,⟨(R u100 Z2693 100),(R Z6194 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3699,Z7135,(R u79 Z344 79)⟩,⟨Z1141,Z4710,Z7692,Z1141⟩,⟨Z2140,Z5499,Z2140,Z2140⟩,⟨(R Z2906 u104 104),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u76 Z604 76),Z3881,(R Z7244 u82 82),(R u76 Z604 76)⟩,⟨(R u26 Z1395 26),(R Z4885 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2304,(R Z5839 u106 106),Z2304,Z2304⟩,⟨Z3118,Z6535,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z737 15),Z4196,Z7475,(R u15 Z737 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5183,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2532 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6695,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3317,(R (R Z6795 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),Z4270,(R (R (R Z7507 u24 24) u88 88) u92 92),(R u15 Z761 15)⟩,⟨Z1783,Z5216,Z1783,Z1783⟩,⟨(R u113 Z2569 113),Z6096,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3579,Z7030,(R u65 Z225 65)⟩,⟨Z1027,(R Z4528 u106 106),Z7586,Z1027⟩,⟨Z1983,Z5367,Z1983,Z1983⟩,⟨Z2757,(R Z6228 u82 82),Z2757,Z2757⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3758,(R Z7186 u82 82),(R (R Z405 u88 88) u104 104)⟩,⟨Z1277,Z4776,Z7727,Z1277⟩,⟨Z2189,(R Z5656 u106 106),Z2189,Z2189⟩,⟨(R u113 Z2958 113),Z6408,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3998,(R Z7292 u82 82),(R u79 Z657 79)⟩,⟨Z1481,Z5071,Z1481,Z1481⟩,⟨(R u102 Z2376 102),Z5955,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u126 Z3208 126),Z6583,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z6874,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4326,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1853 100),(R Z5261 u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2632 113),Z6136,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3635,(R (R Z7082 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1070,Z4634,(R Z7646 u92 92),Z1070⟩,⟨Z2050,Z5404,Z2050,Z2050⟩,⟨(R u126 Z2797 126),Z6298,(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨Z455,Z3799,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z455⟩,⟨(R u26 Z1298 26),Z4797,Z7811,(R u26 Z1298 26)⟩,⟨Z2236,(R Z5732 u106 106),Z2236,Z2236⟩,⟨(R u127 Z3049 127),(R Z6452 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z697,Z4042,(R Z7346 u104 104),Z697⟩,⟨Z1514,Z5099,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5995,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u126 Z3226 126),Z6615,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,Z6917,(R u65 Z126 65)⟩,⟨Z950,Z4364,(R (R (R Z7547 u24 24) u88 88) u104 104),Z950⟩,⟨(R Z1892 u38 38),Z5298,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u100 Z2679 100),(R Z6175 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3680,(R Z7112 u92 92),(R u15 Z308 15)⟩,⟨(R Z1100 u24 24),(R Z4666 u106 106),(R Z7677 u92 92),(R Z1100 u24 24)⟩,⟨Z2121,(R Z5457 u106 106),Z2121,Z2121⟩,⟨(R u127 Z2852 127),(R (R Z6360 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3848,(R (R Z7227 u82 82) u92 92),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1343,Z4854,Z1343,Z1343⟩,⟨(R u100 Z2276 100),(R Z5820 u106 106),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3093,Z6496,Z3093,Z3093⟩⟩,⟨⟨Z720,(R Z4164 u106 106),(R (R Z7407 u24 24) u88 88),Z720⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5167,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z6024,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),Z6660,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3517,Z6968,(R u100 Z177 100)⟩,⟨Z980,Z4472,(R (R Z7564 u24 24) u88 88),Z980⟩,⟨(R u102 Z1958 102),Z5324,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2706 49),(R Z6200 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z354,Z3713,Z7144,Z354⟩,⟨(R Z1154 u24 24),Z4722,Z7700,(R Z1154 u24 24)⟩,⟨Z2144,Z5506,Z2144,Z2144⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z6383 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z613 76),Z3895,(R (R Z7250 u82 82) u104 104),(R u76 Z613 76)⟩,⟨Z1401,Z4891,Z1401,Z1401⟩,⟨Z2326,(R Z5845 u106 106),Z2326,Z2326⟩,⟨(R Z3122 u92 92),Z6547,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z743 79),Z4222,(R (R Z7490 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5190,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6063,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3269 63),Z6712,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37889 ok37889)
