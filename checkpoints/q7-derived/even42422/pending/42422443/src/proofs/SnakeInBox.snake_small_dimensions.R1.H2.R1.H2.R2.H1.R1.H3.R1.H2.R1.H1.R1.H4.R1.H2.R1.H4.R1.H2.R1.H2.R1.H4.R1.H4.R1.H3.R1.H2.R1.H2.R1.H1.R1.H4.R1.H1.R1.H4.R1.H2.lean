import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s36259 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359031) (lf 7969939303522319876164) (lf 90117)) (node (lf 1466531) (lf 1116994970222878778) (lf 1466531) (lf 1466531)) (node (lf 5839118407) (lf 9150566939844758159404) (lf 5839118407) (lf 5839118407)) (node (lf 7852630117) (lf 8117396131735627300876) (lf 7852630117) (lf 7852630117))) (node (node (lf 9731907717) (lf 3260771) (lf 9731907717) (lf 9731907717)) (node (lf 102815948431499) (lf 8855211853688846254096) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405666967755) (lf 1135039055815114804) (lf 131405666967755) (lf 131405666967755)) (node (lf 1990771) (lf 115458653700116) (lf 1990771) (lf 1990771))) (node (node (lf 114908697043081) (lf 1080971122617221136) (lf 114908697043081) (lf 114908697043081)) (node (lf 92487031301390908245950482) (lf 783712100559470620) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564237461) (lf 882795693293994020) (lf 14564237461) (lf 14564237461)) (node (lf 2056315) (lf 9003001990056021557284) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 1008913530458210348) (lf 1946378251) (lf 1946378251)) (node (lf 16711622839) (lf 8855256902879259574312) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 6567779555349635563528) (lf 15101305051) (lf 15101305051)) (node (lf 17249050865) (lf 8117459203021131530290) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597575) (lf 3293509) (lf 114362765934666) (lf 1597575)) (node (lf 1368103) (lf 1117010366271782998) (lf 1368103) (lf 1368103)) (node (lf 5436399625) (lf 6863008546213539004462) (lf 5436399625) (lf 5436399625)) (node (lf 16577781927) (lf 115458116829196) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3309941) (lf 13624500363) (lf 13624500363)) (node (lf 4094009381) (lf 981863889644191760) (lf 4094009381) (lf 4094009381)) (node (lf 53331750412305) (lf 9298167921729048674362) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867109) (lf 7969759141945038684196) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834773) (lf 1134992876326256668) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748167) (lf 909830485197799484) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329366077) (lf 115459861659686) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 878304193596047406) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393243) (lf 9298122875837170237480) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 8117369107938839773192) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 8117414170323392626744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3440975) (lf 120960372670546) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 1117024662070427760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 9150593962542034059310) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68726792429613) (lf 90169885884436) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731940485) (lf 3539325) (lf 9731940485) (lf 9731940485)) (node (lf 95119165653132) (lf 9150512881256066826256) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080987069898670224) (lf 9298167937122211463254) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147507) (lf 7453313358275015016484) (lf 8121147507) (lf 8121147507))) (node (node (lf 1286293) (lf 837761900606865448) (lf 1286293) (lf 1286293)) (node (lf 1499191) (lf 9150666010240467468316) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 990902975072010314) (lf 1777879) (lf 1777879)) (node (lf 1139548161054572732) (lf 846770195682263082) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121508719730837) (lf 113262784528436) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810909) (lf 8264925065921484406828) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890961617) (lf 120955406614536) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 115461069619256) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 6715371526736136437776) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027366541) (lf 1080977167783411764) (lf 14027366541) (lf 14027366541)) (node (lf 16040943823) (lf 7674674278363839266836) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 79168327147536) (lf 11745222795) (lf 11745222795)) (node (lf 3154485289) (lf 6715371533333206204444) (lf 3154485289) (lf 3154485289)) (node (lf 133605092909203) (lf 14966390792) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305946681) (lf 9002893903664964468772) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416376981) (lf 1135014319756378152) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669479) (lf 6862972514117985091624) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 14967079004) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 7453313365971596410930) (lf 2105567) (lf 2105567))) (node (node (lf 1826971) (lf 878304194132918326) (lf 1826971) (lf 1826971)) (node (lf 2097340) (lf 8855256905078282829868) (lf 2097340) (lf 2097340)) (node (lf 1925349) (lf 7969732107153134878732) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 936852083834486844) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 90119) (lf 3277113) (lf 13154222148) (lf 90119)) (node (lf 88253503491431971867082756) (lf 963883583041880142) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 9298167914032467279916) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564517) (lf 7969840193544191967244) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810658) (lf 6715398548333900709904) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405666967695) (lf 8265105215404137693238) (lf 131405666967695) (lf 131405666967695)) (node (lf 7718199347) (lf 9932996628) (lf 7718199347) (lf 7718199347))) (node (node (lf 114358941221000) (lf 1135014318145765392) (lf 114358941221000) (lf 114358941221000)) (node (lf 133602945163411) (lf 8264925057125391384604) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443482261) (lf 11006631972) (lf 16443482261) (lf 16443482261)) (node (lf 8255135803) (lf 93469628776486) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 1080971124496269356) (lf 6107389979) (lf 6107389979)) (node (lf 16711622825) (lf 8264979106917989695528) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 7969732104954111623176) (lf 16980353243) (lf 16980353243)) (node (lf 17249018081) (lf 111062620389426) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597587) (lf 3227975) (lf 8117513262709334491216) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 1008926176385433690) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5973254153) (lf 9297978763947629002798) (lf 5973254153) (lf 5973254153)) (node (lf 7315742795) (lf 9003001976861882023948) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559941) (lf 3408249) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315365933) (lf 1134986279256490000) (lf 7315365933) (lf 7315365933)) (node (lf 7583965201) (lf 8855401038958056620110) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250681444) (lf 9002776810074652622884) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 29139004465171) (lf 1080971123422527516) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987412501) (lf 8265069172313467502620) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061571270) (lf 936856481008582724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 11140956198) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85835946946058649289785356) (lf 981880387217866798) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1126003273486450842) (lf 9298140890235679752232) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778319) (lf 9002839845076273135624) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 8117450199120411656248) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 14496399448) (lf 13221568645)) (node (lf 31338833174565) (lf 6198808649475800924176) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772377291) (lf 9298276001523035996206) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314358828) (lf 93468420816916) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537246853) (lf 3506559) (lf 10537246853) (lf 10537246853)) (node (lf 3154468903) (lf 9150548910053085855760) (lf 3154468903) (lf 3154468903)) (node (lf 12470512453668972421186) (lf 8855446081551400173658) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986896951) (lf 101166076067876) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691175943) (lf 963877533915988008) (lf 3691175943) (lf 3691175943)) (node (lf 65424767508519) (lf 774711498374479912) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843417) (lf 990906273606893648) (lf 1843417) (lf 1843417)) (node (lf 1056863) (lf 9002920928561263624234) (lf 1056863) (lf 1056863))) (node (node (lf 990895282651873428) (lf 123156241842228) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091067) (lf 819749693805723692) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714764496) (lf 6051198665889813790732) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522845) (lf 990893080339775544) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 13355835527) (lf 13355835527)) (node (lf 101166412513416) (lf 8264898028930557345808) (lf 101166412513416) (lf 101166412513416)) (node (lf 990906280788394124) (lf 1008923970718318644) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040714415) (lf 7674692292762348781588) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 819744752043212816) (lf 13892968591) (lf 13892968591)) (node (lf 7583686697) (lf 8264898035527627112476) (lf 7583686697) (lf 7583686697)) (node (lf 16443449555) (lf 945832893937762316) (lf 16443449555) (lf 16443449555)) (node (lf 13872496543863466033208) (lf 7969903257133114802212) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14564139159) (lf 107213926858796) (lf 14564139159) (lf 14564139159)) (node (lf 1107986675685277846) (lf 8855220874082240544808) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029675162) (lf 16375513183) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 828760195219259442) (lf 2023663) (lf 2023663))) (node (node (lf 122056126677134) (lf 1008913531129298998) (lf 122056126677134) (lf 122056126677134)) (node (lf 581699) (lf 8855274919476792344620) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 91268860657676) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 8117540273311982485564) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 7748569368537659473990) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 1080977171206242382) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963883583311200390) (lf 819750793317351470) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369543845) (lf 9002893890470824935436) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 8043564121643404345360) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 8265069188806141919290) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 7305658340891777351716) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 878296495806578716) (lf 5570453523) (lf 5570453523)) (node (lf 1089971177395601554) (lf 819740897712701468) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269854691476) (lf 882798991828877354) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16846315707) (lf 9002812839971183280166) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 1116999921515298860) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665770) (lf 7896134297435675148328) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843421) (lf 9002749773083725561864) (lf 1843421) (lf 1843421)) (node (lf 2105569) (lf 118759201898546) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1409359877) (lf 3490121) (lf 972891875969794128) (lf 1409359877)) (node (lf 96218610196615) (lf 1080987066810892384) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477229061658427400) (lf 9297996778346138517550) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 16040943787) (lf 6272631656766815633428) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605194) (lf 3506553) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59926403915789) (lf 9150404794865009737744) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448465) (lf 9150593980134220103758) (lf 14027448465) (lf 14027448465)) (node (lf 13724936103172250566708) (lf 7305712384087305895972) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1243022086335799314) (lf 1135014318951071772) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 31339638464533) (lf 8855401011470265925660) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 14966882372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 7748434245155675324458) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663780156267462668) (lf 1080959579020197934) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504365) (lf 9150666016837537234984) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827023) (lf 107761266884616) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 7748542339243313807416) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3342675) (lf 16375513196) (lf 11074183301)) (node (lf 3825541157) (lf 8043483056850111528976) (lf 3825541157) (lf 3825541157)) (node (lf 8634058124478159274122) (lf 1008906378532012084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 7231925398996240449556) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 95668450910254) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 8855446040869469945872) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020456222074355730) (lf 9298239996915272777818) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130743) (lf 7969840206738331500580) (lf 16712130743) (lf 16712130743))) (node (node (lf 1499287) (lf 1008913530189774888) (lf 1499287) (lf 1499287)) (node (lf 93696104730989123407855654) (lf 7895981175048344272936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 990907373118521426) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007679) (lf 9002956957358282653738) (lf 1007679) (lf 1007679))) (node (node (lf 270359) (lf 131948912074804) (lf 270359) (lf 270359)) (node (lf 16980091037) (lf 981879282806980652) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 9002677717688710758412) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 7969876248729490063420) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438613270539) (lf 6420241635954756255760) (lf 32438613270539) (lf 32438613270539)) (node (lf 120960239304844) (lf 1008926169741606964) (lf 120960239304844) (lf 120960239304844)) (node (lf 7584194641) (lf 7969876226739257507860) (lf 7584194641) (lf 7584194641))) (node (node (lf 1140957193) (lf 927831143100301328) (lf 1140957193) (lf 1140957193)) (node (lf 7583670289) (lf 6420241642551826022428) (lf 7583670289) (lf 7583670289)) (node (lf 14832787605) (lf 882786897200971796) (lf 14832787605) (lf 14832787605)) (node (lf 141303956283577) (lf 936838889694953508) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14564139145) (lf 878304193461829676) (lf 14564139145) (lf 14564139145)) (node (lf 31339772813353) (lf 837761893560385576) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 76974940848136) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105473) (lf 7969840214434912895026) (lf 2105473) (lf 2105473))) (node (node (lf 1335331) (lf 1135014320695902262) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 9150512896649229615148) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 7969759128750899150860) (lf 1990891) (lf 1990891)) (node (lf 3211569) (lf 120958896275516) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 118760544075846) (lf 1597573)) (node (lf 1026915284316102818) (lf 981902379597906006) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5436399685) (lf 1008901980485484590) (lf 5436399685) (lf 5436399685)) (node (lf 6912794663) (lf 111060070252556) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 9297942718657935556624) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 8265123232001670463546) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 6789167521225479897124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 107212853116956) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 981870486713958428) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 14966734898) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 107763280150566) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 107214061076526) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 9298086847040151207976) (lf 103916399648923) (lf 103916399648923)) (node (lf 2072797) (lf 91268592222216) (lf 2072797) (lf 2072797)) (node (lf 3219847) (lf 11946262578) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 9003002014245277368400) (lf 2483134469)) (node (lf 100617059360903) (lf 1117015860944044099) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519692063694914) (lf 8855401021365870575662) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930667) (lf 7231862348601457147924) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731940491) (lf 3375485) (lf 9731940491) (lf 9731940491)) (node (lf 103915460059277) (lf 9150422809263519252496) (lf 103915460059277) (lf 103915460059277)) (node (lf 16175079633) (lf 8855419057754612645974) (lf 16175079633) (lf 16175079633)) (node (lf 16712114405) (lf 97867541135396) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312403) (lf 92369915904040) (lf 10537312403) (lf 10537312403)) (node (lf 64325524299813) (lf 9150566931048665137180) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120901719) (lf 13288333382) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975708) (lf 101166478721066) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506572230805) (lf 100060054863924) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860077) (lf 6715398563727063498796) (lf 68723570860077) (lf 68723570860077)) (node (lf 106389051217826615441096736) (lf 8117504215927661133832) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3227925) (lf 8117504242315940200504) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3277145) (lf 1105927) (lf 1105927)) (node (lf 10920724715757726105608) (lf 9297861653864642740240) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14832722117) (lf 1008908577555300404) (lf 14832722117) (lf 14832722117)) (node (lf 16175194347) (lf 97866467393556) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 756694357259911184) (lf 9731956875) (lf 9731956875)) (node (lf 130853629149350) (lf 9298239956233342550032) (lf 130853629149350) (lf 130853629149350)) (node (lf 16309248211) (lf 9298276029010826690656) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 7969876235535350530084) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1116985077504344104) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957927) (lf 9150359772062875484200) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 990910671653404760) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 11409391658) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778267) (lf 136347495456820) (lf 778267) (lf 778267)) (node (lf 516143) (lf 1135001672419278892) (lf 516143) (lf 516143)) (node (lf 942183) (lf 6789140486433576091660) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 111063291478076) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2751602697) (lf 3514795) (lf 2751602697) (lf 2751602697)) (node (lf 90068884532266470469812234) (lf 7600833256674315042832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 1080987063388209204) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175186128) (lf 9002902902068126203924) (lf 16175186128) (lf 16175186128))) (node (node (lf 82209907356971112272592904) (lf 981891930814890000) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 8264916049926136627228) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 990873288258060308) (lf 14832836805) (lf 14832836805)) (node (lf 9445854497302812229816) (lf 118758262374436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118759605059720) (lf 963877534184423468) (lf 118759605059720) (lf 118759605059720)) (node (lf 1405154423445291048) (lf 1080956277062271016) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1567320846489067610) (lf 6789068426640514777096) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658034801) (lf 7969876243231931924530) (lf 8658034801) (lf 8658034801))) (node (node (lf 417827) (lf 1008913531397734458) (lf 417827) (lf 417827)) (node (lf 1459221259480481796) (lf 9150548925446248644652) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990819) (lf 97865930522636) (lf 1990819) (lf 1990819)) (node (lf 3309875) (lf 108864805060676) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 118760409858116) (lf 155653)) (node (lf 1351717) (lf 1116999922454822970) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 9298140892434703007788) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 101164465455116) (lf 7315693637) (lf 7315693637))) (node (node (lf 11342520453) (lf 3309923) (lf 11342520453) (lf 11342520453)) (node (lf 129205167038635) (lf 9150359758868735950864) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300559) (lf 1135043453861691444) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679251) (lf 118757188632596) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724123619464) (lf 1116982327450206224) (lf 79724123619464) (lf 79724123619464)) (node (lf 92487031319405306755432466) (lf 6715398554930970476572) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443449493) (lf 909817291058266148) (lf 16443449493) (lf 16443449493)) (node (lf 8389615731) (lf 11006738468) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 1080958476085461027) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 9297978760649094119464) (lf 12416639145) (lf 12416639145)) (node (lf 15101305051) (lf 6789140484234552836104) (lf 15101305051) (lf 15101305051)) (node (lf 17249050849) (lf 108863597101106) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1204363) (lf 3342661) (lf 118760812511306) (lf 1204363)) (node (lf 30239724216359) (lf 1117010368419266646) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973270537) (lf 7896026214343152943150) (lf 5973270537) (lf 5973270537)) (node (lf 15503777959) (lf 118756651761676) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 1008885487811067920) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434513) (lf 9150666026733141884986) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867061) (lf 8117333094534983532580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 981891931620196380) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299827) (lf 9150404801462079504412) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415303) (lf 990895278490615868) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329235005) (lf 8117540261217354580006) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 927837191689322542) (lf 51129237020685) (lf 51129237020685)) (node (lf 102816351084699) (lf 8265123222106065813544) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 97865662087176) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 103366441533496) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 120960775323736) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1135039058432458864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 9298167915131978907694) (lf 14698537163) (lf 14698537163)) (node (lf 13429734148749317144620) (lf 738671709997269012) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 103365704237196) (lf 8043744265628499492880) (lf 103365704237196) (lf 103365704237196)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 7674674287159932289060) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220741) (lf 927833893154439208) (lf 1220741) (lf 1220741)) (node (lf 31339772796967) (lf 9298239962830412316700) (lf 31339772796967) (lf 31339772796967)) (node (lf 136904298930391) (lf 13556768842) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153060609204125884) (lf 7969876238833885413418) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730829) (lf 117660831105076) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 8855220876281263800364) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345474265) (lf 9003001974662858768392) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391773) (lf 945857084065988664) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11208302727) (lf 11208302727)) (node (lf 828755251310133384) (lf 6862945479326081286160) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14832771213) (lf 1117005965339246644) (lf 14832771213) (lf 14832771213)) (node (lf 16040943791) (lf 8117396136133673811988) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 89619861766160) (lf 13892706443) (lf 13892706443)) (node (lf 3154485265) (lf 6862945485923151052828) (lf 3154485265) (lf 3154485265)) (node (lf 8929206034056095482002) (lf 666609717040283660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515480) (lf 7969885242734605287460) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14563860629) (lf 783720904101576748) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 7600842277067709333544) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 120953527591004) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 7674674294856513683506) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 927848737836482614) (lf 1237135) (lf 1237135)) (node (lf 2097336) (lf 9150404810258172526636) (lf 2097336) (lf 2097336)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885)) (node (lf 3424553) (lf 9002947960054632546364) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155655) (lf 3326265) (lf 134153572876356) (lf 155655)) (node (lf 88255274414894044227608610) (lf 981897981551394894) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118211393151111) (lf 9150666019036560490540) (lf 118211393151111) (lf 118211393151111)) (node (lf 6778560549) (lf 103363488743436) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3260781) (lf 2885787659) (lf 2885787659)) (node (lf 8633859947400709554314) (lf 6862972500923845558288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 113813078204559) (lf 8855446061760190873654) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 134150351650836) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 756694358065217564) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 8855220867485170778140) (lf 133603213598867) (lf 133603213598867)) (node (lf 16443285653) (lf 14966620196) (lf 16443285653) (lf 16443285653)) (node (lf 16980599003) (lf 6936777503711955402790) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 1116987273641295907) (lf 10537361555) (lf 10537361555)) (node (lf 2039993) (lf 8855274917277769089064) (lf 2039993) (lf 2039993)) (node (lf 14832853149) (lf 8117306057544056471560) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 114361155321906) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7158066364012550996100) (lf 3375433) (lf 115462680232016) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1080983770423492698) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352457) (lf 8264979110216524578862) (lf 5973352457) (lf 5973352457)) (node (lf 7315742763) (lf 9396125708) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957921293) (lf 3424633) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234829) (lf 7896026197850478526480) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192721) (lf 9298122896727891165262) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250681396) (lf 6789203550022498926628) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 29139004465157) (lf 1116978477548199964) (lf 29139004465157) (lf 29139004465157)) (node (lf 33538930286629) (lf 8855364982673246896156) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 945863680263340100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 134151559610406) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 981891932828155950) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126003273486385306) (lf 8855446054063609479208) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1843423) (lf 103363220307976) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 107764488110136) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3227987) (lf 134154915053656) (lf 10000375941)) (node (lf 22542605918217) (lf 6346382602065745772560) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698504331) (lf 837769590141796404) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 765693307761541140) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 3539327) (lf 11610988677) (lf 11610988677)) (node (lf 3154468879) (lf 8265123208911926280208) (lf 3154468879) (lf 3154468879)) (node (lf 12470404365078690807826) (lf 9150593986731289870426) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986798647) (lf 828752498637864996) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 981877088682983464) (lf 5838921751) (lf 5838921751)) (node (lf 65424767508503) (lf 6715389554328785485864) (lf 65424767508503) (lf 65424767508503)) (node (lf 2040025) (lf 13959422032) (lf 2040025) (lf 2040025)) (node (lf 1007735) (lf 7969930282029413957674) (lf 1007735) (lf 1007735))) (node (node (lf 990895282651873420) (lf 123158389325876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916399599773) (lf 837764092583641132) (lf 103916399599773) (lf 103916399599773)) (node (lf 1153045214564942040) (lf 6789068428839538032652) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359007) (lf 12348915768) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3342685) (lf 11208417415) (lf 11208417415)) (node (lf 101166412497032) (lf 8855193839290336739344) (lf 101166412497032) (lf 101166412497032)) (node (lf 114362766885004) (lf 1080981565829988404) (lf 114362766885004) (lf 114362766885004)) (node (lf 8855513644349823500462) (lf 7969840197942238478356) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 878301992559493136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583686673) (lf 8855193845887406506012) (lf 7583686673) (lf 7583686673)) (node (lf 14564352149) (lf 9396019212) (lf 14564352149) (lf 14564352149)) (node (lf 13872528070710259286072) (lf 111061680865316) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12416360585) (lf 819749701120606252) (lf 12416360585) (lf 12416360585)) (node (lf 1107986675685179542) (lf 9150368779262130241576) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9224371956933029609626) (lf 16376389748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 9002839868166017318962) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 1080963977066709046) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 9150422824656682041388) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 747674511205515276) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 118759872987196) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 8117504250012521594950) (lf 1106053)) (node (lf 95119098552453) (lf 1080977173353726030) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035941177349128326) (lf 837765192095268910) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 134155788124324) (lf 108861046964236) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 10403029131) (lf 3408241) (lf 10403029131) (lf 10403029131)) (node (lf 3020251173) (lf 8264925050528321617936) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125265038) (lf 8265105217603160948794) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880243) (lf 91270471270436) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 837755296490618908) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098997070428668052) (lf 990885382885965866) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16846250203) (lf 101166210285606) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 1135001675037114412) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 8265069178910537269288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 7231871349203642138632) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 9002983983354093436978) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 9002983999846767853648) (lf 2483101701)) (node (lf 127005338443943) (lf 1080987068958376032) (lf 127005338443943) (lf 127005338443943)) (node (lf 1477229061658411016) (lf 8265069182209072152622) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16846250155) (lf 6567779561946705330196) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997285959254020) (lf 3539321) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59927477723149) (lf 7896044212248988041232) (lf 59927477723149) (lf 59927477723149)) (node (lf 132506252353743) (lf 9298167932724164952142) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114419) (lf 7674647265562168016932) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243022085866012676) (lf 774711505823563816) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 64325255864357) (lf 9150548916650155622428) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 107759388057668) (lf 1777753) (lf 1777753)) (node (lf 139105067049149) (lf 8117369126630537445418) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736230924) (lf 1116988376039227438) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504349) (lf 9298239969427482083368) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 8117459179931387346952) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 111063023042616) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 8264843985735028801552) (lf 2751766537) (lf 2751766537)) (node (lf 14027415749) (lf 1116992771199516724) (lf 14027415749) (lf 14027415749)) (node (lf 7449927759) (lf 7305712375291212873748) (lf 7449927759) (lf 7449927759))) (node (node (lf 3154255887) (lf 10939293748) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 9150593946049359642640) (lf 131403384971407) (lf 131403384971407)) (node (lf 14698602707) (lf 9298276025712291807322) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 103365099356196) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761431) (lf 1080956280485314600) (lf 1761431) (lf 1761431)) (node (lf 93696104730989123407855638) (lf 8043555127638289121320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 14093639762) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 118758665027626) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 131954482479156) (lf 270351) (lf 270351)) (node (lf 1135011022429847708) (lf 1008900880973856812) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876645) (lf 6125057699778824273932) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 107764756545596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 774698304234946576) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1080983764853276724) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 107762072190996) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 44531361882121) (lf 927848735286345744) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583637521) (lf 774704901304713244) (lf 7583637521) (lf 7583637521)) (node (lf 16443400389) (lf 909808494965243924) (lf 16443400389) (lf 16443400389)) (node (lf 136905641107641) (lf 9002947946860493013028) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101165137297544) (lf 927836092177694764) (lf 101165137297544) (lf 101165137297544)) (node (lf 66524279136309) (lf 927833887449972776) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 9002641686692668473352) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067577) (lf 8117414167024857743410) (lf 8658067577) (lf 8658067577))) (node (node (lf 303139) (lf 927848738104918074) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 9298086849239174463532) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 93467883945996) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 12617351228) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 120959567364166) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1008923975214694486) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973270597) (lf 1080959575597154350) (lf 5973270597) (lf 5973270597)) (node (lf 16040911047) (lf 7969930265536739541004) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 819734300642934800) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 9150566947541339553850) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 7453250307880231714852) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 878301993364799516) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 1008892084880834588) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 12348809272) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 108862791794726) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 819750800632234030) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 8265105207707556298792) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810589) (lf 93467615510536) (lf 1810589) (lf 1810589)) (node (lf 3227907) (lf 134152364916786) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 13959528528) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 1117015865977405536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175256455500754599946) (lf 8265123225404600696878) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68726792478765) (lf 7305649324896429572116) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10537246859) (lf 3391869) (lf 10537246859) (lf 10537246859)) (node (lf 103915460010125) (lf 7896134284241535614992) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206673) (lf 9150566962934502342742) (lf 15101206673) (lf 15101206673)) (node (lf 16980549861) (lf 801730900873592868) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220755) (lf 107213658423336) (lf 1220755) (lf 1220755)) (node (lf 64325524299797) (lf 8855446047466539712540) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967257) (lf 14966898758) (lf 8120967257) (lf 8120967257)) (node (lf 1153060609606975676) (lf 828755797172748330) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914386186381) (lf 107214597963828) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 6862972516317008347180) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537184) (lf 114358336749576) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3277077) (lf 114361557975096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 6346436645261274316816) (lf 101716168335525) (lf 101716168335525)) (node (lf 13624713357) (lf 1080966172666970164) (lf 13624713357) (lf 13624713357)) (node (lf 16175194343) (lf 801722104780570644) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 878294295977984016) (lf 9731956871) (lf 9731956871)) (node (lf 130853629149326) (lf 6346436651858344083484) (lf 130853629149326) (lf 130853629149326)) (node (lf 14698569875) (lf 9298276037806919712880) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 8117450188125295378468) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 1116985074618228776) (lf 14429642887) (lf 14429642887)) (node (lf 101717107957911) (lf 9297933724652820332584) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 14496292952) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 134151828045866) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 136352529055796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 17248526521) (lf 7600878308063751618604) (lf 17248526521) (lf 17248526521)) (node (lf 942187) (lf 7231862344203410636812) (lf 942187) (lf 942187)) (node (lf 3326245) (lf 7748569363040101335100) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061023700435124228) (lf 3539297) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 7895981161854204739600) (lf 102816082665643) (lf 102816082665643)) (node (lf 100949364644900102929465358) (lf 1117015860944044084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541456) (lf 111060607123476) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 79724190736521) (lf 1008895936393117712) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439284441139) (lf 8855211860285916020764) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482329) (lf 9932890132) (lf 16443482329) (lf 16443482329)) (node (lf 1121531563521802424) (lf 972867686713983012) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118759605043336) (lf 981879287706239020) (lf 118759605043336) (lf 118759605043336)) (node (lf 1405189058262892584) (lf 1116985074618105896) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1567305453124927516) (lf 81372987424776) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658034785) (lf 8117450195821876772914) (lf 8658034785) (lf 8658034785))) (node (node (lf 1351843) (lf 1080966176089964602) (lf 1351843) (lf 1351843)) (node (lf 1876165) (lf 9298122878036193493036) (lf 1876165) (lf 1876165)) (node (lf 1597603) (lf 801717706734059532) (lf 1597603) (lf 1597603)) (node (lf 3375413) (lf 7969903274725300846660) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 120959433146436) (lf 286725)) (node (lf 29140078370853) (lf 1135009371618508858) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687883271) (lf 8855446056262632734764) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693605) (lf 828739304498331660) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342585993) (lf 3342691) (lf 11342585993) (lf 11342585993)) (node (lf 102816082649227) (lf 9297933711458680799248) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967751) (lf 9150422830154240180278) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 9002983966861419020308) (lf 7852679219) (lf 7852679219))) (node (node (lf 114358941237388) (lf 1116999919636250640) (lf 114358941237388) (lf 114358941237388)) (node (lf 102816619585683) (lf 7895990175650529263644) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482309) (lf 990882084351082532) (lf 16443482309) (lf 16443482309)) (node (lf 8389615707) (lf 134151425392676) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 1080958479508570156) (lf 6107144219) (lf 6107144219)) (node (lf 16711622839) (lf 7600896320263237877800) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 7231862342004387381256) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105597) (lf 9002902918560800620594) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1335435) (lf 3162439) (lf 120959835799626) (lf 1335435)) (node (lf 30239321546759) (lf 1135024766928781398) (lf 30239321546759) (lf 30239321546759)) (node (lf 5973352517) (lf 8264961095818015064110) (lf 5973352517) (lf 5973352517)) (node (lf 1108016365720617126) (lf 972854492574449676) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 1080943082922737680) (lf 7315234853) (lf 7315234853)) (node (lf 7584096337) (lf 8043744299713359953998) (lf 7584096337) (lf 7584096337)) (node (lf 66528306044981) (lf 93469494558756) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 8264979100320919928860) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 14966816828) (lf 119311441649815) (lf 119311441649815)) (node (lf 68726792364093) (lf 118758396592166) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 963865988708352046) (lf 51131384569877) (lf 51131384569877)) (node (lf 846779546229620890) (lf 8855419032465845207080) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 778331) (lf 9002812823478508863496) (lf 778331) (lf 778331)) (node (lf 3350935) (lf 9002857885863061717048) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 990910672525819992) (lf 10000343173)) (node (lf 1384489) (lf 1135039060579942512) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 9150666020136072118318) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314407980) (lf 9002749779680795328532) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10537279629) (lf 3383707) (lf 10537279629) (lf 10537279629)) (node (lf 103365704188044) (lf 8265105194513416765456) (lf 103365704188044) (lf 103365704188044)) (node (lf 63228026216531) (lf 9298239994716249522262) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147479) (lf 7748461263454904713252) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 927848736896958504) (lf 10537312389) (lf 10537312389)) (node (lf 31339772796951) (lf 9298275991627431346204) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272279) (lf 14966931530) (lf 15101272279) (lf 15101272279)) (node (lf 1056891) (lf 107763548586026) (lf 1056891) (lf 1056891))) (node (node (lf 846763051944411276) (lf 119857706909748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107373) (lf 9150368781461153497132) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441489) (lf 9127690248) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 118759604551736) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3244381) (lf 13355786375) (lf 13355786375)) (node (lf 101166412513444) (lf 7600815242275805528080) (lf 101166412513444) (lf 101166412513444)) (node (lf 14832672909) (lf 1135020364117164084) (lf 14832672909) (lf 14832672909)) (node (lf 16040911055) (lf 101165002326036) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 79169333919760) (lf 11745222791) (lf 11745222791)) (node (lf 7583686701) (lf 7895963154052764991516) (lf 7583686701) (lf 7583686701)) (node (lf 14832836819) (lf 882782499154460684) (lf 14832836819) (lf 14832836819)) (node (lf 13872528070710259515448) (lf 108862657576996) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416376969) (lf 878297596391964716) (lf 12416376969) (lf 12416376969)) (node (lf 828762948696850582) (lf 7895990182247599030312) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675210) (lf 884831) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 8117396152626348228658) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 963877534855512118) (lf 1826967) (lf 1826967)) (node (lf 1597507) (lf 9297978762848117375020) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 738667311950757900) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 7969939299124273365052) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 1098986069003436100) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1008919577168183374) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173319) (lf 9298239971626505338924) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443547845) (lf 107761535320076) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033271307) (lf 3309933) (lf 5033271307) (lf 5033271307)) (node (lf 8633913990596238000266) (lf 7600842263873569800208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 9150593966940080570422) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 1098959680724369428) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 878294296783290396) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 9150368772665060474908) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269854691524) (lf 11140849702) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980598971) (lf 8117369124431514189862) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 1116987276527599660) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 9150422822457658785832) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 90169080578056) (lf 16980353243) (lf 16980353243)) (node (lf 17248952545) (lf 9002947954557074407474) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3424585) (lf 8117540284307098763344) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1117012567442522202) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473105837752328) (lf 8855274920576303972398) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 7181262891) (lf 134149814779916) (lf 7181262891) (lf 7181262891))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 8264961079325340647440) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206735) (lf 8265123242996786741326) (lf 15101206735) (lf 15101206735)) (node (lf 13724918087124272316468) (lf 6936777502612443775012) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836931262867980292) (lf 1116978477548462108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538930286613) (lf 9150512887853136592924) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 990899676537126980) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 6789203553321033809962) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1008901984982138926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1126002723126591642) (lf 9150593959243499175976) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827035) (lf 9002857859474782650376) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 9002893914660080746552) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3277139) (lf 14764834908) (lf 11074117765)) (node (lf 3825541159) (lf 6420169578360718196752) (lf 3825541159) (lf 3825541159)) (node (lf 15772246155) (lf 927841584031383604) (lf 15772246155) (lf 15772246155)) (node (lf 7584211047) (lf 6789203541226405904404) (lf 7584211047) (lf 7584211047))) (node (node (lf 11611119757) (lf 89619861889040) (lf 11611119757) (lf 11611119757)) (node (lf 7449468971) (lf 9150566924451595370512) (lf 7449468971) (lf 7449468971)) (node (lf 12470512451469747699730) (lf 9298167939321234718810) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 9002839860469435924516) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237139) (lf 981891932425502760) (lf 1237139) (lf 1237139)) (node (lf 65424633258007) (lf 6862963506918730334248) (lf 65424633258007) (lf 65424633258007)) (node (lf 16711950553) (lf 14966980688) (lf 16711950553) (lf 16711950553)) (node (lf 1007727) (lf 114360618450986) (lf 1007727) (lf 1007727))) (node (node (lf 990895282651824268) (lf 131948911951907) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12684992669) (lf 927836086473228332) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942032) (lf 81373255860236) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490079) (lf 134152767569976) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 9150341744470226436112) (lf 1400875) (lf 1400875)) (node (lf 120960239353996) (lf 1117010363385823284) (lf 120960239353996) (lf 120960239353996)) (node (lf 1974385) (lf 103364025614356) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 837759150552727568) (lf 1187857) (lf 1187857)) (node (lf 3020234769) (lf 9150341751067296202780) (lf 3020234769) (lf 3020234769)) (node (lf 14832787653) (lf 14966423564) (lf 14832787653) (lf 14832787653)) (node (lf 13872528070710125068344) (lf 7969930278730879074340) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14563844233) (lf 878301994438541356) (lf 14563844233) (lf 14563844233)) (node (lf 1107986125593821334) (lf 9297942731852075089960) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956382669815962) (lf 5460866824533992112136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 7231970451485188653106) (lf 1958111) (lf 1958111))) (node (node (lf 6509830173) (lf 1080971125167358006) (lf 6509830173) (lf 6509830173)) (node (lf 680003) (lf 8265069181109560524844) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 6789167508031340363788) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 972880880853516348) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 114362497499206) (lf 1138821)) (node (lf 125905692598437) (lf 1117005970372755534) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 927837185984856110) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 891789699281633292) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3441009) (lf 11476770955) (lf 11476770955)) (node (lf 3020251149) (lf 8855220860888101011472) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092016033906830) (lf 8855401027962940342330) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 9002758795676143108132) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 878297595318222876) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 927827290380206108) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269451923604) (lf 14966669354) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16846250171) (lf 103365233573926) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 1135014320024813612) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 8855364989270316662824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 7969741112153366380552) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 120958225186866) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 120960238452816) (lf 4630585349)) (node (lf 100616656707719) (lf 1117015860944044067) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663051) (lf 9298086850338686091310) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 6789140490831622602772) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997286160605188) (lf 3187075) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915460059301) (lf 8264979093723850162192) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573265) (lf 9150666037728258162766) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549875) (lf 7969795170742057713700) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836931262867980292) (lf 878296496611885096) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325255864341) (lf 8265123215508996046876) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288983) (lf 909835982755938374) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719037) (lf 97867943788586) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86322065875085) (lf 1116999921649516590) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860085) (lf 9298275998224501112872) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555800657) (lf 108860778528776) (lf 53332555800657) (lf 53332555800657)) (node (lf 3457297) (lf 909828287046959160) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 8855139796094808195088) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832771275) (lf 1135007169977434164) (lf 14832771275) (lf 14832771275)) (node (lf 7449927727) (lf 7674647256766074994708) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301739535) (lf 734172510832263184) (lf 5301739535) (lf 5301739535)) (node (lf 131403384938639) (lf 9298167898639304491024) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 9150666047623862812768) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 9002857874867945439268) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1080971124227833896) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 8264916056523206393896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 14966997074) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 972870985248866346) (lf 974943) (lf 974943))) (node (node (lf 221207) (lf 136347495333923) (lf 221207) (lf 221207)) (node (lf 516155) (lf 1080958476085526572) (lf 516155) (lf 516155)) (node (lf 942181) (lf 6272631652368769122316) (lf 942181) (lf 942181)) (node (lf 3227941) (lf 7453376421863937851452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2751537159) (lf 3473761) (lf 2751537159) (lf 2751537159)) (node (lf 90068884532267570048622626) (lf 6715389541134645952528) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535523139655) (lf 1117012562409111604) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541456) (lf 9002893894868871446548) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5435957261) (lf 963877532305375248) (lf 5435957261) (lf 5435957261)) (node (lf 1369119578441187344) (lf 6715389547731715719196) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 14161584277) (lf 936830092729516052) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315284696) (lf 115459727441956) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 118757323341960) (lf 927848737165393964) (lf 118757323341960) (lf 118757323341960)) (node (lf 66524279136297) (lf 963862685005807656) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 6051198663690790535176) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 103366038880306) (lf 8658067569) (lf 8658067569))) (node (node (lf 319523) (lf 963877535123947578) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 765688909715030028) (lf 1925283) (lf 1925283)) (node (lf 3326257) (lf 134153036005436) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 13288439878) (lf 1204359)) (node (lf 1026913085091496068) (lf 1008923977362178134) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4765294601) (lf 1116988373152989230) (lf 4765294601) (lf 4765294601)) (node (lf 16040911015) (lf 114358605185036) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3228021) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723179) (lf 837748699420852240) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436465169) (lf 8855446063959214129210) (lf 5436465169) (lf 5436465169)) (node (lf 66528306159669) (lf 7674611236765148987428) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864371) (lf 1080949679992504348) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254355) (lf 14966784056) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084845) (lf 111061815083046) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 878301994572759086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399583387) (lf 8855401018067335692328) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 765686710691774472) (lf 16980353181) (lf 16980353181)) (node (lf 3285391) (lf 1098976173398786098) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 134154378182736) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 1135030264486920288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328513094792527882) (lf 9298140893534214635566) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930661) (lf 7674584206371291693076) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11610988683) (lf 3416479) (lf 11610988683) (lf 11610988683)) (node (lf 846771849111306380) (lf 8265069165716397735952) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16174948497) (lf 8855446079352376918102) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863588) (lf 9002812838871671652388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537312403) (lf 819747502097350696) (lf 10537312403) (lf 10537312403)) (node (lf 64324987297813) (lf 9150593952646429409308) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248956297302) (lf 108858899685446) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445872513900345000124) (lf 9002839863767970807850) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719730843) (lf 102265520603188) (lf 121508719730843) (lf 121508719730843)) (node (lf 33538661785629) (lf 7600842279266732589100) (lf 33538661785629) (lf 33538661785629)) (node (lf 106390194929471084095471648) (lf 8117540244724680163336) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293461) (lf 9002947957855609290808) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 92919941079177) (lf 6420223621556246741008) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832722061) (lf 1116994970222805044) (lf 14832722061) (lf 14832722061)) (node (lf 16175194319) (lf 9002812830075578630164) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 774708755769425936) (lf 11745239183) (lf 11745239183)) (node (lf 130853629116558) (lf 6420223628153316507676) (lf 130853629116558) (lf 130853629116558)) (node (lf 16309182611) (lf 1826879) (lf 16309182611) (lf 16309182611)) (node (lf 9150697582724241866934) (lf 107763145932836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 1116999921246863400) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669491) (lf 783718697629237288) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 14967046232) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 1098971775352274986) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 138549404860468) (lf 1269911) (lf 1269911)) (node (lf 1540280) (lf 7896026213243641315372) (lf 1540280) (lf 1540280)) (node (lf 106994141370981130044981282) (lf 7305649320498383061004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 8117504244514963456060) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9731907719) (lf 3162467) (lf 9731907719) (lf 9731907719)) (node (lf 96218878664843) (lf 8043555114444149587984) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644900102929432590) (lf 1135030259721961524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541456) (lf 114359142055956) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 114908697059469) (lf 1008913528579162128) (lf 114908697059469) (lf 114908697059469)) (node (lf 63225878454323) (lf 9150359765465805717532) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832836757) (lf 14966489108) (lf 14832836757) (lf 14832836757)) (node (lf 1153058410315055288) (lf 9002983975657512042532) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1269787) (lf 981891932693938220) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 1134999473396023336) (lf 12416639145) (lf 12416639145)) (node (lf 1567320846287716380) (lf 9002677715489687502856) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8657969249) (lf 107764085456946) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368227) (lf 1080971125435793466) (lf 1368227) (lf 1368227)) (node (lf 1613957) (lf 8265123224305089069100) (lf 1613957) (lf 1613957)) (node (lf 8929278100447367282850) (lf 6936804511016068513804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 111063828348996) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3522871) (lf 9003002007648207601732) (lf 548869)) (node (lf 29139809902597) (lf 1135014320964337722) (lf 29139809902597) (lf 29139809902597)) (node (lf 98531217821735768159698950) (lf 9150593961442522431532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852564549) (lf 9002839847275296391180) (lf 7852564549) (lf 7852564549))) (node (node (lf 756683911430455428) (lf 3178861) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 783705503489703952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858267791) (lf 8265069186607118663734) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986896947) (lf 120956211920916) (lf 7986896947) (lf 7986896947))) (node (node (lf 114358941237384) (lf 1134996725959720976) (lf 114358941237384) (lf 114358941237384)) (node (lf 133603213631667) (lf 8043564128240474112028) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832672917) (lf 1004423674189283364) (lf 14832672917) (lf 14832672917)) (node (lf 8389615675) (lf 1098968476817391652) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959644171) (lf 1080958476085649452) (lf 3959644171) (lf 3959644171)) (node (lf 1515689) (lf 7896044225443127574568) (lf 1515689) (lf 1515689)) (node (lf 1810651) (lf 7305649318299359805448) (lf 1810651) (lf 1810651)) (node (lf 17249018097) (lf 8117477217419641045042) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597579) (lf 3211591) (lf 7969939310119389642832) (lf 1597579)) (node (lf 56628540153895) (lf 1008926174237950042) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436383241) (lf 8855256906177794457646) (lf 5436383241) (lf 5436383241)) (node (lf 1925227) (lf 120955675049996) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 3375481) (lf 15944059559947) (lf 15944059559947)) (node (lf 4094009357) (lf 1116971880478572560) (lf 4094009357) (lf 4094009357)) (node (lf 6510223377) (lf 8265105228598277226574) (lf 6510223377) (lf 6510223377)) (node (lf 68727329300533) (lf 765702103854563364) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1220629) (lf 1080953531236483100) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 9150422815860589019164) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 909834883244310596) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419804) (lf 120957419880486) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569869) (lf 963877534318641198) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126003273486450858) (lf 9150566937645734903848) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778327) (lf 101164197019656) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 7969876246530466807864) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3162451) (lf 9003002018643323879512) (lf 11074084997)) (node (lf 2751782949) (lf 1135043458626453624) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 9298239972726016966702) (lf 13893197963) (lf 13893197963)) (node (lf 13429788191944845590572) (lf 91269397528596) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11611021453) (lf 3408255) (lf 11611021453) (lf 11611021453)) (node (lf 1433647) (lf 8855401004873196158992) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 9298276023513268551766) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147447) (lf 8117396144929766834212) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 963862690173468712) (lf 1237015) (lf 1237015)) (node (lf 65424767508531) (lf 6420241649148895789096) (lf 65424767508531) (lf 65424767508531)) (node (lf 16711950553) (lf 945870277333106768) (lf 16711950553) (lf 16711950553)) (node (lf 1056887) (lf 108863060230186) (lf 1056887) (lf 1056887))) (node (node (lf 990878240020267148) (lf 119859854393396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685107357) (lf 9297942734051098345516) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005191888) (lf 134149546344456) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490077) (lf 120958627840056) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 11208351879) (lf 11208351879)) (node (lf 92919873962120) (lf 7895963147455695224848) (lf 92919873962120) (lf 92919873962120)) (node (lf 120960239354052) (lf 981902372551442484) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040911023) (lf 9002839851673342902292) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 107212047810576) (lf 13892706439) (lf 13892706439)) (node (lf 3154452497) (lf 8043537106642709839900) (lf 3154452497) (lf 3154452497)) (node (lf 14564352197) (lf 909804096918732812) (lf 14564352197) (lf 14564352197)) (node (lf 113643749955258445950812216) (lf 9002902910864219226148) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14563860617) (lf 94568939159596) (lf 14563860617) (lf 14563860617)) (node (lf 1107986675685277862) (lf 8264925063722461151272) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8191345281055680184474) (lf 1826924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 101167015591986) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 981891933365026870) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 8264979109117012951084) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 9002749775282748817420) (lf 1876131) (lf 1876131)) (node (lf 3195179) (lf 115461338054716) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 7674755370644922777670) (lf 286731)) (node (lf 88255274414891845003001860) (lf 1008919579315667022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575865442498) (lf 9298276000423524368428) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547813) (lf 882782500026875916) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 3342701) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 7895990169053459496976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191291231262545068174) (lf 9298276005921082507318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 6567788577942053109796) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 774708756574732316) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376620322978) (lf 9297942725255005323292) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 990910679371776148) (lf 14966636582) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16846315739) (lf 97867675353126) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 1116987273641484332) (lf 12550643867) (lf 12550643867)) (node (lf 94902964506261946789871642) (lf 9297996775047603634216) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853149) (lf 738665112927502344) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 115460666966066) (lf 2105585) (lf 2105585)))) (node (node (node (lf 872488965) (lf 3457353) (lf 118761215164496) (lf 872488965)) (node (lf 100617059377319) (lf 1135026965952036954) (lf 100617059377319) (lf 100617059377319)) (node (lf 1477229060987322376) (lf 9150422825756193669166) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16040943819) (lf 1098955282677858316) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652990688889487364) (lf 3473785) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723173) (lf 8855256889685120040976) (lf 59927477723173) (lf 59927477723173)) (node (lf 16174948559) (lf 8855446074954330406990) (lf 16174948559) (lf 16174948559)) (node (lf 13724936101522781798452) (lf 7231925407792333471780) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1243008891726479364) (lf 1116999920441557020) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 64325524332597) (lf 8265105201110486532124) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061472918) (lf 13154115652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792886373586534460) (lf 7453286339975785627690) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280076) (lf 1008913530592428078) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 9298167911833444024360) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 7305793433487435923464) (lf 1827031) (lf 1827031)) (node (lf 3260685) (lf 108863999754296) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 134155183489116) (lf 13221601413)) (node (lf 2751782921) (lf 702640710196887568) (lf 2751782921) (lf 2751782921)) (node (lf 120410416439435) (lf 963870381587218484) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 6936777493816350752788) (lf 7584211023) (lf 7584211023))) (node (node (lf 6346382602072256233604) (lf 94568939282476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 9298140877041540218896) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668770955282) (lf 9150666044325327929434) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130775) (lf 7674692301558441803812) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237127) (lf 1008898686447255592) (lf 1237127) (lf 1237127)) (node (lf 93694038668630720082395158) (lf 7600833269868454576168) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 114356457824336) (lf 1794139) (lf 1794139)) (node (lf 1007711) (lf 936842188229836842) (lf 1007711) (lf 1007711))) (node (node (lf 270363) (lf 131952334995508) (lf 270363) (lf 270363)) (node (lf 16980091053) (lf 963864884029063212) (lf 16980091053) (lf 16980091053)) (node (lf 1153045214564909264) (lf 666609717912698892) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3522847) (lf 1098979471933669432) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 32438747504683) (lf 9297915697060171284496) (lf 32438747504683) (lf 32438747504683)) (node (lf 120959836651660) (lf 1135024762163740724) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211053) (lf 9002857866071852417044) (lf 7584211053) (lf 7584211053))) (node (node (lf 1140973581) (lf 878304191582781456) (lf 1140973581) (lf 1140973581)) (node (lf 7583670313) (lf 9297915703657241051164) (lf 7583670313) (lf 7583670313)) (node (lf 16443482323) (lf 76973062479884) (lf 16443482323) (lf 16443482323)) (node (lf 136905775554745) (lf 114360215797796) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14564139157) (lf 837764099630121004) (lf 14564139157) (lf 14564139157)) (node (lf 1515577) (lf 819747494782468136) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 6051162634893771505672) (lf 1810525) (lf 1810525)) (node (lf 1153058960071049438) (lf 7674692309255023198258) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 6509830161) (lf 1116999922186387510) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 8855364991469339918380) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 7674611223571009454092) (lf 1892515) (lf 1892515)) (node (lf 3178801) (lf 9002983988851651575868) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 115462009143366) (lf 1204357)) (node (lf 774711505958748292) (lf 1135020368882270286) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489704943750) (lf 963865983540690990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798663) (lf 9002902897670079692812) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 7315234859) (lf 9150368766067990708240) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 9150548933142830039098) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 6567806592340562624548) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 89620667072540) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286643) (lf 963856087936040988) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269854576788) (lf 882803389875388466) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16846119099) (lf 9002857875967457067046) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 95668450787374) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 9150512894450206359592) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 8117315064743311228936) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 9003001997752602951730) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 990906274479308880) (lf 1409392645)) (node (lf 127005875314855) (lf 1117015863829921888) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033081278475) (lf 8265105211006091182126) (lf 50033081278475) (lf 50033081278475)) (node (lf 1126030764498567338) (lf 6936714443421567451156) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (node (lf 95119232770189) (lf 8855274904083629555728) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595473) (lf 8265123247394833252438) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980582645) (lf 8117369123332002562084) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243022086335799300) (lf 783718705078321192) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 33538661720085) (lf 8855419025868775440412) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 990900776048754758) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664395965) (lf 801734199408476202) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186389) (lf 1135002774548742190) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064438813) (lf 783720896652492844) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095537232) (lf 111059801817096) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3178773) (lf 7748569360841078079544) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825541129) (lf 9150287701274697891856) (lf 3825541129) (lf 3825541129)) (node (lf 14027415693) (lf 963872580610506804) (lf 14027415693) (lf 14027415693)) (node (lf 7449731119) (lf 7969795161945964691476) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 5301985295) (lf 5301985295)) (node (lf 96218677297294) (lf 9150666003643397701648) (lf 96218677297294) (lf 96218677297294)) (node (lf 14430134419) (lf 9298240000213807661152) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7305793448880598712356) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 1116985074618007587) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730988573316399126) (lf 8855211866882985787432) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439179) (lf 115455969452114) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 9003001993354556440618) (lf 909407) (lf 909407))) (node (node (lf 221199) (lf 136350381572148) (lf 221199) (lf 221199)) (node (lf 516151) (lf 1116987273641361452) (lf 516151) (lf 516151)) (node (lf 876647) (lf 6567779557548658819084) (lf 876647) (lf 876647)) (node (lf 3260709) (lf 108864268189756) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2751537157) (lf 3490145) (lf 2751537157) (lf 2751537157)) (node (lf 90068884478223274941366282) (lf 6862963493724590800912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806795) (lf 1135026961187029044) (lf 61028331806795) (lf 61028331806795)) (node (lf 17181843694) (lf 108861583835156) (lf 17181843694) (lf 17181843694))) (node (node (lf 5435957257) (lf 981874338628845584) (lf 5435957257) (lf 5435957257)) (node (lf 11216124825265393434640) (lf 8043555121041219354652) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 16443400341) (lf 945837291984273428) (lf 16443400341) (lf 16443400341)) (node (lf 1153058410315284664) (lf 8117540260117842952228) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 118759605059732) (lf 963864889196724268) (lf 118759605059732) (lf 118759605059732)) (node (lf 66524279119913) (lf 1008898681950601256) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057693) (lf 6567707497755597504520) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 9002857882564526833714) (lf 8658067553) (lf 8658067553))) (node (node (lf 352291) (lf 981891933633462330) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 8855401020266358947884) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 6789203536828359393292) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 7969885260326791331908) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 134153707094086) (lf 1335431)) (node (lf 1026915284114751620) (lf 1080981571400237142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973352519) (lf 1135002771930906670) (lf 5973352519) (lf 5973352519)) (node (lf 16577781959) (lf 936825695555420172) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624369291) (lf 3277173) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964941) (lf 963849490866274320) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192783) (lf 9150593969139103825978) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329415221) (lf 7748398213060121411620) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834789) (lf 1116978477548339228) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215052822) (lf 882808887433527356) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366109) (lf 114360350015526) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 837765199141748782) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 9150548923247225389096) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 6789203534629336137736) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 7453331383668640809016) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 118761349382226) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 1117024659922944112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519691862294538) (lf 8855446057362144362542) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930605) (lf 7969732111551181389844) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (node (lf 103365704237220) (lf 8855364976076177129488) (lf 103365704237220) (lf 103365704237220)) (node (lf 132506252353681) (lf 9150593984532266614870) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 6936804524210208047140) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 878301994170105896) (lf 10537312389) (lf 10537312389)) (node (lf 93091568025198314593337380) (lf 9298167905236374257692) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711885015) (lf 936859779543466058) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606779068) (lf 103365502009386) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386137229) (lf 107214866432052) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570810925) (lf 7895990184446622285868) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471083827036192) (lf 118756383326216) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326229) (lf 8117513249515194957880) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 756683905725431824) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832771269) (lf 1008919572671742004) (lf 14832771269) (lf 14832771269)) (node (lf 16175194287) (lf 6936804515414115024916) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 878296495001272336) (lf 13892722831) (lf 13892722831)) (node (lf 1071952929991475342) (lf 756690502795198492) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 133605361377491) (lf 9127583752) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 882795694166409252) (lf 2039929) (lf 2039929))) (node (node (lf 10134659209) (lf 1134999476013858856) (lf 10134659209) (lf 10134659209)) (node (lf 101717107859607) (lf 6715398561528040243240) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139035) (lf 14764728412) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105583) (lf 6936804531906789441586) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 138551552344116) (lf 1269903) (lf 1269903)) (node (lf 17181409464) (lf 8264961094718503436332) (lf 17181409464) (lf 17181409464)) (node (lf 1892581) (lf 7674584201973245181964) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 114361826410556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11342520455) (lf 3228003) (lf 11342520455) (lf 11342520455)) (node (lf 129204361732267) (lf 8264916043329066860560) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858300615) (lf 1117024657037197364) (lf 114912858300615) (lf 114912858300615)) (node (lf 17181843664) (lf 9002947938064399990804) (lf 17181843664) (lf 17181843664))) (node (node (lf 114908697059465) (lf 1080953530431176720) (lf 114908697059465) (lf 114908697059465)) (node (lf 63225878470707) (lf 9297933718055750565916) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443449541) (lf 81371108990996) (lf 16443449541) (lf 16443449541)) (node (lf 1153058410180837560) (lf 120957285662756) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1946378259) (lf 1008900885470511148) (lf 1946378259) (lf 1946378259)) (node (lf 1515703) (lf 8264961092519480180776) (lf 1515703) (lf 1515703)) (node (lf 1567320846489067548) (lf 6272631650169745866760) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 17249050873) (lf 9002893911361545863218) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400995) (lf 1116994970222805027) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 8855419034664868462636) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7748461250260765179916) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 114362363281476) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p36259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa360ff828c861b0804186431184020c42271c3f509c508ee0fe823a882b0fc420a45318b5e14c2297c5af0a5d14b62d7852ca0db0384836431584020c52187c201061d0c4e1008312851f07fc147441787e2105a209c3f10825103e1f8840e88230fc420845298b5e14a2295c5af0a55172e2d585ca8adb16b42b645698b5a15a22b3c5ad0acd15ae2d6856a8b9316ac2e445c78b56171a2e6c5ab0b9945de1f8917ea2ab0e148bb513f83fe44fa2fdc5fb22a9469630790f6a23b07ec88e50a78b5e429a86bc20121ad468e45e88bb0e55468617082ef18fe467e37f8c1ca33b041c033823ea337168c2dd8871117a1f0c1ea8183214a06bc06880a50205466660e80dd03d1464e0a3815102a6464c62951978476090430e82daa32b30741748c7ea32731b436683548f7b21b43de8132a32317ac35e47e3915a1f8a8c7c2e7183945660a9915902e9215e43c8856900722b4401518d80ce07a28c5c65f0ced46260c781c4a30f08ec11e80130bbe08728c2c8211141460e88a88a0a303019c8be823e85ab1dbc16a81e8a2ff01bc3118416a2fb0394070802aa2f700642f2821aa2f317b4010823ea2ef1b448bac15106d141860cb9060a2e7037484b5171830606b28b7c19901b207a28b6c1ed10f606b43e4c8190f9145ae38683a68b7f168c2df51698cb619642fe516782a20d928b2c18b0055458e371916190e622ae45688aaa2bf36ac6b881a11af5443e308910ea2bb1d743b18738a2b70fd41f78512a2b316bc83a914b0dae14ba8abc3f30c6a17f28aac5ed004209028a9c1dd02e54546315808b0bba09dc44287ed902e1fb28a7d149229545363af873ea297018c12051498c4218743b7430183f20c028a3c70d075145163c283dea28705441b55141831e072a89fc63501420a3289ec7730d461caa10fc1fb0c1e087a13cd13104f13d061538f40a2770b6489cc6670cc617f213cc1f7011609e289bd13720051f9614f87e4a26f107480c513598022ce40558acca2671e441f15131a11e1eaa897c24f1bd144b63ba872aa24f054c296508787d618b48439126a25700ec890512983ba05d2893c1f7011e09e2892c1fb05764442891c68f0a1d448630183f88fcb180c31583e703ee022c01d82790fca0fe2410c86d1041447e0ee8178a23b184402a821ca237183c35e5119821e00f419e90a9222f428c099511590da1ef2889c04d042d4446026821e8f7f205c3df510f80aa086a886c5e90bd61c6283ac62320e9442e3c2873ea2131e441f0510781ba0412882c3d122071e141f051018b461df425585bc909b180442650ff8fee1eda87ec3f10b6216bc20b50fb8f22173a87cc08f04ed1fde45a87f6a1ef07ec028821ca01b1824302900c9dbf3b7c3008ee0a1eb048c271435387ae0d4a879c3f100d203a420b50f186b241d2184c02b02aa0c241b450ef809a086a876c5a30b7a06ac875c87121d322f43e150e782a605e2872c0dd020d086e0fd821a847f07f411f507583fa41d2871c78b07020f8a870c1850aa912462d880e90921437e38784d90ad121de43c8876a17b012c85e50dd82a20dfc0bc50db8e1206241c950d98b5616542e550d78d2e048c18850d581ba040a869c09d0bde17b42f4828f21a3064c01547a78fa622dc3d346ff8cbe19ea37dc6ff0eba1bea867c8890fa9433638f8646a19717942ef8412a1931c7c35750c783e600e41588210a18b18a432150c38e4219123ddc81f0f3b1e743dd812ea1830e740f450bf903a22264528888a16f06ec0f447e5a16e1f9285ec113005542ee3ce889f0d5d42e636d815d06d142ce04990b2906720cc85bc8b5103542d641988b50fa142ce04890b182be07a2857c607007e0fe2856c6950e2e0c4a855c10f026942a6304833d0421429e36d815d0a5942960f681db0b761f2c462886ea1471f5c850c8910f75427e41988b50f5542760d180b4a13712bc84cc65d0cf5425e32f82dca12b200446288a6a1171c2c2b44649812a033a2e7c5ab0b9d191632485d30c8919fe0b081e88cf319e43af867e822b18a43234113822a044c0f444918cd212423a1c5b10cd212523a0c7410eb61d0a832c20120c9001e00380012115424e2d88490a12341dc0f44825916a20ca3cac7951049423e45a87e4909b1c84323480b82a607a23d2c7a51015209e3ce884c8f331e64413508d8c2241f2845c6290879422641b88a51095421e21e90858f421faa841c647210320cc45a88868fbf22dc3ef483b8c2240223d0c7a1107541fe3ef88b70fcd1f7645a87dc8fd322943f4507d83f6087a83dc8750f6b22643da507982ae056c015415582b205540155077829e0534015507580de0902839c3c707c141c640688c5117141be08b8310a0db1d7c835c27d05b537d615282a3052637d2834cefb05563782783cf070556379a7a0c2ab052a3d02833c6711f95419608b86910621418e0ee81caa0bb077c0e5420d83e6083282dc1fd0bd60c1c1215059a0b6416482e8ed506323dda830c75b05020eaa82dd05b065e0c5c1958ebca0bf1d6c0c783a8a0bb0c741998eaca0b3416482dd05b06460ce4755505b9d9a0c7c7b550599d7e3d7c1938fa4a0af19c47f950558ec2414e033806b03d1372612d82c49adf1d843ad819b0ad135b66b78d6d005e00cc6e44d6d9ade35d401c8d6c9adf00c401b803d1add) (ReplayFast.packedGroup 6 0x129463d51dd98fe01d41018b7b23ba320a8f6c141038d473e8e7847aa3d7111c05151e9888612428f3c17107c5479622191e383361c5c2b551e181be477e0638104a3bb1dd417982ef05d22a9c5eb8c1d01ba031c1e68105163e125c25d8c7b0aee07b48edc0770b7947661ca826d05b5475e06e82daa3ab011c10e51cf886a11ba8e1c6bb0e7101d603a8b7b239e470a8e9d10123a343ac0d751cf80ea47265bd8d0718fe12f48e451cd81ba42928e5c0d508f547265bd8d070cf231fa8e3c183035d471687585bca38731d455351c18c9e100423e4c7585da31d28dfc56f236f12ec2e64d0785de31d61e78bd680eb341c2b7807519062dec8db8c7b0ae231d40c88141038e03140668aa705da2f5a8dbcd070ade2dec8db85cca33310042184d0780ea0f345eb8b7b1a0e43b61768aa69a0f01d41f1837f079a341c8df807d17ae2dec87682ef047631fc25e91069a0f0f345eb8b7b13b6275c0dd80bf038602dc83b91131a0e0b848cc51bf97ae2dec86a91bd85c230728d0c043232b4604043519382e2070c084407580ea0f8a852c65f05b5365633482da98db16f424b919280eb2c7c64180750ade15dc63d879f8a92172a03acb1f18da31ec3cf8e9103da320c3bb85a306fe314c1eb8b7b075e46f455380750a6605c42dd90d5020621bc60e80df101a0b846318bd70cae0f1462e81830e0e42941c9834d110101d674881ed0eee0dfc629836f16f60ebc03a8d95008e01f410e82170bbe0ad412091a1220e19e48ca51a183da1ddc24b80ff0b7a0b5c4398c1d0fc6088c12c4d95a23a314c5bd89d721aa040c0848c1d230e034406f84970446318c2de8d951b26195c437841b107e11f23cfcb1f18da31ec6418b7b0f3e46fc8d08bd6a37f07b43bb80770b7a464e252849918fe4264631479f83da320c3bb8b7b092e16f403b8bd705da0bbc55384bd18fd01de43890e910de20341d783c518ba060c3838395035e09b405282c080eb07b4039824f00ea01dc3cf85bb085616f23cfc3d713b227544398871100643a48c98175024e06b40ea818302fe06041a783550f3e1b243fc830298db31b474891bd154e12ec2e7817102113a4615d911298db0dfc5bd8c6d236e173c0b88d8c98db2dec039824f00f22a9c25d90e50b9e041c2a280df01b631b463184110476100474851bd96f60b9c1798c1d231631fa8ddc4bb0b9d46e61e28312a36f12ec25c91aca36b078c0bc51b38b7646c639691af913e21c28d6cc7f23570bcc55351a9818a071a8d3c13b02ed466e440886ea32f064463a518180be01840f451738f3e1f328b7c1db1105456632e8492a2a302ec015514f8e0a217a890c047042d44663bb85770b7543e632f82d8a1db0b8417782ed183a31fc8b98aa6a1c30e54866c81510f543260918697062542a639586010e5942960f6919aa13b07dc8a850878b464292465c1fd232d23260fe9158918f07f48a748c583da43b2461c1fd230122f601b909c9177180486448b78c02433245ac5ad22dd22b60479086914b07cc88c489987ce448243cc62d21f121b63c7867a90bf16948704819807a42a2104c1f3041109d60fb827484ef07dc13b444187d611022dec5a30b790d561eb8354845307d4114422b83ea08aa116c1f5045910f61f5843c86af0f5c1ab435187ae0d421a7c3d7069d0e461ea8390841f07cc107420b83e6082a108c1f304210c0e0fc830287f30f9c1fc44cd87da1332203c3e9080d13261f684c889a30fb426844cb87da132a2aac5a50aa911ee2d4847a8f9720643e5481590322052403c819100d1ffe40c87fe83b721e40ed47c790f21f1a422c879108920c643c885e902f21e44184011902e00423fac8170fe91f6e40b87da8f67205c3d947a9902e1ea23cfc86d0f3d21a643688688f6321b43d8484f90da213a44bc899112d210e44c8842905f22644174855915a2152416c8ad1059227e45e88ba90bb22f442e480f917a203a3fec8bd0ff9220646288808f4723143d1485b918a216a429c8c510a520fe462883e901b23144064801918a2002448c891113d219e448886690b3224442c480991222022432c8a510c920de45288368fe722943f947ad914a1eb23f8c8b70fe121f645a887c8f2722d43c94847916a211a3acc8cb0eb122164638758910723243ac488191861d622eec8810bb921fe43f85dc90fb21f42ee47cf910a17723e6c8830bb9076e3e681da8f971f3c0ed47a38f96076a008c7a300211e7e3cf80108f371e6c00847978f2e00423c9c79300211f0e0f685a30b7a21c445e87c3030606b445d87070e5621bc462880d06520e4a8bfc45108fe11c21c7c3d5071d0e4e1ea8392872b0f541ca45538b4a154a28fc5a70a3d11f62d4847c88770fac21d443f87d610fa21cc3eb0871133e1f684ce8b77168c2dd45b78b4616da2dcc5a30b71422e2d6908aa29b1d948a6514b83fa452a893c5af224d455e0ff9156a1e3188c878511183f64442889c1fb222544060f79100a1eb1a5c87a50af87ce42ba863c605218d432e03290caa15b080485650db87aa436a86fc5ad21bd08760fd821c842f07ec10b421983f6086224ac5b109290a1e0ff8286851707fc145428983fe0a222b2c5ad0ac911461f98450a0df0804837448f8b62123a246c5b10919124e2d88492848307f4120423d83fa08f2121c1fd0485)) (q (ReplayFast.packedGroup 6 0x326c0ebd23d098103be0eb80ef035d060624b87770aee1f0c1758c2f0eba1d7c1a78c850eb607b4915887110ea225c8748873105a16cc0c0874d1c5219ca91ec5870ebe1d6c074844305ba12542b282330462491a714c70519360bac617871d0b0e48f403980f1036606bc093817d0ad615a40bd845709d238a291ec497098203a4221923c830315dc24b81ed245621c444f870310ea1ed48748873100620b443787770f8646c489690a90cde18e40c0434f845e0b740f1836a830327fc50081ed02fe168c1eb88810d961f3c43e881b249e03c40d981af02560cd419481d50302004402d834ea49f28040f6849701f244ac219524da22a1faa925c4d3214d4926311806f0829491e2698414a48b0be417d8b23045e0d9a921c18704ed47be5939197878a48926cac0e91b291c0e34f8703225945963d9882282ff04a40bf4c7f8cd2130203ac07522c912f624b867880eb12f403a910923dd3076022918100552f5e8d785ba96f7077c0834aa78c6a424a25ecaa7097a01d491983dd07c2465c63f875f17ae0bbc1728b7b183a037492290e4a45b183c10c521f842e086400a85e10515320e1408c82a32f2a9c0638aa7097a042403a91072466307463f82e9010a2dea42ec85d10e1459603a923318fd275e040802b031604e40e244bd954e12f44eb4c83860a00aa4ebcaa70976275a63dc183243d2c7e0c5818d0055276e0c981e893af31ec63f8aa700ea276c4eb8c8303da2c7c06283dd07c20e1c3af8b7b05d20bbc60e8bd701ba435416d816b010201f413e91650389320e63f8aa7245a2c7c0628c7b0efa01d41ee910507c2320c3af91970b7a21cc3f1924317ae0bbc1728b7b183a037486a924584be0b72921d243154d48b65538c7b00ea440c641922b10e648b45eb87e3248548b603a83dd05de48b290fc3bb243d490e063807507c21d7c1ee836f058a080c1c38b7b05d2307406e90d505ba01cc1108258a48301f4015523f8322072a91ec43107fe12521b1c3630621472e8e5856a8e7f1d743b1873ea4771ecc44752398da61dba91bc65708f548d6349876ea4671e3c1f0523180a2087a917c05120f948b61c38b7aa45345fc237519780ea15bc2b89197039548764168430a35b07ac915865587761952553d21d154e48a48d6522b8aee1ddc2de522996f60b9c60e92278f1e462a8d6d21d235a2dea912c3e104f61d6c3af83ab03be467a911c765075548860c1921f8e0e0e5290ec07524370e1c1ee480b8b5e202a90cc82f10e9485e09f813900550d3626d802a80eb0d349008074a42b2114441520990aa147a8fac54521cd476606881d723b1318e0c891f4869b31fc904834d079a2f5c03a80c505ca318a904cc7f154e0d341e69208a4271d6c3af856b0ad244fc26d917d05b505160648145038d46c63be91b12201484621a847aa41f1e0c2cb91b6a41b12f433c434d80ea0d346f8520b85ae0b74331828c869b1e141a6520985e22f5a903c7db104548160428c532407078c0b951bd82aa0daa636c0d708f90d366418b1f00ea46f463d834d17ae31b463f92018f1e37c28ffc7170ad931b625283af0aee18fc3bb81ed0b7a21c443a889f112e1cb43a6867293ab1d7c6f8417f82fe06b21a6c34d163e320c8de89d518f5317620089d98d9a052c28f49d598fe0a442bb877703da0ebc4ec89d50f1e0f1462e8c6d0cab1c1c0c183d50aee1ddc0f685a310de21c440690e9113e0e541c981ad035e1cb439590a9011618ac342810d0c86221c84787f710fa09dc18086cb0caa22021a6cb1f190646f41a68c7a98c7307406e8c53810a040a1a6c29100ea0f1462e834d18a62a9c06380850211314e1e28c5d0e0e060c1ea85770eee07b42d183af13b22754880886f10e22034874889f072a0e4c0d6872d225a42a43158685021a47fc44d86ac869b1c1c0c183d50aee1ddc0f685a300ea0ebc24b85bd10de21c440690e9113e0e541c981ad035e1cb489690a9011618ac17c8685006e04346318aa7070e03bc33787a31102051c1a686bf06d2314a8ffc7f710fa0c04365864d1101318e4ec89d501da12c40578c630f56193c3fb887d110247f63658300a3ef12e433c51cb886a472632791caa37b01d48d5c7911be11c4600b831086171c440c9830b0759467e13d82daa1db11442354df1870e0f8a6f7c7c91181341e1588dee98eb37c41588f5480eb01d45bd8c7523922a9a37fc28f058101de0f1817480eb46ac03a8b7b079a2f5c8768b7b018a2f5c88391bc80eb47dc37f8c7b19061ddc58f81ed0aee16f48d58d070f1e01d41018077233e2f5a8fdc063047d47de683878f0dfe31ec84d849918c5476e8d885bca357125c683878f00ea080c37f8c7b19061ddc5bd91ab154e07bc1768bd7079a2c7c2bb91daa35712f468346ff8dfe12e4683518f8b2e173237fcd070f1a01d41018d0716f6467c5eb91ab0dfe463c553519f96f60b848cf51ab878a477c063886d0dfe03641608659051d341e6838c7f16f60f341778bd69a0f47ec63d8b1f03da341c3af877118fe2dec3c28c830aee12942de91f70c7e0ba45eb8c1d00ee0ad416d80dd235547ee3c88d06a3f306142ba87050aa947de1d78871113e1cb43838c5d05de0f145eb51dd906222fa683cb7b18fe341c8ee51f5888615aa8f9c6050562431c8f8d0cf0c8d474e0f691d2a3df) (q (ReplayFast.packedGroup 6 0x2b4a077c18101de280281cc44b033215aa814d02902f205ec0a19076a05301fc0419077234e00aa0bfc4430e0503be4ff80ee8293482442040ef82fe03bc2b78575199647940778575199615bc0bf8775193e1c1c03a81eb193e060c0a44a3982961b348b74149947628dc24b82f305d60bc481b8bad1882301c6468149196203543279028829348f451c83e081df05fc64b84c1193e01d40778149199528e622185b11b2a03a4334827d05720b7424a846f00de188c1fe8415005641e451ac19503d1052617982eb175a310491e8df081df16943838a39146a1dd40f59037191a0bec86d8813101a1f1c45c80ef0e5a19bc0a447cf8f2217320bfc187192e05fc2ba818719961dd40f58075193e060c38384a90f9e32c406a864f2052323481bc2f305d62eb47148c40a05316a41ea82fb0726204c407884503b6221423e814702961afc1ff8cbf1937150429747cfa3d20bac62047038eb61d7c2b5863983be424a0bfc17f030e325a0bfc17f00e917763838705193505fe0c38a351472327c38382eb1882177465885a901aa193c0a48c8d1c520bcc5d641498e0e060c1ea877503d60bec1c98813101a203c3e381db117222140bf81af02921c0c39690a90d96029c05480110c721f3a714c37d07c60d3e3ae875f069d35be6f781ae992f0bac1788c41232e301a596c7c7102517768f48ccb03063654248826d086a1772500c18119aa27fe3c8879f8b221e7a0c3c791030d217e3c887e9892e061e2c885cc8303061c0c08b4114ae27fc8cb82f115f906060c381810fd22b5c42f8a9705ca4844541485f95ae15dc0f68777232e2a0c31f885f1582127c9158871113e1cb43828acd0b0e40da42fd1e909222b3421a870510be477439647e9830e06043f482f114020bac89a8bc49403465c50082f1070e2c9e1798b589403465c2bb910110de20fc17884ab07c61d6c500874d0e0a30040cd91e917e2035423d84350b0e15aa500c577220221c444f886f107e0bc4255877700ea1cac5008c01033647a42c391cb17e12806880887121d221bc42d84ab03da06142aa91d3035a10d40528335067a11ac761898b87fa42323f4c57703da061c0c08075094e48ac438887521d21ed43f4898b18151fa605581b3035e0bb40778127030a2ec407c8ccf00e6161c1c38df11ade05ec7dc84e9066a40e23e1c04b019d061e0c0818683af15dc3e141878eee01d40eb8b4114ae2c9c38381870ade15c459c87e913ff0bac58647e983de12ac593807523d22cb406a864f0fd20dfc59182fb13fe05f486f830f1ede0bcc1ed8df115d927fe1ea85a30726204c4078877110a16fc35f853314011fa68f48b2d0c9e035459383d503de12ac2d1807507c61d743ad89ff16460bec3f4886f0b7e14cc500817d0ad215ac2698435166611ec366921494030f541c98813108a076c23e814702960ffc2978b3293ff0f8c3af875d069e24b61798aec830f12ac0c341d78eee01d42bb81d715ae2ae425287c283af15dc3bb807503ae328c25387c292570f5440687a30726051c17c83688bbb0e5442f88311025075e2bb877700ea12ac3e182f3171a0e1c2bb877700ea12ac3e182eb185e0bcc5c683e30eba1d7c1a78c850aee440443890e903da38a403a889f0e0605fc3bb84ab0f86075c3828c9b0b0e40d20ebc3d70aee4404438889f10de216c4ff8a0109561ddc2d191b12152220431c86cb0d9a177464b8827099a075c64d81850aa5075e2c384d32051060603a81811682295c17582f1161a2bf48f78a5716820bac1798aed092e061c2b88b39070e2c342d981d707c521fe0ef856a8fd3203441f839308f605f421a856a830f1c1c1ea82f315da07bc17882eb125a24ac3bb85a30b7a38a48d8886f10e2220431e8639101a227c381818706fa2c8c17d86cb072221fc3f492430725061e35f8b0d125a24ac1f192450ebe0e4c1c8834f030e09dc59187e90d9621fa0c0c4970eee16cc03a81ed0aee48ac3e18871113e060456b8ab924222a0c31f872d0e0a2b342c391e5a3ca1302908c3c507ba489454b82e9131f0e1c5364181892e07b4915887121d21ddc03a85770f8616cc0c08ca31316302c17680ab05c62ec40d78c45030a333c0eb8df093170f141ee9225188a0b9c1c38bb0830301d42bb8e2905e20bac17981ed092e48ac43890e901de060489a8b59178a0e1c1f182f10eba1d7c1a78be30eb6125c0f6922b10de20fc4c5898f07ae0bc40f6922b10de1ddc2d188810d9a15045fc513585d60bcc1e283dd244a0e1c5b54e298e9a19bc8d8498b85e21d743af834f17c61d6c24b81ed245621bc41f898b131f1c14600819b0b0e48f42b5921117e1262e1eb82f1131e262c2bb81ed245621c444f870321d205fc43a87b510de1ddc2d191b12152220431c86cb0d9a1f3c5fc8e2901f201cc8734e2987ae029c054801102921e8c0be8185226a161c269856883030bcc24b87770aee1f0c5c68387092e1ddc2bb87c305d630bc1798b8d03da48ac43890e901de21d43da85b307c61d743af8181069e14cc642924f248e1c14714524787ae125c3bb85770f860bac61782f3171a27fc50081ed245621c444f870321d203bc0bf886f0b4646c4854866f0c72220436592470f9d493e0d980f9024e01cc0bd524787ae27fc50081ed0b66168c05380a9002205243d181851c53) (ReplayFast.packedGroup 6 0x35de6bb833d1b014c762ed84cea58f023431492c6909f03d445e47f9909e1fe298dc7690ce94c66173820ca62f1c2c2b253158bd60902989c28b0bd208fa988c08d015d4c3e0b481e8a61b06442b6530b811a18a421e530986b20902983c70d0e751e5e3ef8796a60b0d6418853038562229290ad117218d420e36d92148fc30234314908308790bde11582f70fe61f82139c7d9104209c6020860b07f1089e3fb87d0844b09cc13881f5044a089c8b9530182221a2426752e5a5ca084297fc62b0c8d4bf6448888aa5f70ca497cc607007e4be441183f8a5f3043497bc7bf02654af695e88a0a5eb154426752eda5da223432352f38fba08aa978c62b0c854bbe1fc90bf0c854bb641090aea5d74b9410652e980460c32973c05b00f54b9695e87d8a5c70ac410652e18c5622da96fc08d0aa210fa96ed0cf0c854b6e129820ca30f07f48c352d98e3e045296bc5f1051d4b562f886bca5a70c3c18685eb003a090a968c08b015d4b3e31a80a1051d18b6316843ca59b096c87b52cb90ae147a3d3c7a704194b26311806f04854b1e3e887d90faa20943d88889087a02bc2518642a577023495d52c58a424b0e0328414a583023c316843ea57f023405952bd90420fe295dc7d90f6202ca95cc1230d2e0c5295bc8890c8d1ef63d680ae8d5b1a1408687bd06ea04cc8c186aca56b1a4418752b3811602ca958c0f1015d1eb63d687d4a55f025414352a9807a4aa2956c53925571a2408884cca553445c10752a784221ab4952c8910fad1ef618087bd0ff14a8e34286aca543011c94fc60f04394a76031823aa51312cc9445159896e456294dc3d50e0e2202903d207041913862f5841309c14a660ff81fd05b113862708530a52f1e1c33b52358d2a48d294ac6c705f60dcc1a8472d8e0e1cb2949ce611f7a0cf4761506b805645f48354209807a0822948c78d097e1732947c6b50d7644e2946c6c50a721b8a945c4bf25131e342e7528782a605d2942c75d0ed219da55cc5710e0a1ddc0f6922b07822ae2941c09b012211aa940c19b0e2e15a23bfc77f0d6e1be2566c777159949fe06c80db005516562ca927d8f12172a0c5c18d031649060409240a31f1e0c8c7527b83061c1c1c952798eee15c42de52778f1216442e55275879a0f82939c75f20aa0b72938c1ef094e16fa937c6cd02960d52936c38924bd49ae16e920b0ebe41ca910c3c304de4882934c577035d499e25d90e4a4cb203c44252639b8a094c7815261a35e1cba92fc78b07c549766d382531d911d4e43988751156225c37587530ce5496e08e802aa4b3201c43d525789d214c285ec09503fe42f265ac4a519692cae2528499165547460f681850ae647442dd525585560a946f1525385560a946ec52519c0a0a8c765524f9e060a8c71552479f961b84828524585520a84781524395ee300c2b98afe95ef15c42bb8af6998f14ec29a8cbb0ae2331a834d069054a0a8c71252378c7e1cba90ac15d0a61484e3828ab0a4231b14373411d824204740f4520995d22be41778b3aa0b7063c0f443ab831e0eaa1b1d05b06c52a9e1458661154d47be24d8cb0996b126465a51eb8cd203a424951e981c647aa496c14b12592b065608ad3093a32c2560c4a709322b028f2c14b0d9a076c4028352a3bb039411c82dca3b704ec0a1802aa397209c26751b18086033a8d3c4d30a59333e3348cce8c6718cc1464b2d866a0ca41a9413d965a06b2077c13d01dd210e4218874a2a30d9436a8312a26b0bec86d50d985f60e4a4c7c14b131d423608b830c9ee705742974c9f82a614ba593c2f305e22d62566c5bb157346bc395413d827a1e442a490d8931f169c1ea86cd05f60d4c0a2c8070eb104f609e8ad315ae051464b8a8305de263a558c77723b51ed617d8f72828b01d41ee83c715721c1c1e68a830c7e0f8c3bb89051206166c17282ef152e29b47148ab105f6051440688b90e5a15c464f8acc828b2ae448289030b36436c1c98acd02fa051209ec7b5164e04f281bd17d05b92c9e1788b268303060426987630ad1328e1fa83f30acd325e2cd83cd019a05040e6413d827a0f741e68c971945333e07482dc992f0f8c1ee83c7079a15c41788c96993f06440a2c1452425325e2cd8991131a30040c881452426295e1758bc4827b166c03a8a57199e0bc464b9037180e327c64680cd05f607347b9813d0619333e1e68ca385e2301a52bc07505e2295c593c59b02820e1c59381cd05e603345ac4b27879a2c9a52bd10110de20fc40682f1095607bc2d183dd07c60f341e3875d0ebe2fac3838a571802062486d82fb17c60bac49591d91789295e4c689910eb6166c0c88c630ad605149098bf1086a2f1406a92368f6b166c51f8a4119aa1ddc0f781411402423429984a70b7e21bc4388875101a227c3da8a570ae2333c2d6819123da07a405280cd01a2302c07c82ed00e62ec41c3817294af05042cd8ca3070e295c5d84ca3947e290450081410b360f741f18173079a0f1c3ad87611816328c383872d226a333c0c890390ad205148c0834ca26b062414b8394a11b28fc5208a01028205dc1c38bb10b36295e52b83cd05da302a52bc1cd05da03346054a018b3607740a7814d23da05148a8492d8d9a0d4a0c0c4d30ace14b4225907881df06040778b3d1682295c3c88df1125903be0c080ef13fe)))) (q (q (ReplayFast.packedGroup 6 0x33f427e85091ad61a0c43e86151575004617e8d45000a023c68a808d19da022400680010ece208c3df8133002213ec6b5832906760cf468c8d251a160aec1cb912500b317841464011824e324a002c7671046001c698800519fa00fc2d082fd1a8a359c314881b104a10fc01a8d55098e10f41f58011080234ea008c5af0b6245dc2088d0f00b207d40084035800e34c401f876710461efc2d785ad07ea43d42778d190fca35aa002c2fd1a8a359c31480071a621d9c40d8825087e180c1f585a109e213f46aa8d5d098e131428d87bb1a76001401a887d19c2185403290fc8ecf359c0038d31113200fc5958cfd09fa3572003cc891ad6001c6aa868305fa35143b384f90a02330c6b08cfd1072154408791ca8ecf001c6aa8c891ad6359c17e8d450b421d9c3b085ab0ed616b46ae86f51952141c6b087390aa21c7c66985371999330e0038d55191235ac17e8d451ace18a43b387610b5616b427c8d610e72154496f871f08063334676849908c23532654c0071aaa324e2d081e51aba05d428d8b311a75100e31485510871001e6b38c891ad618041f782fd1a8a18a41f585a103ca16bc2d690f509ea346467e81f90d0a043419484ed09ce35840ba88bb1662226c4508d3b104a21f488a8403000e04ca644cc8909e63552644cc8909fe3572644c5a103ca14cc28d8d3b1662142c0ba4b318b5e16c49994b2b9926106c69d47e5821a0ca409947bb8b6216bc2d0851b1a7645dc68781f505fa35141f58c888aff043c19a813285fb16bc2d685b1165634542bf8d5505fa33f427a811909e213dc69884e31ac235ac2f8860708a2025c676803b07f220744448d670f3b0a7c97046f38be2138a17ecd670de633b401b8b2b1a2a022c2d785ad07e615fc6aa90f51a32043414f82fd1a6211646b081a301661e743d742fd8de633b401b85af0b5a0fcc2bf8d5521ea346408685b107ce0bf4228802309c61a3c6b5912b0652101697b882285fb180c1f38b2b1a2a18ac3798ced006e022c2d785ad07e615fc6aa90f51a3204340fb85a10bd217c4271801d22561f9487e881b104634ec3c987bf080a04cc17e887c8de716bc2d683f30afe355487a8d19021a16c404b8d6708ba116c2288d611a621784301803f07f2208c3df812f0266069419287bb1a4915fe5958d150b4216b42d8857f19da025c6b3845d08b611443158d611a6217a42f085f10c062aec5988cfd021e00fc1fc8823103a1efc444812f0266069469291251a160cc414d833d1a3a191c6b586f30e361af2598c5a10b6216b42bf8ced08ae116c04b84510bd22aec6988d4d02da109c67047bba24a342a2bfc3ed165615fc67e8d670f762cc46b08ca91a2932fe1bf83de99530a7c3158761195235ac45b888d104244ac6988df1223932a63b08df123492cc62bf8cfd1ace16845958d150c560fb40fb85af0b62141c27e85091a6235746b586032256146c341881b1a7621f430a840e8f77342c01c8d67056218145958d15011618ac3dd87ab0f661ec4847888f0fb209dc32182e904192cae2d685b115cb028431a84508f7700e42bf8cfd1ace0ac496887bb1a622b9467080f308a63532572c5a102da2cc23ddc3ed011618ac01c82b10c0a44ac40d8823211e1f6c98c82768f731a44189457f9ace00dc087812715ca32a43dd8d3109fe04bc3dc886508b235ac052876d0ec207842d88d61038e1c7c2bf84531a9a19d459547bb806e043c1f687bb225532a659885a095cb068c5728d6096632cc46ae4ae588b211546988d4d15ca106469d4c958036033a649c5af0b6210a4208806519c132263c9805908212e4645586ea9663146c5984b658c1e4442598cd3b15cb16bc2d685b1081e10442f4801b08a12b2602092ea957716bc2d88d5d0a36103c69d4ab382662aae8c186ae8b4316843b083e28b4316843b687610ced16862d585af16ca168465e8ca90b5616bc65e876107160f841e2927518d6330c1d783cf192a2cc43bd81d71989168666e876119120e1c1f083c524ea0ebc1e78aab05e6337464483870ec20f841e29275075e0f3c55582e907160dfc3be829103ce16bc2d685a123be031c0818ced02e205ac6ae8cfd198e00dc6b0845508be359c6a28d31113245949884aab8efa16bc2d88b9116ea2e1c5728ba1093e075a2d0c76d03ce16bc2d085ad0b622aec54f8ac3151e2aac564864f05ba467c363822115664a543848144991316c42d585af194e193c2d68cb70ec216841bf838b07c20f146348c89197e0ebc64986c70ef24996384926522692d962d585af16ca2fd465e82ef070e2e6a5b2c7670ec216bc2d68b6517ee32e46548d4d267a118c6b38d61054a15c46858cc52386444299ecced0556359a5b2c4a50b5e4ce43b681e70b62353499e82ef05ca0e1c1c58a67173e2d9416e91770a7634ec6ae817119c2040c20e84611a614cf63be836f0eda079c2d7838706fe0e2c5a88bdd17f20ba4363853b177e1bac16e88b1114e088443b880106aa4cee0e885bea6730bcc178838716a132a625285af0b621264654533787ea43d299ac33d041d4cce0328410a66318a4977c60325dd4cbe8848ae8a65b0e2c1f1532b83fa07ec1325329a2c21b9a993c7870df94c961c1836aa1ff04343428329026643fc1815323871a0a32990c05d04554c7e15888189aef35dc19383291ae9) (ReplayFast.packedGroup 6 0xe049b382172226004c00b804717224eca9e2d3a11b8d4f0e71680f11b8d4e9e3b2875f274d4eae3af83e3263e0e1c9d553c18eda0c441878399023607a29dfd04b1d060ca47c853bd83da4e2a9ddc09505ad4ed6200851ea757183c2f19367042e444c0098017008e4eac9da8b9127764ebe1bf93aea777371c6bd86a306524de46d193b987920c4a9dbc6a323864de29dad3ab0bc62e449d8838127670c449d78da31b8e0ca46bd53b1964e2a0a9d7c5e30bbe090418893ad01e2296c127937b1c8e0ca478753ad9c5a37341948df8a7572d2417482f3176e435453953a983aa06a29d3c6a3273230329d2c7650ebe1dcc3bd8c0d273230129d1d08f10f14e863b2875f0d46470c6064b9197224e7e0f18102a73b037c335539ba1ca19ac06f8106a733164c39c53978a8e13029cac75f07c54e4e2e084c0a3371c248cd5391976e0bac53940ef81de303a9c7c023019d4e3606f8102a71714ec9c4c0070b7d4e1e117927aa70b1ec4988538385e6292a5c8c5e10bbe4dd408191df01ba19aa05ac6c70dd502c643986c71721000605a800101614e062508beea6ff109c7ef537da2c216fa9bdcf2b049e371a9bccb5b05e62a1244ac6c70ce61bac4558894a6ef037416b537583be040a9b9c11b06214dc60328412a6df1a140868302a6db19a499f536b896219aa9b4c485267d432e24290caa6bf17842ef935ea6cf014410b5365826a00340594cbb86b232ec984536386fe231a9b0c8a70dcd4d7e168823f26ab006c1455353813a0a2a98fc75f07c11e9e01987a6a42b00e490a52778a8e49da356c3350d5941ae94c906aa3cb169c8f2509d853e4272184c5f706111aa630086a8a42715c4909436380d60d8a927d255249d48de3ba9236a4d307b493441d7876a075a972d35526a54ade97292b683c3047c0f051cb83da472a6b0c5731ac14b8e01c92e29a2b00f468a41f383e64c7a9aec03b07f14d1e3018114a4e7039493951c38b32470a8e0c49b23814c9614f9346a6331e3c1f1415982b24c6293dc151264948ae1dd927aa25707b49154c638b1e318a1f3c3e7225521e60fb8878903307cc40c45958a8e16528acc0df22b14d6e0fe81ff26b33d341648f1ea6af077c082535585ce0b8c499535391b20b8446e53518c22449287ac60b21e9497692e82511b194d1e045862b04ed3dce36d8f728b17162c9a3534f8d8e0d4a9a6c09501220b6a9a5c5bd108611f29a3c4d3268d4d2681190430aa240fa9a3c1910ad14d1619883351b214d0e0368410995f07740e344e1803a055c2704abf957e4d0c24e84a9195d4d0e55f8abd09362b429a0c62f08a12afe25384a509322afa99fc61b08254cf63b485af02b614bc98ec06903d14c6611a836a84af095c92e52f7a5ee395c18f8e3ea5ef0cdc1908eb4a5c34b8495b8db0a5c34b9497052f59dde108477252e1a5c23ffa972c42725c93e1680f8419207939e673c8325067a3e3273cce7f064e3952729ce53064e0c9473c4e539ca60cf47c252eba5d63e6c19e8e58a5d70c9c1928e8aa5cb107480a52e188423fe295bcdbb083236d2952c41d1e351e9e12587a700f549e68a49053048107860f091e1a46a0c4a8efc5b101be07a28e5c5730b75351629b8d44a33f21944255183879e440a8bbc6610bf943f63c885ca8f774c2c31484730f76190a87ac04125c928d604a828c8b5b22d492085ad1469428e3c5932c9ad712c48f04d67a0ee05ca6b0c1851a9935760f681ac9aab07bc25092789a9b07b40d74d458ef6484269dc10f25e934c61bf81769a4b1a3c2714d1d8d224c1268cc6910d793456198820e9a1f183c026825b0439342e3bd91d099fb09740434ced8aa24c7496f4ce1801604ba597c575165d33768518c8899a3126463c412d8fb244540964cc5837e1f0a661cbab09322e5265dc01d062132a612d911c99274a941074c89807a04ca12fc25f22952d0e04a828a84530b1c1144b2b86b20c3a55dc31107591f963f28b428d531c7c3544aab848a447244ec8230f664b423f2ccd10ae6335a3ddc66d09811e6e29a8cba8ed7154498047678d22191e08b83128c2b09848ea45a18c1e131e023907c898b0a7c959916511310bf63418aab215500d63cd88372615003e354862b256e2272003d1610dd5001617e8d451ace18a40038d31000a35840078d550aa2131c01a8d6b0d06133c0068003087e07964198898806b003c6aa80051ac20bf46a28551000e34c46b384c72602346401a8cfd20ca07942628d0a898f18a44258827106e207c21f80011131079601a8cfd234a001c69881e50b5e1dac2d8932522ee097469d841d19c1131601a8cfd000e34c40028d61001e355417e8d450aa2359c30186290082226440d881d104a211c444843f2602023c68c8d150d22045c18983971a4a1c941578646806b001c69880051ac2003c6aa82fd1a8a15446b38629007e043c44c881b1046209442387bf25be10fc98084cf025e04cc676808f1a321a0434181a51a2a35ac69282b9072e2d941878d0b06fe0cc468e400f800a35846b380071a6216bc2d683f521ea34640078cfd007e043444c88230f7e04bc09981a3034a0ca41928ced1a4a35ac685801185762d92007c0071a6213ac5958d5c800b00146aa84f1006a33f2002c2fd1a8a001400787671036359c0038d310c0618a41f585a10022)) (q (ReplayFast.packedGroup 6 0x1d645a888150b1644d45a945439dae4c7c7ae85e10a862de47468b569ebb1db40df8f9c8a873b5c3b685431eba3e763e1816101c2024c0f44f5da8324c7c2f093e31d1b0a941498e5b9cb60cf41928f5d27ba3e7272dce8d1c960c9c51a83971cb54f8e1bf82031dae4c7c2a1838b276219a4a0d8a5b270650641d7836f014a178c5a5942726f250945aa93e3030d509e3b2875f07921ce418784631cf150960f594230aee44ac19291d310e60754401934ea84715dc89590eb0365150ea0c931f0bc20f1c0df8a350a860a941498e4b067a3d722a1d31f037e0f1c1e8941906de3b5c334864b169e506c9bc8b4d0b521dd4383854327620dfca10c6a30eea2d345a586c72536507e45386e48a872d341b785e30ebe192c1c0830f169639e44c78b510982150ca02541d97aa0bb4552541b94b6128c5a7541996920bc452f5383a8320bbc9c1541994920bc456d4ed7a7da3b5c5ab8a8105ce2f0a0ebc77703ad505e20980e505ad4db69fb806f26d9505614b8e98a82709347495091a78a4242a08cc4505c62b5aa07ca6d05e22ec2a06ce0705563f3a244c4892729502e5358a65273b127c5345067a0ce3eea6f2c06b048137566ea8de49dcf17842ef9107273a0412758c3291c6138ee7738e3b06523ac2a04cc4705c62b62a03c09327ad501626084630b9512264ea8488a7fb28d41e386489b1343241b644899b1212249b593fd280a0404927540589124ff46c493ed0cd205c4a0253eda7da0bc417282ef14b95016260859121f94ff698f848927fa17842ef93cf0cd6037c08280430bca1d943af816500fa477c0dd80930056064c8e183d2a7fb4c7c244936b1b0e36242f093ed0cd24ff455f940182e243ea9fed3fb28024fe404a83c723614fe677882ab1bbd4dae13091209d4f135c0154c7f8b1a1ce2244c48926d6362463f85e10bbe4fe433580df27ea2d0c6294c7f89124dac6c485e118fe3a9c5c84c7f98fe12249b58d89263e435487285df280a4cf42308d8498ff12249b58d890bc22e44753931f1b124dac244939b172203f43b6940518fd4fde037823e86bf01ac1af4ea796864fd263fd3c5261d122698f8d8926d627542448ea718fe43f49fb93fc98ff3a9c24493fd18fe4fb29fed0fb27da19a455f8eeea7ef4fb42ef940508be4cf46c253559df60a5c75044898912361a753cea704ce4fdc13385e10bbe0df49fa935504853a9e75393ed280a4f1478182970eda05a40f482d31d493a9e9fe84898bc2177c3b6940706fa099c9fb866b048612247818013003601ac92a93d703d1379675382951bc9501e17782f10bc23c0c14b863f24aa3a9453783c9146950169af93f4a8072ec45bc86a31765500677893fb055628d46ef53bb81c24eea6bfc2971afd4ff64ea93fc9bab0aac14b8dd4a7ff35dc6c853fd9b0e4fb43348eef157e1f3c27d84f90c254fee77882971d394fe613393f785a24fd678182971d494ca635193290b7d4fce3518ab8a6d727fc9b553c583be4f1416b53f18a9243f29f7c19b03220f4a9f6d3ed14d60b8454a53ed85c60bb45b453eb954a0b8c60d53d180da149420a47ff8ffe1d629e6c39906254dae9e68d890ebe37c49e8533da67a4dac87953d18c22177c10b911300262e449f58a6b05c24f4454a53eb85c60bb45b493d18cd2130420992e0a1e719a43b6841721e6006c9e853e5a7ca39f29e6cd8913aa4f329f4c2fb269d4e663b2875f27314cf6334933ca6d719a43b68525267e006c072936aa7cf12d49cd53e58ce23a229e6c2ef05ca0bc410b80132226183c30885df0eca1d7c5c88a5d14be19a420992e109824f3453693e5273229ba9f2c63f0d4641429e6d277098136269ca875f1be236229d5c98f17ed432e3b986a30dcd36266c4931f27564f345ab87650eda1d7c865837f17c2231c9e78e9304462f0a9e7c0dd26c64f3a865c38b18162d5c54082e7178619a45f7816502e23be43b4849d0a723bbc5fb90cb0a5d4f366c493ab263e1d7c6f893e527362e449e68d8ca7cb2d5c9f28a80992b004c64a53e580f236329f1c4610c254f862308106a7bf3bcc18e8eb28fc31a8c3f04d899b124e529eec39714694f6e53f82f316a94f661948e8ea7af06ec0674ed79dae0ba41798a70a7a72d241748bb6a7a301b49b5d20b21820b5a99ed33f081e006c072933d24160e7416b5339a0fe08aa6c4c3872756361c98f85e10bbe1da46c490cb267203fc9b1936b279f1db49bb816503d202749e753638eca1db43af9362a79f4f449bb5339a14605940b893b11df214bc29c933914f536269d58d87263e36346c48b91279b4f342308edc86bf0d7c12053cd81fa17842ef876d083a10a47728ef9090a4f4c207866b26ee14948608a349b1336342ef837f1b1219a411e8e93049e3b5e52d82eb168d36266c685df279a36241fd8edc9b1310742148ee5279e3be26c3cf030ce23bba6c2cd891dae361420d8d869daf108c2148ed6a7ab05c40b2852ea7a712140378412a7a30e7490553cf8a8a103a9e6cabf09823bba9e5d21d108136266c48ed9083a3b8a9e4c85310554ebe9d78b4ea43348642df539b8bc2177c9cd48958ef222529e3c82f115d4f161ce809d24154ece1ce828ca75f10045a853ab8ebe4eac1f183870c1e2f549d98c0b26ce085c8898013002e011c5c893af27894ece30785e30712) (q (ReplayFast.packedGroup 6 0x3bc60283e104a230343bb81cf06a20f4c2f085df0cd61d7c1f185e5017212c49cd81650a850d463f88c0501de12240d88251181a1ddc0e78afb04a6091c57b8350839f1d7c1f085e50bc2177c3259073016e02fc0dd8be917aa073c383866b23be055483c93ab17c135de1018d771afa0c946d247f18ebe1fc46cbc7652385300e7178d7a964f428c57e47f18bbe122407781b105d2091c2f087f10cd62f04258939b23f6129478f47f1891203bc0d880c50ebe0f841d78253048e02943b287f115ee4e6c24b846308ae0d443f98c0918061df40f68573238a358257bc75f07c24f3c1f149db805641dc4ed43518ebe0f841e987652736118c22b83510fe62ff42ba8dc08fe74fbc2b547f1891203bc0d880c50ebe0f841e983e304a6091c9048aff279e0d463af83e30bbe1d949cd846308ae0d4479b856b15ee365a1a8c19b15ee37020e7c75f07c6037479b926a836742d421f41b18ebe0f8c05280ef0912031456d835116aa06c49078b5a83632d243af8b5701da17842ff85df036208343ea87f305ea0b1c33593e7096a50020d8d1bf07c20ebc1b7803d07162d643f881b1039e06ca3f8c6a30eea1f143e388ab117e44f43e9c74b0dc90d460778489018a1d7c3b291c3014a2b6c3af83e1075e2d5c07685e50bc217fc2ef83d316b60d4433580df096202e4060810720ee150e8ef819324810d460f682c70cd20bd45a787f1093e1f4ca118145807a0832077c4890a8603bc1238145054a37d4151935f1bd505163af83e306a22a0476b866917de03bc12382510ebe051457d941d07c20ebc6fd8c0521460dfc6058be11d1a1b1c59386e90dca14cc3b990fd0b2e3032593c0d50c961da445888a7164e211440080f506aa49bc23e814717ee0ffc2a2852e9d1b1a6c9d34dfb83d61284851837f18162f843bd8dcf8d8e4e2a0a2ced70cd22fbc2d482470ebe192c839910517d23034a0e83d50e0e428c1bf8c0b17c21dcc0a2435181de3b5c334875f1b9e0f8c9c182ef05e629e4129824704a2178c3af8a731d1a1a6c851837f276229d46fd83e10ef21b1c1e483af0dca4de4458835110ee29fc24f912a9d1b0bcc177824714f229cc9c182510ebe428c1bf93b114ea0f843bc86c7075e496453f83511d1a1b921a8c8b1114e1f1c400926f06a20d5453d832503a207542a281ad0ade43f292cc6c70ef21d943af81ed093e46849bc83c90e7229dc2b7929524b216f28d0c6a3225645843724e8d8d464e649bc4dcf81de0bbc76b866905e629e42d482470ebe192c839910514ee4de41f18a730e0e1dd46e74e2f864a368a6fdca7314ee1d943b6875f14ea0c3c17d8f0f118e368a6e7c3d521460dfc9d88a75028b1b1c0a2929481df080c077924f16ad03be101924f1b9e03bc76b8669169e506c7ce93830c964e8430686bb14b6035434d937922562ae44378b53107e161c8e74dcf81de183476b85e30bc21d7c1f090731f3a38bc5ab82a51bea0a8c146913f00460c4c6fd83251b9e07042374e2f8cd2080c927875f07c60dbc1f083af220a41cc3b2864b169e2d349bc85a907aa1c1c3ba90a306fe3a345ac40ef8ebe0f8c98f8f9d1c5e03bc5ab4e2f854a37d415191a1072e38bc1938dfa81df03bc9c18ed70cd2506c9b19379274b1d943af91c2a6c7428c5ac8a5b1f3a1a8c9b18e8b02d64f0a9b1c5ff007a08343ec882126c64e864ff8b54a6c717fc2bb8ab916a60fe42c383fb200d03be98f83c71f3a46845ab8ed70cd24c7c1e38f9d23422d3c2d483d1075e0dbc325937921460dfca1080eea343178c2f082a51bea0a8c1468e2f00460c9c1898dfa9f3b50645bc45438ebe150c1f14729867a43d22a1c489014a3b5c1b7931f075e3d742a182470e521a6c7ce941d040a468457d90a306fe302c5f086c7164e1b9437487730ef614cc6068c050e6e43f28d0c5e30bbe0f1c0dd8f371c8e0c94787837f061d3e7634d8253048e0ebc1b780a505de0bcc53991a12706428c1bf93b114ea1de47ce51a194e618347ae85e50bc2177c1e381bb038628d479b82d71c8e366407280e1064a010c0b8802b1e1e048c2874f378eca1db43af876906be0b52394c54304a6091c98f83af06de0294394941d040a3cdc57d838b18164e949d0837f17c23e763638b270dc93cde1d7876d07a206ec1c580ef274246846e347298a86094c123931f075e0dbc05287650ebe0bbc1798a730e524e0c1c593b10ef20dfc53a86c7164e4edc3724b279162229c3e3880106a20d5419281d127511ca653983d126f20e2c9d886a31b8e4d8c79545439dae4c7c7ae83af0cd2178c2f08543164e2de45ab8b9514d60a94149872915d60e2c1bf8b811f3a0f2451a8b8b061e0bec79b4f9d97621a6c5d9877313fe2eac250857724c244aa394c69b075e17841e883c7176628d45c58e4b0e0e0e2c1928391176220343b988b90e512c9e2a1869b1dae4c7c7ae83af0cd21784a0c8b27054a0a4c1788a651f3a1aec9c182f10d3629bc4ff8a69093e48de2bb912b235e48da7cec3af07a20f1c5378a3514c61dd47258707064a1ca48388390964f150c76b931f075e0dbc334875f1f3a4e0c1c5837f16961aec52d8b27283650640529379284a2d540c3854928093e763348b4f0b52296ca0c83af06de1d9432583d1078e4de45a6877507aa1c1c35c8b2706fe3a365a586c7131e) (ReplayFast.packedGroup 6 0x12fe35185e10bc603bc32f865d0ebe0f8c1bf898f161e12f417682e1040a16041f083af06de48041e987f325224a2c25f856f0a6605c427d810922263aa23f9c6a30ee61d7c1f083af07c60dfc1b787650c9630cc61285a907ae1b1c37288a7115222043fe8705067e30ec17c93ef075a2d0c1458099116a059408145818ebe0f841f1836f0eca192c9e08a9315322a2454687730d460f5c36385a90dca229c94d888115161c1454893ef075a0a2c05085810fe52d8e948928b097e464a587c4bd01de263c5878c9b16c530d6458840102964b2a5b1c2e3240247dc5344b0f8cbe48048fb8b66931f03bc32f9201214612f44c7920d1e19263e2d184bd0ebe0f8c1bf836f01de197432f864b0ef6263c1708b0f182a304460f853b09321b1c05a938b114e07b494d8b0120e6304a587c4bd131e0b843bd85b30ebe0f8c1bf836f01de197432f8b0f20e62d8c61a8c29186214ec8d0c6c7016a0bec9c588a703a2373e400934e96c71d7c5879073131e12f417082ed07c60dfc1b780ef0cbe192c3518c9b0ef6168c5448a8b0a761b1c9b04b0f897a263c170877b0b661d7c1f1837f06de03bc32e865f16c630d46148dcf161d2d8e25e898f05c20bb43af83e306fe0dbc077865d0cbe2d8c64dd20d01dd2d8e3bd8a89151a5114526498f897a03bc900865f131e4834a144a7b82a6326a4c7c0ef24021d7c1f1836f06fe12f44c782e3241a1dec2d1865d0cbe1d7c325942714ca298429d84990d461b1c37388b1114e21dc94d912b14f5263e3bd85a30cba197c3af864b16c62d745af8b6d0a76126436386a30dce22c44538877253644ac4c74f0d9e1a0bb41708a969e1b2dac1718a6c94f729248398a62931f2b748398b608fe3152494544bd81de197c90084bd13fe2d549069420897b1d7c3b291c30979162e0a98541234d12f607784bd01de483432580ef0cbe197490090a30ebe0f8c1b7837f07f61fc42d185df047a0f841d785e3283650749e0940f0ef6162ca25941920e6166ca2682e714ea29dc11182fb1e19162ea0785b30eca1d7c32585770ae250648398bbd05ce29d453e8a770b161c1c4c78a7a977b1d9432594250b162d4a3f8c5b3177a2f145dc8bb7178e1dec363943f0a7602d49c591a1116207bc57887f1018a29c2a26cb4b169a1b1c383929b117244f2a25c0ef0cbe1d7c1f19201283a428ca0d877b07c20ebc1b7912b10e2227c89e874b2341512636393bd8ef64ef2a23d4430b6d5066a0c8adaa88b126436391a094f3126453c544390e621c4455889f0dce1d2c89e540fa81e2d6aa20c099051550ee9aa8b4320d150e6152943aa6ab50e49aa543f977a12645e04c35986a1264621532181ae05260a581489d533aa4990543d8e0a06143958def03593aa61528ea8a8773d3c1498ef0a6431dcc99086ec9e0f1c1c1c84bd797ae1cb2754cf07052e2d0c754414988021b340a4543985260a947aa543796860a2c04c8102a54b4a9478c5435848e36627c2cf852015373e0f68dcea86712645a754319dde091c78f519da3f646726fac24f04a63a4a6cec2931b3937566fa8dd4a6434c843975361a5364d82a17cc2505f630aaa16c77b0b7d4f0618893c12857008c00e80ea86db05741b65429a8520bb41708a86a853297c1718b5ca84f2db41718a6ea84b2d6c5a68b4b16aa2d443838777131d508653f82e7178150765398b4905ce2edaa0dcb5915060b9c5e2541994960b9c578540f950a0b9c5e352618ef61a8c9305237877a48da930c57722560f0493053ff894a14ec44a53bba776482a91bc6a3246d4f769ee8aeaa4cb0f5c932516da2da16f29e7c4ab279d4f9e17282f1150d4f8e1178264a7bb2bec1768a54a7a72b441768c04a79f127c53c53cda7620bbca0753c797620b8462253c3a1d616ea9d3c77b1761394e9758e53274e3c1273cce791de638f41948eb2a76f4f4c17782e516b935de6bb93fea7572ec41768ad6a67b4db499e4e99a83a3e726f6ce991bb20a4c6f64e9985460a5474c53a980ca123a9d3c329067a3ae29d2c2e505e22a5a9d0c4191db94e6e17282f115114e669cc82f105d62f029ccca9305ca29fa9bccd8d064e368a0a4c14908f94d8e76e82531b61471e0f683b7238d4d7e77782531b75147e362851ea643227c45452f38efa16fa729d2eb1c8138ee7298e3aa5cf3d141498edca52b15242c985caa26f44dc6df5259a78a07a2907c0c102a9482608f81e8a39f4f1c21951c5a6b219c479482c91eb103be2f380eea0ff0b245c8907f10f146fe30c84068f4f016c3d350b7860a0f4a85ac15d06d542462528a7e9c2b107470a507b884e371279bc041041d3b9e97987d09d1b03c497340ef93aa03ba717c76d0ebe004c00d806700d6033c85b83e09bd7129c3bd8dea9bf73714804841d203937ae0f7853b0b7e03e683d80f89723186499041b188464052077c0ef03622e426bec80106a92e4677384b117221d7c1f083e30bc2177c9e7866a8fe321dc42285b70b7e15bc0e991ce8b9b3a0c1928f908a87047c9e644898b3647b21a8c49f16a9073e0c581e8836303bc24481b105260a942f081cf16863d620e7c0dd018202e43af83e10bca1db4848935f1eb106c60778489040617842ef81b106a2073c33543518ebe12d42e690fb09f6119430941cf89762bdc9cd41b1a74a1fc424481b10ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x263c08180c101724cf472d8e9924a94cf6058876d0ebe254492ac3e120ee49540f44e5b81ba1d7c07789d5043202c472d880b07c249569e282d12761396e06e8103131e198c3af80ef13aa086405882ef0eda0f8c1f092550a6e4ec413682d1051a4f141e4867f03d205a483b85f70d7a3be449d82a51cb54956058876d129241dc9d893b303d122564ea80b105de0b943af864b16d62d9c25283e306fe14ec1b78b5f112a0a5c152925523863a926c2c631051524b617d892c918f27549068d8515ee275405893d5278e1d7c1f1817106fe02c40778081043601f429d88c7267a1984a1d533d8c961da499f8c9f27b5361690693c301ba041c0818461018202e46c2866713aa1d7c99e83e09b0b03bc4ea821901624ec4168898f01ba1db43af83e307c24f140f4816920ee36144aa820513a54f0e05889d501de08649e185e927994f6e5b48b95173a05245c053c393aa03bc10c93c2a7ab2eac1708c3ea78702c49e18661279b50dc9d853c38cd618c49d84b9f975a14d45cf53c1a6e24f529dbc09d03d14ec69fa8293054a3d629d5d1490485463e24b918ea51714dc0a5928aa74714ec5dd535387ea0fbc28649819302144a979c5870ac9488634d86e8a38f15dc91092f310260aac3e391c6a5e70f0c9109071a0e21cb28cdc5a32336472a6f7c7050aea06146f751938d461dec8c9528b8ae606148434e438b0e4a02718ce31052e390a929c577278649a2144c631051149461028ee4871f07b40c192f3219a0e3a84ac04d0c913e7692992509c970a941498e4a9d332904177895c9beb15bc28a4bf191b60bc44aa4bdd9f3a0bbc74c4bdba7064f7223dd3cd275502c685180b083a712642008bdb0b7d02c623d876901de26340588c0b132245a43768bf90cba2fc432d81d3178a1d7c1f18df106fe2d645f1823d0446103c2008f1a97b7210c6364bbf894e29e200fc01f0825052606b8499029111ee4ff80ef0ed2425432c865b177e14ec23d86ed0fe92efe84a865b0cba19643af8df101de0f8c10c837f03a6192c3b48bbf118e2d2c499893517ba17f43768b50977f074c3af8df107c60dfc84a865b047a197407782190c9615040b8840f17b62efc8db8bdd96aa2d1c5a7943326412efe5a88bbf1bea088c6cc4bdb97b62d2c5ee84011bea36d28dbcdf5286a363284ac0b1180a1dec29d81d301622f0c3af8df116ae0f8c1bf8be1044603bc10c836f118e15045fb926f212a02d2131c1fd03f6098a8bbc5eb0be219aa6f7c1ad1bde44f2786c3a726a60ea2754c1970515365e0f181069937078c0824bef90260e4a5dec4d50a592eee3b991b68dcf48bc13540b199361d7c5f7875f1be2074c3af83e30716365c754853b03a61d7c1f1838b1b2e0dfc94586c707c202c49db91051e1a1a8c75484a50b461de483983af06de192c2c086e70ae2229c5de929b177502c63af8df103a61d7c1f1838b06de365c754917706fe4a2c252853b03da1de42df8779016146de0f691b697770ba45dd53618d6a1ce2965c4b102094a4626c84430ac94a2e5dc82e91695498e2cd81cca4bb07f41008366a38718c45a151b7878215dc3519193a88616ea8bbcadb05d22bc2786cb5b05d22f1a09ed22b0776060c09e4ea996aa373e1748bc09b6f0df41f14d97978a0ba45ac4c9b8cda074c3af8df11dad30d6332917698670bac5dd4c178976041a376c5410dd92fd654685fc97df16448db415b8a5a14a40ad8412951b0fd41f88528930308041fa86970bf9074e4ea81d28fff26344c885fc8feb25fc4c085fc86ab0cec77e42f586523ad20e9c9ff01de1d7c1f1821906fe0dbc851865f0cd2192c17a8bef16ae302c5f08c050d8e14ec3bd84992716231c0e9854102922fda17ac6690cbe03bc33390a30ebe0f8c1f0933d04321ffc076837f06de0b1c325876905ea0d5464f88c70fdf11ec603853517f111ee29d853917e90d5606e875f07c20f8c163876d02e205a487290d503d2115c23093c5182e36c493182d11b1a36dc02088991b364e8c40d42f596aa2d3c17a8b4916b22d2ca19853b0ef64ffc3f787f50d8e02d43ee888f271622c41aa81d3108a1a8c352811508f51ffe3fe8abf0ffe130429d902f202a05c42a08a8c982f094c5b1cee5083a3b72587ce47048e3902548c49d01aa0522546d35f275d231e46382531df1263e0ff81fd26ed231e3b2876d0ebe36fc46387478e8e3be2454d0790a5d1d1e1238f248ddb135489346e98dda1d1c37447ffa7b630123fed3b11815095e12b925c8ff750e49fd47f38322071a3f8c15102f213f40b946e581d607a22c0c6a30ef6511a25fc58d0ad50d563bd86c70dce22c44538877108a20042df81d303a211f45c88354867f0bec363833f097e1fec0ea8dce897f0cfc3fd87fd101a22a41c987450dc903be3af8d9701dd12f60f68499271503be25e80ef0cbe4804851898f097e3c342c082e10fe22eb22c0c7f1188112fe4c784bd0ebe0f8c1bf836f01de480432e865f161e0b8425f9429182a304460f8c190d8e1dcc94585330a8a02d461a8c16897f03bc32f898f097a2c3c17682e10ebe0f8c1bf865d0bc617842c084bf0fe2310a25fc5e10bc603bc32f865d0ebe0f8c1bf898f161e12f417682e1040a16041f083af06de192c25f907316c61a8c3b9942f185630cc612833f07aa1c1c2d486c70ffd) (ReplayFast.packedGroup 6 0x52fe2d285a7021e132aa5ec43b2977209443154b9823200aa180c689060152de03e8178a96b1df42de5053a3aa177c8fd4cfd808e018c67e4eaf80de3aba728d053048538e671c833d064e39425b1cb631b1952be0b78e529d5f188c20946338dae14ba1cfc39f0c6538e671c83291d5d425e32f9097295e0b62a59d4b3097243ea91ad235061d4a9e30492a6a96752cc32f878f0b8219eaa59c4b90f9d52c616d80e5048152be070828ca95b12e433e468b8d1a1a2c3b752918e1e4a423bfc54b0efd0e161c29142a9574c4484f930a8a8f151c2c9c59321f93ac63be8eb0889f113c24a4eb183de12ac2df4e979d623a5a2bed0af10ca15f2a54c40f24aa529e30f876ea94b1e4493a54a384c24472a50c5df043944a689481c6a93f492416e866924a915363c4854d0b95063609f813922fa07a40c69216a93b4a64015917d00c60b72a4dc24704a23c4a16fc1fd05bd349628b8d250a1d52661f983ef08dd083e0a88172825b00f4096820ea92f0fcc1f78466a91b5234246401f8bde007aa4ac5eb1b1d524e1ac8124a923021c02f806509250a7614e8ed2a91f29cc5ea82f316912a463278a90a91b10540349092a917019404354898b321d026c4c15d1ee6429c9fb8d88a90f1d943ad8676826f182c08792a8826304dc0018130a90b094c97154839992335c2ba8b3aa9032ebc2ba8ae8a8ff3eec7d584191f5d0d8e08d8362a8b7182ca2d4bbd8da62ef2636c65718d9138636984e0a5c7181497146ed8da61bb285ac6db21694fde31193f68303328c0c049d780fa275a356c03f0d594db630e936ca8fb3be41248f249de31dec2dd4e9d849a3c9270fc1010cf10a7e14f8e9d1c3e0a64778547b82020b12a3ccfff08364052a3bc09d0746047c0ce547580ca4cfaa39c16503d112d625a85cea8e3106c2129014a8df10647eb546d80c6515a7aac1dd0ad12196432881c9e9f027c2b1819c86a30d445ab4c7598ea3d5274ec29f1e9d377e30e823c9a0f2e7c89b429f853e0a6c683429f9bbe0a7c74e4c7598ea3a8414f8de086a30d445a74f559eaa389414c8efaa8d74e7c0bc466b8c3612143355469a67a3faaa33d39f02e9519620e901e8c5b023c316517380ba45caa31c1ff03f60afaa30c6071e09517e6d382491b3151761258f12a8b7180c78154598c0a182c80454578c3a08faa2ac29b1149514e34286aea8a32244a27c6830d5d51366d58ed304963c52a25cd9716f6041c8ef8d8e973f2e7c29c853b173551264a784a512a5511e73984271af5483e6cd920f1e994dfe6d5937f1fa531d614d8c74a3e341dc0bc4ddd856247c26edcddb083a37729fcd3f9054a387c15193f8a88b382c1588ed2a8871da430d815b24a935760c285731ab950fe20e8e12a41f109c7a241a98f8e06a28a3c0b9241d3aa68b58ea9228d50ee063846aa3df046434c50cda256433463d4cb5996a47bc66a42f78c320bda9a7cda901e2381a5fac6ed0a822fd2994c77b265135163bd853726fa351299dc1dd03c6028c83b43938eda18c4147933b013207a20ead34f03aa0e4a8d7d1af227950e617d8885101e48aaa1bd0c9210550d696782c0a0e341c463d4ca187823282a19c67120a150be19b8e7ea31b09ac132807f04852bde3b68af7231a090aa14c3cf0b32442a07cc0f90b794e2660c82eb18f11ce63bd86c50a6e4e222c2c5850e71509e440871d0dc546fe02e91bea6971ddc9a55425879e442aa11c1ef0ef6129c9c544bd8ef612f2a10c4992891308e3638c22a83b161c2718512a837046428653618eca1d7c9b0541985d630ea17bc05d05ed2f5e2bb8bd6a4131db408d9208a81f3a1c77f83251f29501606f84b502094ffe130825d06d54cee04e933aa433486421853fb8bde17d433553dd9f1a0c7c7794f6f9d9e3dbc1938fe2a443488472953db9b7619c46e253d58d220c429e6c0df091d4f1e06d807095ef01ac57b53c389ae14b29dad02f1b7e108480c53aba05e19c482445cd8b9a3be299ecfd3085236aa99dc631051d499e0618102a4b3008c18952558c36103a7b5c3211ed546ee7d28e5f06523d7a879c7650ebe1ad439d430982b20c22454ca8d115126063488980a1df085430950c183fe07ec1604e2f9c5e430451d4e2f8a7638ba599c5351665430629a8a229c5f14e450e4d8583da508a627c6c5189d3136627840118992bde3b2876d0ebe4eaa420cdc120361074802483f8d22446a23ec40108fa210441f885510de4cec9da48958eda1d7c4ea889515ee361433383e107c60dfc0b2825f1d324f148c08e2f0086021a717c75f016238bc1f14f5d812602440f44e2fa6d6375257bc89513aa1d7c6c286690cbe199c33183e107c60dfc57b8f5d1c5e43040ba928703c643cc16b93fd009e501497050c193aa03bc3af8d8507c608641f081691d324302717ce2f048143069d880b095ef275457b4e998eda0b44169925885131db414494412181396e009801501d52996534849914c9367608f83990619363e03484129b0b275444a8af701624fb432c8b4301de08649d84af7816203bc10c924e912b2bdc44a875f07c605c48dd4c1782e244ca57bc89524ce27540778af721de305c05880d91b0a4ec257bc4bb0211231e6ce8d8e912b03bc4ea88c71cb6020410d8af71129396e07789d5118e19b405882ef0eda1d7c10c889501ba)) (q (ReplayFast.packedGroup 6 0xce419e8e4e9cbb397419283371eed3976737831f1cb90e163688384a5e71b1429c86ea8e5f0f04351872ea517060c1dd81ae8b871e2c2e15257a86e42e242ec1ed0ae652d442e85528dff005402180470dfd448e89186bca4730b249924405807e10122d7c5af2471390e1e792328f8f31ec0c190cd1026125c3e38105014a49a23c6c4d31c851b2e3c694ac8d9320342bb8707030631ec1dd929b0e5a42a493486c90d9642721c8c26d072106560ca84db0acd47fe1e983e0a3430114a5c47278a761df425291a08d431a8431e87268aab16f442e8554a2e712bc33e51658ef64a2a88bc4a12255442e386910aa1370f3c8a24f7fa2264352773c3b503a90e063c583809ceb0a1c04c93b695871814561430182220c02113c111044e0c026bec2031c723dfc1928e749adf45940004cbd8c06181c82847ad8ce24312056c03904221eb40564ac380720ac456141cfa0ee073a16fc1ff05bd071658f81c48f2f45a433b422b8f2e08aa059c037034202ca649d3850fb12cee32b9320959b14ec3bd8375044602d49c588a703a235f2513c1f522e51fa63048c93289d133e0878683099d174e3f485d30ba221fe99c82768fd308343f487d10bae423c13b47e99dce08320eac37305f61b1c38387730d460754a0f46b3870e05da31cc78f0ced0756400880d03a914be9fb80e91d5d10362bb81ed1599102e35c86b30bf90d36333876e82b70d342a4815a869b0d342978505092e17240ad4181833210320bfc0432991056e2d385a30b5205fc653815b0a8214ba0adc5a302fe16a42058a0f141a169c65385a5195a0d3427f850509a60ff40ad81810dae07748d3457f879a48ca26fcd6f0e55102e1a6860d0bbe05fca6d937109bd05fe24b840b0afe161c0bf4633967612a4529457f8afe102c2d285a31aca18cc66687810ce23322319cd650afe102c2d285a30f1e3324254863f159635ac5fe457f8f22102a224c75d224d102e205834d0a0a13ec297440b90fe1fa42d285a30c7228a4513857f089210243768633081632f2319c54110fd112643f86ed0fd221fc31c85a50b4611242bf8a2714520d3424b8c350926078c22285fd0dae495c319444988920d322bfc87f0dda1fa431c909b0b4616945138a29186a15fa84dc34d092e1834233457f8b4618e43f485a5092e15fc849463990fe125c22184d30c7121fe43f87e90b46169c2d28cb7069a125c221863909e6119a1c0c38107bd3a9e104803d021a445a43fc7e90b4e168c2d28587196d170e1c583de8aff037c56584a92136332226fd4d71a5d112630694da88170d34306852e869b125c2e1840b069a160c2e4440d832a00aa0adc70f02b617f4224856482b7137c0ad434d8b4616a41a68a0d0b4e329c2e1887f081a15fc0adc6d302b521fe20585c30dae356c753842b19be01242c391a703ba06022bfc5a30b520d345078a0d0b4e329c205857f0e1e17f420684d988924bca1a6c34d23fe1036269840a869b3a9c2e18d5b0816110c8ff849708560d34276887e869b102c22185a70b46286c8ff857f092e0d3420a806909b2424a1a6c3f50cca10348498cdf01c601241a651ff8816110c24b840b0b0e18e2205c5c30b5216942d385a3092e102c8ff8cb7195a5014a6f94dd0a5a037c3ae8acb095219ec6645405a3fe170c2059404a9bb168c8ff85a5092e170c20585a7196e16a465694dd0812289c514857f2126537c29686d31979537e2d285a30b4e054c65b54dd8a5614a40f18769092550162d285a30b4e32dc3b491268b2f1e0c2cb85c68817102c8ffc5c3092e43ea753c5c30a5f356c2128d2e8817170c2d485a50b4e168c24b8cb7195a14bc20591ff01c6122ca028ea708d6012c02192869d4f168c2d28a270b4e32dc1fa8ea6a80b168c2d28a270b4e32dc1fa8ea70b4a168c2d38cb700a6012494351ff8b5216942d18cad092e47fc84985a7196e14bc2048a2707ea15fc22284d50bf947fe2d285a30b4e32dc51385a9195a0fd42bf84d5186914be2d185a50b5232b42d38cb707ea170c24b852f09261da464f452f8b46169451385a9195a169c65b85c30afe125c0f186330a5e1da4369848d197b11142fe487f891a123c3b2887e8c7315942b387650c712b0e96390c68e07066c8ff46758b124c5a2e1c5410b4e168c2a484970b8616a465385a5196e15fc26c909301be2b142548cbd0b0e1c0c33a44d98b4e168c50d85a9194e169465b8a1d0eca30d426c92f28e1f1c3c38985fc8b8716a42d385c31586110c2d18549194d170e56185c31abe134ca028d529587150456154db9a72106469754059ad2467c6b24cb981be124a561c5a70b4a168c2a48cb68b8716a42d285a70b46125c2a0845d29b6329465b85c329ba32e42549405158553762d285a70b52426465254db8b52169c2d185830886329aa6cc0df0209535e2138cdea9ab0a444c554d3809a033a3c4c7890b8d534616392c88aff0fec2bf54bb887252eca6354cf8916363a2bfc57f1ad1530e2d485a5298553360b68cfaa99716942d38683099115fe2ef8d2f084e109420c8cdf1ab634e496185211aa6169c34185a5099221443df816d02e233ec68d803f0afd467e2d285a70d06531c8cf84c8a98f16942d194c6a993025c01554c78e3e15e2a62c091012e424a21cc5a90b4a18a421c54c3811a10eaa60c1a30af5) (q (ReplayFast.packedGroup 6 0xb0437f92cf0c4e17a4775864326e2023421e88868a3f428c0bf851f29ce21545d8451f82fe147c44a86391dad147e032817f010e011c021851f0a470f34162451fa7ee05fc7a0918300ca021c00b80151662147c2918e5b078a2b8436581eb175e2db45c78b8316fa1e441ec82eb01a6060c17d837323ce2ecc8f290fd1c724a242af8ba09cb748cc884886daa062eaa365c17f0a3e148c0328087002e005459886cb17122d843c8913305d6479ca7d90fd1c724a24999855f8826396c405861f033a157c3b746cb82fe147c29193f71e8201940438043008e0b141d7886d03aa2ddc5ae82eb0d962de27a0c15106fe31b64eb836a90db05fc28f852316fe2d7c89982eb29f61b2e71c86ca8a47460c5378a6914be442489983c506fe298c7738a608a3f05fc8c1807307fe147c29184a5092e29ac71c886c8a3f01940bf8087230601240218b3100e60ffc42a84a70a3e396c5f5c48729c9215671c86388a3f07bc29d845d285a2ecca018b7910e6215428f8aeb1572075c5d2819b17152b8656f93b715c1148e5378a5f1492075c2918a6314d60f1491949db808e0b141e286fe93af187c36d92c28e674f2c63644b59e0a091c795417fa7ee2cc403283f1241a1ccc0bf89db20c22fac86880df010212d48c189ad188630644eb8c2b1dce3d0461250d1896a2f041778c3ea0c305fc17082e913b61ccc06f920d01024fdc598806507e212d45f58c051462460c4eb8cd718f232747738c8b1e8305441bf94ff06d52fae0bf89db27ee2fac29d91211987504c0b8874697d735ac3994acd86fe459a553c6c71599276e0bf8733241a428c4ed8c4505c235ac60549db8e66428c0bf82ef05d235ac5e244b58f22479c25a49d7878a0f8483089da8a3f202c0f4851f1739149e85881c682ff1ccc258817e8a4707b422ec77d2431073e5718aef1dce2b820bfc73301be483404090a3166201941f881050a4610542f7861b02fe424ca8080df020a031c0a685ef0bbe037c0828081154e086c0f4811d0226073c0c9845b08ba1f3c5cf85270f0a275c0b883d307b9275e9d5935516ad149e8f3850e8a471ccc06f810513ae1d743b485270a46424c1f1816b08b6117428749d78e6648349fb8b3100ca0fc44eb80df1016054c0828f5d17d6029404094490b5a2c7c015811d0326449c299817123ce0f743b8875f075e424c9678cc31b9f2bac5d591d11749330e25291c516cd275e0a9873301be04140408b3100ca0fc47ae949b023a00ac9ad893690bb0cc409b4733a7ee483499980650826177c2f4861f0e6603fc07d80d907e2007c040927f10ba077c2f5815323aa2fac4eb8cc3296a05b40b88521216a0f74092830f078a0e5c6ea9359168d330e2528cc297d7151487d49d797562e4c5b3849b05ca4d645aa828f23060f145d78b7713ae4cbc1e08fde90bb4754a09817129691cce03284130c3e4cfc999801f241a428c9fb8b3107e244343998dcf0bbe054c04091d5101616b4a09817d163e434c0b891270e8e130c08e802b1eba065c08284971e822fac3c2876f0e02375429d8c011816217457e4beb9baa14ec03a8beb181e075c57e4f4182a602040b89127023a00ac7ae9183057a0f6c8684dcf8bbe054c0408dcf23aa125ca09810502e23d7492d91269b9f177c040880b21a64754a1894130202541c7a091831baa373c6024f4186fe05c489390d721a21d6c1ed82bd1e820e9c5e98c0718122f9e5f38ee717bd443603284130c3e4ccc99f801f241a02048518b3107e2202c86985410e6602044058b1f02fa054c2d685df224e130c08e802b1eba027c0cb8105092e4434868950907ba0dbc1bf91d529d20af46ea8b5916aa2d345a48727169554260a983db02ee13c427a846ea8eb07b42b9916ca21b460c3c282190ede1c046ea8b5715b62d5442e8b528e671e4488485450b964344399876ea1a3054c040876f101616b4886947521a152d626b91268a3f051c28f52198a764862a4dc541224d2ac62bb81ed1561504ea4d9413296910f641284730879541e6f482471bc551d6405876f032e443271cc65d28e935f671c8d7caa0b4754160550394d20bac5b355018086008c012817e8dcb3d743724e57823e00aa3fece851c7e0c9c72b447b88f61ff2a7fc75d07c51a663ad8698a0e31ddc2bb9070a7032a049c08c04a9f70dfca7d52d58bc24b52a7ec39f07b61dbaa7dd18329d153e65ca84a1175552e609190a682ff01941f8802b02fe52e2a6dc15729b54f0e36793c2a8b71da43af86fca8b35164a2d8edca9ef0f341ee54f59ffe19c480454f38956075aa78c445212553be63c8cd51916335c7738c9ca9db1d7c8eb5057a0ae3f7aa75c4d70a2553a65bc8bb317162ec47738b80a9cf2dac1758a6ca9cb122c23553078f0a4c1aa71c2b5043d538615a936aa9bf098495054dd9e06091c79450c38552430aa6dc6cf0a59535e72083211d71532676e82471e313bae77582471e394e2e2f8938aa973024484954b5a9363b22a0ed41d0a2d52b61628095057d4c6e3ae931aa86f432485c44b781be197425b9092a383061442e484381aa14d48e088431d6150b60f7942ca83f1e048c5540587ae1b1c4414ee182a237921b6c6db06d935f66be8ee0a76f0ebc1e283cf15c6075457747158e2a0eb29c5c27f22754e1623f9342a67311fc7575321864e) (ReplayFast.packedGroup 6 0x2402003c00721462412003c77d0ade001c46b81ed1cf223cc24f85bd10ee193c2d483f107ea07dc47783d505de237c23c88830d8e1b14475908311e911e6383918312110bbe0fb88ef07aa1df42b7800711ae07b473c88f3093e16f4438889f21d221dc437864f0b520b1c1f282ef11b638a447586c90d8e2424441858d0e1223e20fbc77d0ade001c46b81ed1cf223cc24f85bd10ee193c2d4919711be07dc17788db1c52501447541f787ea0fcc38188f90e0a166448440079cf223cc2d4856f07e60fd400388eb07ae07dc482877b0d8e11e4480864f093e165443788810e024c3447c87050b3e24222cac77b0a7616da23cc78f220a41cc1f08595121107de93685e5003208743c580270be649d483983e111be0a340e18dd4800f001c8718904800f239c1f883f5210623d436285370ef638a446d8e7911e60ddc2348901093e001c2db41e783ce07dc23488eb151a428c48286c703ee52cc47e877b1cf223cc2d485f700520fc41f99105238a235c47c857324660ebc9dc83c911ce23bc17d92651f0211e47c34a8d83ee1e3c1f08909214624140fb94b311fa1e3c2fb80290bca00641f983f5075e1654381919720e623e482f88d711ce0c4435e907d03da1a8c6f78f01064a3e5a2cac3af11d623bc0ea88e683ef39e40fb890527e22404479849b07e223f4260853b202a40bc200854111e907de4808e7911e6126c1f883f307ea2a3447a840103ee235c2ca87cf2026403c80888fd0aa215dc47c931712111656260939721f907de73c802107de00641f8859524da130404392e083cf07dc88281e68b5745ec2fb85e50be60fbc2f683f10ffe01d44ae834d840a2d8a0f3c1e7070e35320f3cd4d1c7217dc01080270be617b41a6865f0f1e15fc83981e6869b39e42d583cd22120fbc1f980cd069916ae71c8e7907de0fcc5f8846f292e13048bd85f7004e17cc00c9109078e4f5c38c85aa97e32fc449a4a8d8a7e2a326a6c3dd0bee17941f783f307ea497c35e8d4d0a290b561e8914483cf0a3438c909706be0b6c12081df03ce0b526a6c1bf08dd28be8f28a3c93b717dc2f291830d7907de0fb8e79244e1304a4b41f7a932009c00c80cf259607dc8cb85f7005200842f983ef07e2442415c82bb079e021c93b819d0e3216ac4b09289129907de8d59197014a276c99f81f7145e460c5034a2fa25621c48748f4124d2358488641f793b638a40f5818303ee35341d98a2f0ae635848e987c121d2203443891350b7a27b43bd865f252e27ba517c3f307ea460c5178df10eb615926a6cd4d0ae6277c8e289c69a9b35347a0c3af243535360c181eb1a9a43a443885bd0ee237c20fbc18305220f947a083bb225643340eb91d303ee195299fce2903d6465c05289f913d2460c51e8f4125161f04406922b05f6272a4edc3ef07e6276a997c4a10956284a965c0270032526406792cb232e38a448d891d265e428c497532fa30624c47738918a59739e4a4c83ef07e6119c913890d004e006406780210982442489982bb06fe021c2fd91b6a51315d442045ab804217b400c85ab22661e4404391b704820d7c16a527787e60fd4651856503be1d9416d525b8eb60f82838c3bb20e147962b98a2e9d6f3c0475b831d1d8d0d8649a82f313110b561b082d4a38b0fcc1fa9316a21b27dc0be8ca2a1a744ac0eb8654a1a31e146f850618f0a0f241f04f41a32e3d0282fd05f0aea15dc514505f924a15c44914f419c523d0448c891d12363b9c936892e9e8315dc4fc89e913963b9c9368a3a9c2b054c2954a8d8d9e2a32707c3ef07e23854707472d87761cb275ec6b726a519d61f983f50ce939e633483f107e603a424a4e5b87e20fcc32e84949caf19742464e398322328a598c0e90e852b8682f83e093b7125c233456186723ad22afc7b92192047c84545598bbe17ac3cb452f830607b43bd8537239621cc43788711156203487490db035a0c6c19492108a3f09447e044698f1e05fe1bf83e282bb05fc913815c88bb49246679332887b19c4866434d898211a20aec17f0abe10f4598806507fe057466786cb2666104c99f81df03c603742f5861f05b2465400b8043008a012428f827b062617ac2ef80732146460c35e834d0f222afc729845c869b17ac8c1827b0bd20d348f387190a5a15642b0846e8a3f2cc4032817f0d9603740ef9195008a010c00b8ccf267e0b64209861f0bd603842af90a31e820c4428f834d073e0f8228fc5eb0bbe1e443c284c1157e1af49fc8e791691057628f8065010e0114924907502ba0dfc2a0817688bb2ddc52f8b7900ea07bc22e451fa49241d44eb817f1d5e36549b6852f03fa2cc403283f10a3d215642a83391cb9215642a8e45064638ca42ac32106763af228fc15d0a3e0204853880b02e2027472b91748d97333c99f82dc8abf011ca4580dd224247542ef93711b2a0adc965443d887a49242a0843d249241d40ae89d702fe3abc6ca936d0a5e2cc403283f10a5a147c04380451a61147e04081e9023a0274a4e443d82fe2cc40328ccf2826104c99f85df0bd60b740ef80dd232a05ac0248171087a13042c992770b221af428b443da86243ec55f417f80ca4fdc0bf80870a3e21549f68ed7008e010ca83802d29ba0b1416089db078a4b3c2f4843d1dd64dc41798473295510f614880470092010ca8394dd28b2)))) (q (q (ReplayFast.packedGroup 6 0x3b44b8c0af0f66208c9ae496d928a182c01d86530fb22086410935c92cb40bc4aec419203113462d385a509a125561d783dc928b0fbc80148f382d60f72456c7a30bee0fbc1f883f307ea410c4798ff71ff6400476c85510a1a143c0af816b0a563e9c4a2832b06323f447bc85430ece328c1c6839714323d0c20088ac928b0fc41f983f5138e270c65185650802077c3b28495138123ce00c80210f4623cc04382451df224d63058ac891e71e8c1f783f107e603b449a8ed91dd23b8c20c8eed0202378401d808d015e1ecc41188f326b924fe3d5882525bd24d649a8fc507de400c305804107f2094490349358f460fbc1fa816b0a1d24a619c83371d09246e85685649203050428748f38c063bea475c8df131222ce175800712c91ffe019860525ba08323e5c77724a51f1e063907c8f470fbc1f891368edb144c39b850e8d93142423746538c1608322fdc7630eb61be22cac961127624fc4ae83731775154e8f392e08a3b12bc0a341e78a3a154a0a3c3f107e6395a07cc4b12799001e00380f9028e079a15ec0c7057916061dd87c68a6324744988ee71235079e2fb802903ce465c18980dd004217941f785ed07ea428c0d786bd0a6209049bb82dd0ebe0f841f182b921aa05c40b585128a6303746f8921b18a61d7c15c91d683cf179400c907d03ce0f961c38361810a09aa0f3c2ed23ae037416e81e7004217b4120835f86fe06bc1cb83dc85ff417c517893085db428c44a41e7804e17cc1e9828d29da0f820a3c0f9000e19d488183c9004e17cc8c1828d23ae1db406e920b0f0a0f8c01485ed033a07a46f8835e81f3001c06e85f70052009c2f980f924d6051c18885fb03ee49b40f3414781f2009c2f98e2921c6051c1e381e7851a22548eb414781ba009c07c926b004217cc2f683e107ba1d7c98491d703ee0a3207cc5ed29ee0dfc06e927524ce53dc3af825f05b9001e0f380f9028e166c00341f7878e2b820bfd3211cb9001e0039227125205fc179890c838705ac729417f870e001c91389291cf2247c25189190ade179401385f3003205fc498906121360a3483e8911019e37520bfd133124a0fd41f1926d07ba1d7449783af06e616042998537224e24820a3c0f903ce001c2b785e5004e17cc00c814702fe07dc17f81c3078e0f34146907d1baa0bb217fc5e500320bfc83e82ed06fe17dc2f289f113760efc2e183870d7a27bc49f86a3040a3b5217fc5f70052465c1f0831305fe1e2ca52857f07ca0d841bf89ec87cb0dfc4f44361a20221c444f837f13e227844f78707076a44f217fc1af13750bb61bf896c83ef53dc2f2801920fa17dc01480270be60f740e183c7051a0c4c6ea81af12d905fe2fb802912360dfc98c817f232e075618981ae82ff24a41788910828f1e14882817f123503e60f3836101f2465c0038e79028e035450b89f3214607544e08ee71429051e73c80f9232e001c2b7814703ab15bc2fb802921460c4c0d789e313de27c44dd89e10ee61a8c38383bb0e5622fc43b85870b22279c6aa89e8835f0dfc0a894ff06d1051e73c81af232e0fcc1fa83d7028e05f40c2818313ee281c4f9856d21461c043ad89bf14060f043b986c7227a22e4440864f231627f20d7c3f107ea168c2d385a9141e28242a28e14828f0d048cb81eb1cf200842f681af10f622cc85182ff028e052c1f281d503ee090429841d5a1460bb41dd859503aa270488b89ca8b2b28ec88b8a1487cb0fc41fa8a07137e280c4fa83730d8e432c299852a85ff17dc2f286bd11660f5c3d181db0f82201440982ff140e26fc50183c106e61b1c86581ad0a66049c8ad42ff85fe277c523837327d10bfe46083d71cf20b1c1f2870707764a2c63d922b05f60bfc4e080750ee61b1c39690a90eb2194c84e41af87ae0d048cb81eb1cf200842f687cb028e052c0d782410a62428c2ca89c313ea3b9c511459587e20fd42a0852a8a6300842f2801912c2087404391b685db428c0a5814722120ebc17689c313ea075451142ed87e20fd42a2852a835f07dc0d783f107ea46ac6f882ed143907de1f883f5144a0bb46f841af87e20fd49008df1265e1d7429889c303ae27d207cc00703d639e42fb85e50be617b41f883f5035e25d44ca85a901aa03e4714896d07ae46ac3fa84a1225621bc0fb87a3028e052c6f8897905db1d7429841f787e60fd40c2818312fa1c0c4b840f9800e06bc4ca819f004e0064067856f01f2001c49a82f301ea26242f685f30bca17dca5987f500420fcc1fa90a308d21ffc12090970e0625a49f9897c81f324d48bd8e7912ea03544ca81eb0bee17942f985ed05e62624a5987f509421ddc07c824f04a6374c23485fa835f001c73c81af296607dc2ca82ed12a11656055819f004e006406781eb0ade165406a84a10d9245ec05583ef07e2376c1528e0e8d9303e4176877712c11656176894483ef48040d7c007033e009c00c80cf0ade39e42ca82f10156067c1f983f51426291436483c3035e28ac38181f713fa28cc3838ab1052e43320d7c1eb030a06bc87488711aaa46ac51945958b2a001a364c3ef07e6125c235459585e20bb44aa4361833e079c01380192306033c1b090d122f6009c2f99061051a37521b0c007283e1e146f8836088f31e141f142ef93d2420c50e41f78f2247fa003c0070b2223f2003c007244e) (q (ReplayFast.packedGroup 6 0x166423788e7014a033446b81ed030a15cc68588c503560cec6a2451d828e0fbc1f9859908de051c2cc81ef01f214740a383a5874a1a6c6a2836f05a914760138019019e07bc28e836f213514766a2869b079e1d021b0c49706c10bbe3c1929481f3147407c81470cea04f42fb80290bca009c2f985ed0032001c3c29183252a41f43fa828b08fa272c4928a29135e0ef418989f9030a1c241378395102222ac2a6853105de1e8c0b58fc485df140c27e82ee8a9b0dbc1f14531827a488228ed105028d0eae3c089d50ced0e961f783f50282167428a40f98ef61b140a38675027a001c8c1847d074a441407c89c7123226fc4cc854d233503e61d2877b0d8a169c07c89231222247448a81890e120ec41378395101e221432586570756247a07cc77b027a07b428e852f1356074c07c8a0a8a5f0ecc2b9852e8a3b07b409e89a103a603e44f9447d8bee00a42f983c91d5226ec8a243ab87e20fcc51543a587aa0f644d041ab8ef6472c43890e903da15cc0c28d0b065a06aa1b0c3ef07e6166423342ff878e2512177c3f307ea0bbc1b083a50aa20bfa1d2cf51064e3cc21b0cf49064e3cba17fcf33064e3d5a177c13d07e60fd47508e9f1d3613f42a88ea2828f0bbc4ef8a470bee179435e814706de0dcc4f88595132a0bbc2fb85e50d7a291c4ef814706ee25849008a4506de006414882f120fa0d84484414785fe240451286c5027a0fbc1fa8549147a1dec0a389710dd624c438188b085ff04f41f783f51042144c286829105fd051e0a384a514890bbe1d2890105de11f451186cd075627ba23ec9010d8a1b1c4f283ab86fe1652177c3a5075616ac480813d052220842a482ef0eee17dc2f286bd08fa1a8c2d888b110ee147424b83ef07e23e1228ec777027a0fbc1fa85b7225615bc28a89f502820f742ca83c50a6111f61d283ab0b56240409e82911042152417787771446194428e865701ae11f228ec5ab142a03e448282eb0a3a2902328c3f107e6125c2538499120a4f3450a45b1827a1a8c37145958bee00a42ca42ef87b204f451d8a1d05de1dcc35185a70b62194445386e28b630b1c2f2801907e2278c32b8a33141e456472d85b103be480410e917912a246548db465187e60fd4440929b0e0a27b22d5c3ab027a0e9414888210bee179435e83ef07e20fd448085490b5619443b986a3000e269c4d7921117763e144588915092e1c0e43b81411bea16da2d5c5ab0ca3001c4da45ab86de17dc0148373000e26742cac1af23720f721d5c3a50bee179435e807512ea0a4448089c30b4e04f44108549139616541d5877312f216ac48c857703da074c2dd89c110de2204328851d13a516561f983f50e0e1c144df8703138d15361f886510cae274c8ac89c087570fc41fa86c50d8e25721d2c5e50bee1af41f783f50b2a0e941e083bf0a9a24421d2c0270be6001c14583af0bee00a44b483b9078626fc48c818f07560e943ad8cbf062115360a0854c8b5705041f783f50a9916562fb85e50d7a27a42d5859b000e179400c907d0bee1af401480210bda0bfc8ad859506fe0e1c0b88243062246dc729893a8b2b009c2f980070516179400c907d07ba0f8c3ae875b0f1e23ac2ca820f22a62a322cac13d010a45e46619143121a16544a848eb804e00640678dd511d50bfe01385f3000e0a2c27e82fe8b5717dc2f286bd13d2006483e83ef07e60fd4286851513ea049c0b6814107ba0f4c381826b0b56095c4a8894d121a24ec0f68dee93eb0fbc1fa850d02de14524f4c3ef07ea15242c8850c828f125c24c8147142d2626042817283a7195c0e9497183da1b141f883f3097a508c39c8a171212125c9e649018a8225c2177c3f107ea1b1436382ee81f30fc41f980f8915b0eec8b8454d8b36145217fc13d104222b49aa413d8a6625c44c4853313ea2aec93e813d1466079e3c3932c827b27d42998989157649f42a68a3d139627dc4808925027a169c2fb802907e60fd44f1877503ce1c0c2b289f906261c048aa89e90d9a50e20f3c9f50a66262455d927d0a9a28f43ba89e3120224944e583c107ea0fbc286869b13ee04f42d382ff14520614382912d117e22e441881e7110127d629a813c8a9b26242998ebc827b24044c4853307de0fcc1fa89210a1a143c34d81271386153450e81ed15761adc51285770eee0f04a1e8a190e0627d43b3813d22aa0bec4f24abb9c5e15361fa853313120fbc28685f70bca15342c986bc9203262429983ef07ea2402546c5f700522aec1e94a2f83ba05da515c0df0929284e2468abe931316444c490a31c5d281e20d8fd693fb0e2c37d49f787b2001c4d749ed94521c0c4fc49e7858a0b041e2828e93c7193c3288a0f1cf226ba4f0c2eb13b7001c4d349bb86fe0c424c4c53312e125f61c586bc92f30f644bac007133125c61f883f51c2925b61588ed092bb26ec84189c29167182c79b43678da20d9a456c8210522179400c907c90430fbc80183f3204620843019048904322b4824895d1166208444648b3a68e431445982eb000e428c4ed8999136a1a8c825495d915a023401d897092ab51444454945831e0e92456c8ad0bca006410e88ad0f46098471189551fd622b42f29124915b22b44a2896d12ba40bc2318e2292bb0fc44ae496d9df20fcc81189450c1600ec3d18021003202344b68245010e) (ReplayFast.packedGroup 6 0x56c69f452f82b6351a28ec007058e06a48be44b783da45b224fc77717ad11f62f58980867f0dcc19f42898c620a22184c6d50611074e29a81d287eb1ddc8e343b985222f721d3c2b927f90bee12a945c857b187457b422588e2163c228422381be424a102d103040207fc1dc8225243611f44998223074e1d6c10242238772089423e81a907ea486c4998223040207f44b782bd12ce0bec78543f5877248cc112836707e911f623b921b077248cc11281a912a60b844c2447785ca06a21fac1a913d60b944b543b9a436518c1c2d2e503510d9e10081fd159908160d485f9040207ec2f381fd1326170c1ef898d0d7a259c1bf86a312d6088c7888f17063e3a520d4c1a903fa07fc9bb820485bf459c49e42bd857a259c4de83b913b90af615e83b5077e25ba15ec9930762281214cc1fb03fa46da102c1a9057a081414c838509810a660d484770532263c16f847d09420e1447f429986ce06a414c898f2532275446c429988ee0d9c0d4820103fa07fc94c90f905ae1d7c3b281df075a0fd44a9894107c224e414c9275079e242c0eb895e87eb0fd40d4447d857a07f40ff90f9142111de10281a906ce253c1fac9d525310e160fe81ff21f10d9e0d481fd03fe43e40d482bd131e0d9c1c282df11fe1284508438583f607f4a1843678352263c1028a3105e623ea16fc20503520af41b382df11f50d9e10281a9057a12ac2518a0c85ff3acc761831b1c790b7e24f88f0857b03a433482de840b06a4102929885330bc405842058ebe1e7a0f3c0cd218106b61e79462835308040fe81a9159a266a0d4d0a3035a079c4cf820103f607fc4d981a9132e0bec77383731ebe3cb475589b7079e3da414d896283530dbc1c3899703ce267c4d98ee7136e0bec49b81ad0352080419f8f75040a0f3c4b141a9835206b60f3899f132e0ecc1da81ad136d08960fd81ff057906a64cb8225136e1a8c4d9838b132e08944db86a3136606a4489869b03ce267c10081fb03fa0d9c82c899b079a0bec4b19319136218fc7b483331d7508960d481ada20a244a0d4c2ff136e1e141f181a905fe26dc4cb81e7133e08040fd81fd06fe0e1c4cd893705f606b41028963079e4c840b5944c835b08040fd81fd1c663a3c0b5824f1b0106a60d489b305fe26dc4cb86a50d3a079c4cf88d1040207ec0fe81ff024e04a419e812b06520cd47568e971d1e3aac1e7837f070e258c4cd8225126d06a610081fb132e06a419e8329066a0e2c75541a985fe26dc2a389ad035a15bc2b989a90e1650944b181ed132e079c4cf8183040207ec0fe81ff07160e142a5877f13361afc36782fb134a052c1fa8f2d06a63aac402829903510fd610081fb066614d475a41ad85fe26dc2a389ad03da1a6c4cb81e7133e060c10081fb03fa06b43e287c1100620341c583850efe266c3679135134a26a4496858906663ada17fd0a313661a8c4cb424ba4b60e9a0f3c20103fe0bfc48985f90bce265c0f3916b074e26dc3ad83c107be0fd4125897d040207ec72e8ed4849726dc1fa8913132e0f042fc81fb0bce07f40b585c3070e1af449b8f171daa092c6d643f5932e1a8c1c589b283cf265c0f389ff1359079e1e489b7075e08040ff82ff12260d844d481e70d361a8c4d9854b071611dc1fa41e7879226dc10081ff05fe244c1b089a90e0a0ebc206853b157226cc0f384a5136111de40387c9040207f40ff878b0bf60d9c37c83a713361afc36783af134a265c6ae814b16590fd61b089a90e0a1ddc2b981ed10f6230443085bd004e1cac8a785330d360fd44d9913d132d0fd621a849706c226a42d2820103fa07fc3c585fb06ce1be41d6899b0d7e1da40ef83d70eb2424c23b89a286c3066c1b043f3860a0eb205ac77b01690fc65368a670a6e29a21f7d24913ae450a1e8c7690ebe1bd21d5c049010d0e9648b89c90ae627121cfc39f084610ac809439f9b72107c6d94361840207fc38b83ac869b001c0f180e301ce05e48d0817684df3f4c20e8daa829305c4a3f41478cae052209ec2b9073d00a620e8fae800f428c00340278eee16ea010c77b0b6d00669268132800f00640a38675145a04f41778a3b0ca2001c4da8075230644144c8847d125e280c0f681850ae60ef4384826f21c216e200cc019028e17dc0148007230606bc23e831280330064013802112020d840a389e5074a0d340428949154e276a1d2c6c711ea03e44a489e10756287a1b0c3f3094e126425288f5141212dc50f434d920200640a386751432009c01083ef07e216644208573220a24820d5c847255503e61ba9422804f0bbc0a340218032240450e4019828e06ac01382ef0bee17942f985ed0032390c3fa40198522051c1778027035603e401085e507de00641f889cb20fa4804043834d12a106ae0d5814705de009c51980f911fa130473c82eb135d06ae0a382ef004e03e40d5802107de00641f883f325c240540438401141e0b564ea848c83570d840a34027828e0d8407c8147004e0fbc00c83f303560a442cc82d5019e11ba16ac14705aa07bc1d242d5828e166407c81470cea23e40d5829111ce0b5446b852f11de001c23e42d581f2051c47385e5003206ac148907d00420fbc2f683f50282143c003847d05aa0f44477837f070e05c41d88243289a236a0d5c77b01f2051c33a813d07de0fcc28e88f911be))) (q (ReplayFast.packedGroup 6 0x32e45c9497d975629ac24c8cb91729136626984d892f70a140cb922305b525e61298dc692eb0e5c86449718a82492a4b7c06b00ce07a239ec1230d2e4c12266c68309991c3638683c90e7925ae04e81e892d31c1c1dd840c92cf05440d780dd23ae07a404e811f1109258e3b4861f0446104a48ec60504150016002891c8c37001430d463b800a18ea4b0c00524691b9600286e48a4f0014293495f800a53f24aec005261d25460028e74929b00148f0418d800a06324a4c0051eb91a2e002868a928b0014a54493b800a394249bc005232924c600290b0925f001493c4927800a416a407c005101d0476002811c8feb00143fa490f800a4602483c0052291240e00290b28cff001433f4113800a044a3b7c0050edd07a600281e891ff060c38384de91f732bc0bb48f7800a247420940ad83420ab405648f189562e4a3ded0c700721ef2476c61910f906ae0d587b691d30614a3a48e3856e444a46ec26922392366412884719d9070e0e185770ae22c623ffc2a504a61ffa379c6f308a123560b5826691a715c457348cf80724a9a466cbd117a615c45ec48b38c120c9ca294727821a4aa237ac339055e082c3eb87d511222224369c6af0bb62132353ca5914a215c45294405880a42ba352c27311651a7e15586728caf070c63e4641900e23f231dc09d28e5185e07180e71041133608784cc8aab1b4c0ab852a83872c6c2ba8c7081a7070c0d480d305ce238a0e1c1c30352155417580d32402273a2aac0d311c5070e49c80d381a6070c32e91730f1e070a23bc20103fa0e0c8b34437882a4b821c2cdd91c0e0c9c6fb42df867a39320f8c20103fa0b7a0e1c1f1070a11dc0e1843711b1070e23b81f1040207ec0fe81c304cd11de1c2932b03f607f4a0988d8886f08040fd81fd038646da1c2c38503520bac1b389ea870b428c10281a905d60b8c51f8985079e0f145218ee713f507c610281a90bf2179c0f8843705d60b8c1c28984886f08140d485f90bce23fc17288dd070b0f3c37a41f1a146034c32e82050bf2179c35e87350ced06b61b98726825347b40a08a2e81a7034c094885f093a129c506412991c604a447f9201035a241c10281f111da0f141c241f183e20d9c47441f19dce428c48141ad81a623c40d6849911f506b68c780d28253034c254849b11e1035e97f90812581034e06980d7025223b423b81ad120e06a4471836711d23b9c481926d05d223620d6c1ad11b904a60d482eb01a5035e06981a911a60bac0d482e511b9034e49381f101ae034c0d48205078a4804173894081a7035c49781a901a60b8c4bf40d3926e06a406b81f101a60b8c48740d38352034c171896f06c225ea069c1ef0b4606a40698205075e0f640c28573086e25bc4b988cf0792195c4c9896722561ddc909870526962ae4437855528ea18a444086a7025110de17181a881af07c449b892f040a0ebc0d483d911aa23c446688fb11da07b42d480d70cae0d8447b81850ae6234c46e83c9120e238c895877724261c149a58ab910de1554a3a86410c762204094c69f0d4a10dc09581290c2e289a469c3c5040907c649b8927125e06a449d82e711a607c4900894e91a7480448541f1835224ec17389310522249c0d681f103ae48044af41f183e2277446991ac927724c449b892f11aa23ec0d688e303ae241a498c931124d24de4938205079a24c63c78df10709249e10281a911fe24c449382e3079a2612498c92f146223fc10281a905c626141e783c51486273c0eb89fa925f06a48fb88ff1262290c1739133125e254c1c4837d13f628fc4f58ee7139d24be10281a9078a24ba498d1f711fe06a40d6892f85c62612492c41b1c25248e199807492431e8c0ba491f8b1e06448d4491d80da4c7248cc0c50b36245e47581c68517028431a828a922b3b541948eac9227039c0154911a7ee12447574555830a07b42aa490d89464e72484c2a301e200cc64994848da714a47b986d306211cee385873a920b150487347618ec21d7c0f4905502a21e8c9a6824292030ad44c5461b8c36529a2acc4dd0d220492003c0070ab123f6003903691f3001c9c548f5800e4682205c00708151c3e003870e8f2f001c3cb4181800e06020e2c007038923be003949c91d7001c58f418d800e0632473c0072379237e00391f091b7001c6b348d7800e451a468c007267523160038c829187001c61a45ad800e16b2460c007251d221600392408317001c0c5487b800e41aa430c00724fd215600392169043001c8ed480f800e42f2403c007227120160038a008feb001c60e47cb800e40a23e4c00711851f1600391688f83001c89d4155800e05523d1c00720ed1dfe00390788057001c01545fd800e17f238bd3a528211c0e38f86448df3179c2fc86f5a1461af2367c79d25fa1aa2352c20103f607f419e93d88d3b4bd46c646758cea14ec29a8a208ceb28dc29c8a1a844b0894235449f83da127a23ec5e308f9194e0f687ca81f31b1c07c4651875e2152325c77925e518c63858c7e85f70beca2f42899d320a22184c5f90611051e29a814687e7064c1f945fb8082194a2fbc53f278512fe38584be8be7181c9ae45ed8c1651822f2c37f041d16ee0a794b68b73097482945b18b0e4a4209ec095027916ae0ad8cf48b3b056c694459582b6352a2a6c15b1a91151e0ad8d4e8a63) (q (ReplayFast.packedGroup 6 0x225405f835f06fe17940a891dd07c6063457b40bf817e0a440c2924f221e2a3410b821920ea004c2ef8ccf082502fe14890a3112a18e40c282c703520a8404a80bf1d2233141dc813d0c920e9c3d18921078e44142f892d502e60c3ca57413d817e061414890a3112a0a8404a8cc51d2204f4009804f14a241d466782dd0c360f6c90140bf854204f404a8291214622540c280dd017e0b745298785079224bc3b78a21120e28d400e85f1033a136436e4a53830a0a44851889501ba0b7483a8f7f0542025405f83d314a60a12546ca8d15773834a1f8d70948b001420840bf858e06a40dd80bf14892a3614882ab1bf6443c9274a29842e08640098a28946f11840808a50946314ec6854a21920e09024d5c1ed03d629a22aad0d70aa9061690081849303004c51045af8b5e1b5c2fe47fd8d8e0f961b9932885eb1ff44d582f51df90a8e83483890546249470643899dba106c772418585220f940c2898107110a5e79e82971f9d272e51d82971bf52606023825d05b203bc83e4389830a0f94148838904d208c49368291058e06a444a82db01c2208490142a9a72a475a0c2c3e505420a440c283c70552011c12e89ca85530a441f2818524da0a841e3898b146e44fc44a82c703524354154913304d208c416789811462492454642a985220a841f28185078e28dc12d93c5139601442cd81c6830b0f94150829113160e1c8998185199e09a402382a920fa272c06e80e50bbe183c1cb90950826130455f8ac928fe39f47c2833515752b260b68996830b0e1c899829107ca262c12e823304622c7c84a8acd0d3648c46f890a302f6454c0b987710f0a14cc27d93d1107e446c86f8ac91bf60aac6e68185063637e20c2c2a1075e01d40c28ae1163a47446394acd85220f941c3825d04622c7c84a823313160a8458c8df102f605cc3c293d107a60e5c56682ab1bf52b365648dcd15ce0cd45664b1985220f9416782a100a22c6258fc2d1059e0b1c0d490d5101e01349a688da963337c41428af78f0a0f4a573ce171c2210746b94ae185e218fc5544acd957638b415590509593380c1558fca95772aec56482ab20124be47cc4ac99c1a4be46fc4abb9b9a0aac74449cb858e06a483e85e101de272c14645578aae2b9251bca3722490aa6023825d055241f2532c59908dd1d862308d968713096c1c4889505b1186e30d84128db339cc6bd841d1ced117636c86d50bf90f9616381a905420a441f2838704ca09ac8998233046229943b0913314f2375416381a905420a446f880830f0a0a141e9913f130211743a14285858e06a4142839d15731e8c0f447618086501c3b08df0951b1d0c2604a7989822afc9fc4a67830215aa0c2cb1b18fa2a8c63881eb0ee6070c0c246639c9638c2205c2c70352199c33183d188160f42532c0e9059e130455f87fa94a7013c528cb63054a37ea523c38704d528de2f08a348ddf1bbc378876e853f365455f84c1053d0a9e092851c85430a9c15082912436444c51b42a981de0b72153c2a10522486c88982a9054e38aa522c7a31229290e27c846c94833e8c7fa86e11fd5281e5038fd2947f3f4ca378fde947b1dfc9a14a3b9e8a3d1c20e8d9a946f3fcc1558e0a9467058c0f4426f84de3f5a518d0931d5e4b821facb8b16d22bac5d583f517651c46388907c945b024c0674a2b87d20fac7ea4a298bbe0902513c32f00e905560f48155127528960c981e8944719e455f4a21803a23ba50fceef1dba109c6c64a1d93d238f250dc331255128667d2833d1cbd26fe4df8fe2942f094c6d542a18542285c1548f02942f0a847694a1585222d0c2f885e9012a0a1c9f6826706fa090c009801d0c924c140fb463b813218ea508c16503d10a8615282a11fe5283e1ac92c8941b0cd476a4a0b920e090a504c16703d1281647581e89407045c0154185830a1c1426f4a0180be4ea213cc27925a127ee3d1817693c717c4187420999ba082224ec49d13c527e60c0856893ef327c3f749f5817a11b405082c093e70cc4128820893e3053409249ef806e44543d8936493db445464449eb821e48524f4c331066a3bca4f2c2c1073a0b1224ecbbf093a2fb24f1ca7914fd12661708c15093230624f0cfbf034637fa4efc609007a4cd24eecb4f16a2051c5a34869a58e4b8a2bcc57910d222324e0c2911baa270489f4703a19e1c0a4edc6710e05274e01c93108f7b0ac43de49cf936201d20d9c6290365272e01188fc9393027c04d8930938f1e3c8f349c5a1be11424e1cb7309322dda4e0d28115c926fe19e8e68937b0cf47f7449b937a126c66849bd98c2129462f46458e4a19124ddcbfb17e62f1c604814717c92556300871f12aa1c0a4dbc70b03390bf601b82fc8f7b02343de49b5926207a40b3851093670abc156c2ad1c4926c629d853918d126be430802b09c602e40c0844b014526b60a0891893571ff419e83251f2526a64d48331063239524d4ce61064a3d8a4d3cdd91d8e068c71a49a58896159a4d1c10526ae26860928860933f326c0bb499d832e10be0c9802a8803100462e93c9085d266e532849d094e2e4a4ccc02f2561265ea3c902e932b05440f4499386fa09a24c8c0e301b213024c6c77b03de01e490c498182a606344058173010623aa48ac0dd03d105fe0bf89151c6d25fe65c949092fb25f4252849b14d2) (ReplayFast.packedGroup 6 0x4eca2c1c58321d91bae1cb830f0be228d2331c77b22c649c2324c54902f5126604e828c86c7480c08142e58bfa0c2c43042e3809605ea170c7790dd50a863bd877319ad0a1e06080b911b5061671d8d7d083a35da077c7e50aee15c459b40bf897643ea05bd4b9217101463fc92aa800f0a84148800701de0a1c0218051280e24da028c287000e04041718007050e0404077815d01f60a4405f8e1f21462254249805101da061405b817102ca25240f4888503264abc3fd935512fa0b8420f9250816f001c14380ef1c3e014405b80fb0522010c150847907a602e4442818b8f46289205bc0fb0086062c05b8ab885c7500489942e181de02fc24c89c2857b3b5c155c78f054b428c44a8676850f493c0c2c00701de0a4489040efa402428c00380bf052203bc0428717070e37c43ae8785030a493c12e927b057a0d8c26383730d46183ca0640ef800e02fc15082910086021438b80ef070e37c43ae8785030a0d8c351828706e60af493d81510b722524331833127e90a5e77793a11dc90a4e3b18636850f0a8414880ef052e00441438f3b05263b2a143c2a5282903be3248095078e0a1a028c1a905ca0b844a9400780a20b8c06982a105221fc438c8787000e19dc077865d1316449483e801308260aaa3f8c0510e321e1c33b93b1017e0a448e1924e8e330a4402888950c711c4685c92488d1705bc0e34305888e424a171d20d00a10af69cd82e2830b502417882e51531014605f82a1052206149f68051078e0c1415e85e5035e48bc2f1864680a302fc0c293ed21a201421b1d3e727d50556a1b90a680a302fc0c293ed01a60554150829107a60c141be82bd04d2262c11a837d226617940d78051022e0e6401587f1132a26442384305817e06149f6815505220c14135826913164b241554305830a02fc1c393ec85c72abc1718c2685471a2c88d418582aa02fc150829102124e7c9ba84b1030a0f1c4a882a30e223752151c0bf02aa4e7c14882a1030a0f1c4a8810909620a8c15e899313163abc14a42a3852249b444a80bf02aa4e7c1508185078e254488281090962040c151898b052a4b246c782690bbe17a42f5861f07b648bc3b7891f0e3106160aa810909624dd40c2830506c61c460aa82910e210d8e0aa924e860b0554081939f05420a441be82bd060a01442f2418582aa042425d84b126ea0a441b181850e23443c10c85df11ee0aaa0c2d0d102aa042425d83630206036c9ba80bf05420a441e9838707c609a43ad8243030a177c2f5871107590d8e0aa810301b6042424b939f017e0a8414882a3047646dc1b183c912a237521b1c96706c60dbc92f898117020dcc5d8436392ce428c15083af13022eac5758bb1176614ec0f6857723250a8e08193750522099c0c28dd482ab0a8c1508155037e17920aac29105460a8405f815527da0af4026940706fa09a432494d306c610be23c83d286c70f8c3ad894903c30d8c1d64155854602fc15082910172031406081e103f6444c46b837d1b6e264c11b83050f0a08d40aa842f07a5078606282910546438c44a80a5017e0a8415e88c701fa12c42318457097628dc757801f236e235c49781e90f0a0f240f081ae918f0a8c06080c505420a446cb810706fe0c161f1875d0f0a49741b483d3060a218215ec37d04d50a8e14882a1118e02fc9f682a326a2099c135804f280e0af450a92c908c2119422d87cf14261fea463c0bf05420a8c9a88a470522428c44a80a501720314230846508b62dec3e782230ca646dc497878507920f8c143836f0ff6231c65a8b8117562e54a108aea925f259c15083af05220f4c8f1892f17562bac5d88a31174924be1728981094a2d9a463c7fb1b0e19c41498f588ccf001420a42a3854602fc1508291222644942f08b43070e09a496489ca87eb0e1c13442a3817e0a8c52393ec85470fd415083c9148e02fc14880b90cce0a1c8db896714a2231c25882a3125e4d54851878507c60a841e48291112a25840b78e530e6215044a2465392de08ea1faca47014a02fc15083af052202e406280c10cce46dc52888c7092e12ec258801f147a0a7c0be8a21050e0fd415182e5125e2b745b3865316d9288605f82a10742066c1ce82a3125e4d54851896705420ebc2a089450ee2373c4c0c2e516d62b745b3923716d9259e5ae82e516f124be21492e6918f294405f8291143e512c14985e91686483a333ca47017e4fdc528461b853e25240ce42ab9bf60aac55d42a3918e0a946bf429f81fa07a20c2d4410bd224ea05fc185017e186c14f865f21f247341dc8cfd010e010c6ea429f830a186c0ae80bf0522199c851889507720b6404383ab19fa010c1518c17053d199e8eb93770552225433390e304bd0a5651d82951575186e05f8185052224bc16c889521c6186c9d8492f817e36540c282911d5e4ec488789ca8cc70a841488dd5198a198a477c45d0edd1d0e16c82db00ce288230dc219042e177c077801304820b6205fc185058e06a414880bf02ba428c44a86390c360d7c1bf81af12ce44fc89983e30eba450c16789950e86027408f88ef0086011c53c461b817e0a4485188950772061430d80870086011c927461b8522428c44a80bf030a0a8406e8081050a0b74890914b0bd228d492743b98036260209ececd1d560ca471a40bf858e06a415082912146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bf24dbcfef1ee20c9c768476398fa2c6c1dd8c588b5f1d8c3b485ae920f26fc6a78ef3067638f211ec23d0476194c483801b003a26da728c3350e1f371ca32900a80b3005c0118059043515b6387856c9c9f1b847164e4d812228ca725c77b26fa38ee3bd86e29c7338e419a831d1c9d38e6737831b1eed38c600281e9013200aa717c7a300e1117622e914292d702644b54dcf802e4e3a6dccdcf1b7201d41ba8bc89c4b032405d87a29c3f058c70bc9490f8538467118d7108523832014cfab0052369a707c435166138260038a5a9c0f0ce47d64df580764bba6f7c62b25dd0f0e5a483c316f93696191833b1c9936462ba8cca87870f0c56f48d38aee234a6bccda9067a35e26c0cd9106660c746c04d919b4a0c646c84de5850617f26f0cb7716fa2b7c8668b709bb7032c02b47038c0a1c0c1064dd3803a06721f2d13307c936fe87d845f21f936ce7578db29b1336247b14d8596fe2eb41b98b7687cb0f940a0817a87cb428c1f2492d81720b8a1f2c17b07ba4d9c1d79319236a36fc09390dd21ce0f8c3c283e50206374c08380a5092e24b45aa8adb1b0a2d6a496cb9f26a90f960038b5516b22d5c56d8b4b16a2296c29b8eb1095621cc40183e516b60f245a48b4d06e624b21f2c6c703da0f945a442f185e229b2142c28507a5162638585888d93142c3644dd383fe46d40bd810302f2012c04a87a29b9f2d645a58373169136fe0bd936704ad36e61bb837117c5195632a87129b6f11741b54db3a16a103c9a1861f06d536b68178dbf084e400a6c9c7f908d5067600d819d12dd1ac61d1819c8d571ac42ea86aa9b133ef41938ec29aff15d45654d7da49214a685390750a5214ac3108de49433286475f4d77918612326b9ce711db20c947bc4d67a88a3fca6b0d00521ea3bfa6aed00321ea3be26aacf8b064a3bba4b6c59908e124be7f584251fa50ab6156896d125d353e19c942e937f26fc7674a1394263b6a6a6c5df229525b6159896c9427401c1938f7a86b70d6c1cc81e88ca3112c509417f8ca205fa6a5cb191da502b630480ac837b06f40f4455b8a2e156c2894d47800e351a6a4c5df2321351e0d4893305d226121c4c3891df134fe20d8d29848e3c6a692cc171f8933d61e681cc99db399476483251ecd3376003948e99a30f3c1624cc5965a4dda65fc54306260e8c1614cb9a3c6432265ad3d51947047c08d81e88ab7156c2714c93856a0f72641d1d50c1e1bea317c28b078a4b3a1e8c62f0cca0f4263fc3cd247d31ce52f8b7909562dda5c2c2911709318631582788833106473b4c5d86460ce47594c35a6664b0c332822286a31d1c1a8902e9837306c5aecb7914be0bac5ae4c1b986a0b9c1798c1a986b2a941748a86984b28d41894c1d946a1ee260bcfab08363eba60aced3048e3c5218ac3a325ae0c525fdcd95227e2cc24bec49712f92fce032936897e32b942374bdd90c204125ebd1df01b2294a5c3c4530ac92e161458dd48aaf11ac2ab84708b07160c23841d3970e2e140e98b60871f0e3c5c74bbf83fe048c95c828100552e5674e8fc4921b2a5c4864b5f85d62d7a5b4cb6905d20bcc54c4b6995b20b9c6234b4395da2eb45da90cd17192a5e5a182e905e62a5a5a1cc4505ce2b5a486d4e7176123c6a0594f9281624344784b379186124a596c063253a03744654b1f88ba239a58ccb19066e0c7c72c4b199eea0c947364af790f242149604ae995e62f641dd8bca81df16cc07740ad866e02b20e2c20503891bae15c86ea931b129c4c648fd8ef24a3247cd29911f91f062f088f8898b00ec262447d8be211f234ac98f0f810e6e34a839a934b0adc84a42a18ef20a82389c1ed2231136638984d8833306644d2497b81c225ea386c7850e192b9e25191c88bef055c2fb498f931e034a570c3970bc60ad42f09259051928e62d38a38845707d411547538ef21d4a350c7790d412b361eb91648e5f1dcc3974ac98db63622462c20111892ae619b83391ccd2a3604c809d126129e600b89368f0f1e1c949455d8aba11aa529c46b08a2161c2384a518a762f4a51eca171da51626318858909ee159251bc2c1051e28d616083970589239e92e88e694632dfc5d78b77175a3b9c5c44a25a54a364a270c30d09c20c3a510d2f71cd63b441928f70943b310c6128c4118323b9c6154a1596ee2ebc1e08ae88eff1dfc296473b8e760672509c50f023a34924fbc39305810bde16482f693d303fc0f445af8b5e1dba058c78f0161127e1dd849e875b4824186423f9dc225bc48a823e85cb0b9410083ac93972d8c36c833704dd197e32f8dde87370e6c18749c587320f4a33ec9c50bf902c600380b10cf9270e0c98884936726542a19166934714cc4fb4997920e08f24c9c83f1ee9062e021818b005526064ce8a0892cf06042b349659936268a20bc77723650a764cb829d12ca400a14ed471083e3fe214dc29d055e0a7414d8f3e80db01b40a9841692a33eec6d384271f551bf6089811d0a251bde37b84ff0df90a7614e8ea4925f37844d98e088abb11442ae8470923f027c0c0845091af40ec80e84211b89231e04e8a0885c70b8c46f47fb8f4600ac08981768ff3141c23642ad9fda0ab477d47f196ea2dbc5ae8b77028e2dca3f2c541250d1e1e50e89e9066639fa38cc719063a0cd472a47199cfe0c6c7c64717813a) (ReplayFast.packedGroup 6 0x4f540bd8085254202fc0a981dd010201cc34d920d1a921af411f90df060606644b1947d1b0a234c2e68b7c8607410ca0789ce8333054c33a8b2f03321e8a0d5c4ff0a0a142c181879b060606ac282850b00fa020406286f9122d0c0e1c58302967b490c59e49c3832e270a3b5c9e513d11a367ec8ff31da61ef470545f9a8f63cb2181c4ff0a160c0c0d5860d0d7a1bb427f850509e6142c05f911d241a183435e868d0bf234641b7869b07ee1dac039807d010227e44b189cf281e2cbe59c8cc70a7233045978cb692c7410c59c89630b9a195a4b1cf3101dd1dae30686bd0bf201dc3b58102835744140d5479b818a44a20d5c4ff0a1606ac181c08500ee0c0a3b5c04f01722482181c08527c2314a0d5c303223a1adc27f85930d6a1414279850b0f36410ca0781aa8acb057470a41ab939e3a1c8208eff1f2a146408781ab19110c0e27f84f30a160c0ca4d8e15250e1b5c9b880650962258c22d94d88607142c27984ff0d6e164c2b283030a0a460c35a879b1e5a44742e68b1b18e23a0c0d1934908b6388a2b2c50509e61c2c845856508b6114c9ab430389fe1ad435b850509e6142c8c1837f13160c0c3b5940f0f370dfc799476b80ea3a1c8208eff2086043c64485370f6e211c79992ab1f290c0e28584f309fe1adc35a837f0f3601d429d918313163a0c81f8ef9021e32243db87f7108e3ccc7c8868906061dac980838d204615cc22d913f18ea2bca3cdc50b09e613fc35b86b52306262c1bf8f2f02ca01f479985cd0f36526c70a86d726e2477c258896308b64d5a799d061061d3cbe1bf92871caa3cba3cdc53b0f353cc625291cf0dd13cbe797879b0b993cbe29d85cc9e5b001c3f7479b8f3615cc5994f1783c604940714b6197162d841758a629e23013410e4e3796a62d542b88b5a9b8738f42334da18046135c3bf45559ee6155252bca571505323e2b0906f06a9295e0038a5718152f9e5f38c06991b31444ec8c6894fb29f453f857115090efe71b83bf15dd0ef65a68b5b16963b9c5ac43b1877a0ec45714c859646323464281d7191d362e6c58dc3064e3682653c5a30b4e16a46534f0b8b0e40e2780c76905b53b461238f268c4b1d743124ecd9b56093c78a4a8d951a2082735cfef1fca3b444528e6a9c0f0cac70346f58e421bd25fac5af17e933d60668cf49cdf0ad490f4315813a0c52669c3c722810a862d982a097db0f2498347c1931e1f02501c20114052616069920d1309254e069920d12a528e63b9942685cb077c17246f58c021bd2463c3d714710bde00382f68133026446346638a76198a5a2c3c30e1a0eda59ecc0917fa15d457c4b3999a62cf45a285711671128e9c093cf14fe128c5f64e5f800e2f1c54282eb1819372e55c81a7034a372a722c08b256644c413b4e3787820ef45ad4e3587662d320e5c8eb039533665ec8af30aee2f4a669ccd90aee15cc6694af1800e2bc41758afa9bfb001c9c88bd49573397c7d081a31bf928661c39144876f2b7c5a483b716e1201e28e880705b5283650c8e6f1572283471b4ab9865e0cb47224a1994322ae4766833b1c692e3e66d8b8f07662bba77ed02f1f761b8481e4e6f86620cac1998e6e9c7338e48dd4e3f8ef219ca4dec8d102f124a6651830c86ab26f449483551c7d39a6734944c9df73fac2158daa9de73fa482383391ded26f673589bd1da13ba6849848f0cca10521d5c0630755377e83a8b311bbd3a6e24893f71d353b8e07188c321253b8630b909285a308c41684edf846221ea69fc3890e8e34fca644a799b3a29e41864a07940e3faa72dc017260a17ac98445ed9cb617b476f4edb84760b3c08e887a9db3038c2494ed59daa2a942538c789dab12a42528aa289ab13542894ecb84fa328275fc02b01c60c1275ece731d770c947be4eb793aa0572522d1df14893ad674b92c8989f1b1c6274eb396d22db45d982eb14dd38be5308a631dce29ba286c50d1c5e138a213d03d2016109c6e34e979b2a3a5a756d49f01ca03a4208430b8d2a0c2c6504eab9b82093c7934e979d2e3abc2ef94169d534c7c16c4cf58b3633d26c8cd91054d38bea0d851695a738bc01541cf839e2bb2556cad3155a2a8a752c1a3034e39b26c8c69509ba328628e82d685a30b4443d4b25964a0ecc6504cd99b2233625afc2f31d492ad65af8b80955b2b545568ee715693a9658582e715d53a8e17982e7187d3a8692490a725913a7e133838325913a6e247848d01ce515a74cc0f11bcd3a5e6ca8eaf0d2a525416b4e95845e099a153c2d703be078c1534e8f85b21a5416b87690eca147408b91ee92f325e47824e858a3a0b6a730c861020536b66d68e611ffe10a46dd4cdb8782336a73fcbb507822bb2734ce69063e0c8c75c4ddfa7ee08ec6ef8067092939e65bb857715bd143e83290d70a1d336e1da8ae2937f129c2528a6a936f26dc4e7902e922726fc28a42a185421ddc3be8cda81c7038c48949b7920e191c4db4e7581b239c606d88208c4b1d7c3124e69a89a0c7c78249b7936e3dba730c42b084a36c20dcc1b903d139760d08e269cb717b4806431f863e0ce47cd4e5782a614b42d7c75d0b5d39568378311029a05d271ec1211e9d353e720833b1e092cfe187917712c12c9659f83b51649317628989bfa1ae05fa4dbcc5d27b915864db89bf064615824dfcf93063e)) (q (ReplayFast.packedGroup 6 0x3b42378007051611443138abb04f228ea0c2d38d02d2150400f8057070e040c9ba8e6101b60374522818502460dfc11d91b70e4d06160b4854126ea291408180dd01b6152400f837f047646dc0c287f083532f345e78bc916762eda012c09f0ac61bca00fc1a9018a06a40a0801f004a01f404081c5079a007c0d481ab0b3604a20d5d20d003e06a40128085010201f40a084f91a8e245a012c141004a05ec27c8cae835306a40408085055a06ac30880c7043506ae15680c703550bd63d1882102ed06ae906801f0352021415681ab1a8e01f417a80b910410bd69068085010202e40bb8d470f4506ae15680c7241a06a404282ad1a8e01f407d8081017200ac65182ad017206a4080854108b630d403e80fb1dd2139c2808167010a007c0d5818b05ea06bc24c42f5a8261c9a156c1a9010a0fec8ea82ad05ea06a403e82c121822a3217ac401003e05dc0a88153035606a404286fb017e0ab4040807d1936117c1608511177e1874a0982f4880306ac00f81a9055a13e42a085490a96140427384010976041406e84be8ac33f1c73281a31c0512fe5218a35286912ee0d5801f03520ab427c85410a92152c28084e70802020486089648803059c1fb80ff0962114c3b5808100fa43044b382c1080224a44ca8ca30d611006040807d2182259c1608533010a01cc0768401013200ac0858e5300ea15840e1842f06ea06bc23c8c54885f39947648e03242a3f2a200c1af1ca62dbc5ba840116e50ab6217813b241a06a404282ad010204146a38860885f10bc156801f133d0bd65cf86f905ea39e43cd442f855a061c0d4801f035613e42a0850109ce4d5c0b38a45020a037c06e920d010a020452189c105161c342179413141a07f4329886112ca11e485b430386063f1a217c5651baa2f542528bd2855b06a400f81ab01fe117c25d8453055a07740a9815f02ce05444da86fb21ae3cb417a860920d2410c25f8cd8855b12ec258845f035203fc9068085003e06ac21786fb02ee04ec27a86751c2a0ab423c81e90bf31a2c1e942ad8bf20ab2345cd47138519d699993710dae526a217c4530976117c0d480ff010a020403e801f0356140490681e7085e03b45068007291233642b041e79a8e26020d4c1a9003e1d8401241a9803e4e7c012c1790a0205ca00fc0250102007c03e8085241a26b40f38d46804b007c062801f0282519c00f84f926ea1a2a00fc025028604ec0b5801f020e218490690e501be4fec0d485ef01b605bc28385c909ea03b42098e1506fe0e1c1c58299127a251c4a1867512fa2cea3decf030c023c1200fc49708c2009427a816b0276050c0b781031cc2037c0ff81fb0352430400f8dd51c2a25cc4bb80bf06fe0e1c1c582990cea2cec49e46b1813a1ac22b0c7bd1c4d0ab63a082ad11f615847798b3d215a2e1a47dc74117b2336482290470e423fa2466d3791b8d22ce82583271f211ef677f904d0f7a40923e3ceff209e0c9c7ca47a79e4636f43d38ef6804b00940b888b30212013c46686110f8d23360128171116604240278b7b21ca041c2738169119a09148db81fd0ca6524c43048cd916600940b8854102d22dec522810701be042427381ab070e031c39348b3804a05c44598245223a0dfc8db846111934dd486a865291670094273817102d215040d588b306fe0e1c88e80c721aa040c9ba80d907fa43044d088b5946a278c51b48b382e205a44c5846102064dd406f8a45070e1c9e003870da75e08fa2e7cb6717362dfc59d8b928acb40ec81e902b1dde39f4a2a8f4c87870acc6f14355a1fe3ae21a8cdc71af60cf46c64315800e2d22012c02500ee4f840814025810a447401240ad83d2328c18a402587160dfc0128085015a13b4040807d0356117c2c8859908ca441c11d820507c22f7400382c50eba36843f7835106aa1d1c1e143518fde39aa012c085223a009211fd01f202e39dc4528ee4804b021405684ed0aca0d44056816503560e2c012871b0b260f3c796879a804b13b4042920d004a0f4c6a3808100fa08fc4b289c313d100962e785f5004a263c06389e68b9f13b4040845f018e25921a8c37f010a01f40b2920d1b3a245411d838b07b607a48ef89e90b9e03ec59f83c5072e48346ea87ef06a1126604284988df32e7c8214499a53a452c59689150bd212621d2ced11dfd02b60d58511010a02040b280ed223a0e2c1d2820506fe43f437c90d702fe01d430489cf09ae2184442880b0112024c05687410a76195a056cff11d0e3bfc82780ad1c4d182682181c30f35065e042808109ae3dcc43088851016065c04e8e9715910e96042838b223a06ac28880810e4e1c6c2c9870d06fe0f3c864879b1e5a134c26b88c90c12394c03a83a510c222144058093249e29423cdc2f520963a0c77c8f91116604344f688a08e4f02141c5911d035614440b2837f21fa435c3cd84d31192182459c8e53116918267298e871dfe3c9c7ca904f0c12091c39348b58cae070c29d874716f91e6e28890d721fa0214040807d0f360f4c148861d1ca6273c7418ef91f221d1c753461da296187476d8b2c8f3743f4288879b078a3cb482182f5000e23323cdc3610df3136c45a8884847f03ec4a4818a8357142c28284ff035608fc06288fa86073bfc1248f26847f428c30684ff0a1606ac28284f307ee11e40bb814d02a2) (q (ReplayFast.packedGroup 6 0xa1404e81e9029a02041f1875f10f608ec082849721821e8c3b890a3101624c41e29183003e35ac12c814711a20ad4a09428580fa078c06c81772182208212cc4550ca1086e4d482fe83bb027406f8167122a0214081801f141227a48ef80d92876294c31785e12a09040e06f8081013a00b408181dd02a20d9c4ca825902ed077608180df010201f401681dd08f20f8c0828c9b0eb603640bb882107a607fc2f785f50bce0b920eec0df010200b407f847903ba0a1415441dd813a037c4f48081010a040c851802d01fe202c0a6893100fa007c11d849700e612c410d9413173e41a40ee421b8b4239bc10d85128207037c042808100fa0274016801f0a82059c5048a45122a27a48ef80d908f20f8c3ae875b020603641b3914310c24c4c1f983d2820705b411d847108d6294c27d84e50bc24754a098b850e19037e016946b020600b41b181430276037c86a801f09fa11bc31782c0843707ec10d85e3135d040e9c68103005a0f9404e801f052a050c09d936709fa13ac2378a3310c2095c4e08932852b00b41b14103805a481408182631ce9096609d8860813b027411fc549017d07765a38b4f275e1cca04ec09d26ea02148909357092e47542f18543056a17842ff85df254207ec4e18203010201f40ee817d075e00b400f920d0962104c48f8a6508de15bc85183e3055206bc3b8875d0b7208fc093816d193e051c6928b95139e0ddc1b882ad096e2c8a11fc1770a8213940a3823f032e09347238f191e561ab478741979f563f347e081971cc908fe11f837706e2321211fcfcd03a739941948f66828f28c43f881cf03da074c0eb8b9917062db40a38ba0832f043c202409da6ea021403e81df03ba00b400f9357214611e425881970522430416089e50b5a09b4546809d15ca05dc442846f0a8213ec272810b19464ccc0d782591ca601d4217823f06ea313212cca311ca62df456f858116e1065e042920d0bf1048631893ee821300a45b183330e1d00b601681650242007c084808523aa178412c4121805a04240fd816b003e05c4a6f85130242221404e8197010a0b0c8904197805a05c405f802d021202148ea85e1003e05940cb825983d227a45eb4197805a042404291d50bbe05ac00f817129be144c0fd807d010206042f1812109c6065c9b58517230635ac9e086bf07165384662888501124d5c24b8543138605f414883af098615bc039836f241a096403a8295054214ec9de90492006388c2628f52854331e41748a1c852b01d451893bd15bd0966101920d01da4efc9d68295055a0a8429d825916820ba458642598bfe080c25b81ed025616f405788730f561ecc3f1908f104609641fc883b24723d12156ca1d05d2335466b8c9d19161a8c19f42959462073c29d8ba717622ed42ee91c082130424162802d02e202fc084801f058200b40b28295122a27a4317943a852b042400f82c12182460c016838b06fe0a44042807d02d605c40ef809d1b3a221437e811d1a924b5412f89e70d96385414a89cf1ab90a5669f8b9f0b99042614a9109052a0424016838b02e2007c8818d49055a0414a6c8d8f05390ab614a83e106fe00b4084838b2206352412f80070eba02140b2816b02e227a40d582ad0e8e288418a42ad82ba268a14ccb1929ae352a14ac02d241a02146a381090716007c14a810529b2036414c92d514a50a660848295003e25b214ac02d02ca05ac0b8801f13d2270c1e9876d0e6e0a2e71e846e82130424884802d071648340b8837f02d6007c0848c5d02ca144c10290d70a2e020488183e10eb60a2c9ab8bdd29b20ea4a7584dd093626da145c20501da27a422a89c3249e2ba43464109805a05c4906808502ca351c08490fb0b2627a44e183d2821300b40b2816b003e05c4289837f21ae0e2c08483d3138627a40f491df0aae036438a8a528213007c309851321ae0214040871b07921e6c24c8f2d1ca653ac26a80750c822f749278bb7092e2f4c5e48aa7169100b6016816f017e00b409d8143024e04241028e60824b323c7348e7f077e14ec5aa410987160e1c1bf83af0212398424b8299129e256449c8953121624f43be88e912960d840d6894081bf07ec73040578f4e284c2148d8a805b519c0b48541003e03b4016805705220dfc9ba8a45157609bc36c8dfb034200dc00087af0f6642844118131025e0f9c190833b02163df49ea900a80af150402b801f01da0dfc1c390d51452086410b921f0bbe004c20a800701bd00b60b4854100ae007c076802d05220ad49ba8a45070e0dfc46480df94762aec36c8dfb006e4b443d587b3211e208c91c83e71e3100b60b4854100ae007c07680df07a64dd41c390d5071a291410b921f005a0a5451d8abb18c237ea06fc057003e0e1c10c8217245a178400a83db020618c406f845114c9015e02b946681bb05d40a8847d1ca9015e06e90d5003e05a402b837f020635ac9ba90c10582398406c828b116a0492145c4e509b62fc206ed20d01ba09e61c38d46804b048401241ab83be32d20c2cb7715be2dd40f6873881bb05a42a585490a82007c02b818509f613a40d5810326ea398406880dd0ab204941bf8653061e46dc940800715b62d2c5a88b5916aa2b345a941ab830a13a427d938d02d215046b6801f00ae0e0c08193751cc2036406e8a450ab204941879281071a) (ReplayFast.packedGroup 6 0xefe00f948a877b018c1dbc043010d0ec603180868753007c09c8dce8747007c70f409f813e28221d0c62b0c523d221cec1611c2d0dd66e3900b0852412a1b6d0c906d90dc638383bb15610da601f803b1ba10d9e6d28f6b1ccd0d8e85a93f724ad0d862568ae4867f21941fc43159b66420a106c0392576083217fcec90dc23c12172c07f10a90ab60af818c8553178c2ef8cba83e32c9c0f889ff15f107c60f8853b055a2bd417282a8855b0ab42348afa85f71a6c72542e5855a2bec3c082a4855b0b9486882ac85cb007c9c142ad803e19b41548af5055a38a45ed42ad803e292c3368af085532bfc8518afd003e292c0f787fd15e507c60f884a7241a292a150c2a10efa4e9a150cbab0ef22eb20c5c61903150a7e21a8ae6852b483414f829514dd0a7e38d8639241a48cc851846914be29b471783c511290a5631c918305d90a2600d8015010f007c0434287837e012c04a82b9003e033a142c76f06ba2582106c039041909e6194936e84c7005c00e808684b3017c075423d885208f2128c1df1e2d08260858208847f10245fa423d883636d20cec19d1b1908ee3ae869884571dec3be8c0a83e3129457d41e788ca1d020f0ca4308d5077680d84211b81071680f84211b8d06ae3758eb483530ae475a419d88463b920c9c51108be144a0c5c2c900ba21fa0c2c3e90592017411540d78aa2035a0b1c3971251051e3028ddd25c504862148d8c820b538498f40fb8c0a1ef206fc3431e3d031e208840f00265282062c721018718ac05f40b9820a2d5204ed07b201102160fe806f005502061db83b11c6a2b6a03ec20f22a624ea02cc6d9065a09ba016cbed0e75007e016801f00b201f40a0808101860f340e24059805a02149068d47005a01f400f814101022462016c02d018a007a02bc3291fe900b600f93750911007e00f802d00ae05444a480b900fa020404280fb020202740fd802b0316328c02c80c702e2537c37e40c786d23c0406f4059856e016204ec01f005a02e40808085013a02e40b880570a820fbc0b68549005a040407d8085010201f40a889490682007c90680ed052e51fc003825103e200ac0858ca306d21da44be8e7d1352082205cc02d018e02e49068d47024204ec0a1805710c226541bf81af08f227141ee412586fe459c8a1875d0d2626cc1ef41218bca015a05cc05702a200b44a48383131211dc410823504d1015e02b83dd003e00b405c8101010a05c404e40b9805a031c05c4107997a402c300900882070e8c49440fd9b8a093c79440bf8c024bb205cc057040a00b405c892d0172015c102802d017e365c0838175129239c205fc02d070e444c05f40db877a2d2205fc0b901b64a1c376906f070e00b402b801f017e118c1c5910307c21d7464f912720ea13dc8db9469024a2d1206dc3870172015c00f80bf09620e2c88180db28d241d42078ead236e17ac6a487f11caa049206ec6b72911036e7969136817302e40b7805707b902e602b8205005a02e4143802d01830e1c88940b980ae08140168287017205a42a5801f005a15242a0805722060f843ad80c116f6291497040c186de125c14f80c100ea06148db9075024103064e590751d5a46dc06081ab08c6244a060c17f25aa3c3400383bc817300b402b8205050e007c2a585490a82015c1b7826724924b844e58497000e01d45e78bd315e62f2436693bc80af02e40168057010a05b4080801f0139015e01680c70172015c01680c10b7646d40bc911f07ca203c6f882a908f209a43ad81e107a5030605c8057005a007c2a4854b02c613f428180c126ce483406d829f08f2095c6ce93ef000e0c5471b87c681b74b8450f842712a241d417d83331b0a2de435284a51ffd030601680b90286058c4a4850309fa15242998057120a04ec00f826308f209a44308821249228cc08382311b3a125c258870f1bf600a400389bb03521c7c18e8f94817300b4063802d0172007c0608101010a0272060c057005a02e423c808501f6020403e920d03ce0f4a05cc02d018e015c01680c100ae05ec2a485332406036401680b9020e095c24b82870962263c0a340d98a82054c0bb40c183f60a1a05cc057005a098c143409d82ba0a7202bc02d018e483402b80d901b6027413c8820813b015c0f1802d01f61f940ef8a4501fa007c9704057805a007c906805700fa0214080816502d625245088171013a0f4c6a3818a813b0f242cc8dc30ed9015e01680b906de00b400f809d02de05840a1813b017e0e1c748810708c6115c258838b07b619fc6ce80c107a64fbc1ce83a102061bb402b84f7293614a435f91b7000e2d3c5aa8adb097a2d6202bc61300ae07f4403899680af516407691b7062a001c71b805681830f242c4861a813b030400f802d070e3a4406e838b013a05d40a788cb0fca46dc18a85cd017e2e7a090cb63000e43d49b140c18fca25740b4854b01821c5c14485e90be21b744af40c1805a03043f2838707b6041c24b920d005a3a444ae81690a9214cc258810307a609e40c988cb047a00740ce82db118204820c9d3bb236e051e00385cf020b27745a5410387b648341d08193128a09e401593c7132e0bb43a1409d83fe0304490402d813a00b41ee409d847e027206fc36506d218848ce409d8206037c04e802d03ba0a144ca80df010a01f4081802d03ba)))) (q (q (ReplayFast.packedGroup 6 0x92c05f8e468ca3092c9b342a984b60aa410e456d83be120c2b6421ba7aa086a141c8c5046a0a0a313d0911501188603f8172861709ec185461f803e2afa141c28305022c7a30ec2ff1df10fae03f8083133902de05b8084806b0fac04680348c37114c24a4609803e13022fcc07f010600aa2fac0070e5117be18e92a28bcf038c24745dd8b5e1dfa2e7c01f012d092e00f824a8b7b007c52f45bb8a6e3bc2159c2b30c520234426923b016506962dd81a50346382a2ddce5d1fe116e639086010da516162c285db017d16b6a458a068b27373474380071d4a07c22c4d4471cf9161630086af230a0f9a2c0c0f715b115fe1f488ec8acb35ec6d182791b8d158e137870f06761b6228bc7450fa5143e74d8abe893f01241d84469803e33f21ecc01d002e021a1d6c10b01c50e4e086868515650c46a6d90a70621051e302814682d31e0c0b442cb8792442a152ce9f04d50a560ff8e308517047c65f4207848a2d7a0e7c58f019a31fa0e5c1830eea0f6424f90870ce20b2c86641698e161612095c205039502e622f851080db4c64919920100da059405c911d0c7219e43c7918b08c20eb415240b988d248cc8519201051601b44e3931902d6059433c863917e6197c32e878f2316483433680b91d22115c4a4804304b2118c0f490fd0a2e143ca03829102561d1c4e7838929ba3baca648207266104ae3f88b9f071224d46b940b98c721e3c8c582a50cb248341e283ad0dfe4a8430a85e304c6156c49b406d851611a490086390cbe19743c7918b246619b403691b71d22447473782ab052249546fd8a3b0b122aea036c67909721e3c152806d0516428c234923324024c640b480b9072618e432e878f23161fc492a8e6f1d220a540b7865f0cda0a4472183c50afe073c6fd86d9157628ec09580f1014e18ac9778a25031636ba1c9c46924664804145806d263205a405c9459263201b40b78169051618e432e878f231648cc336925505560a441e283931bf61b6451d8b6325e2433c0a240b98c72197433c878f2316447423083ad000e02e21d6c3c513ed01b6036867908c2480423486390cbe01b488e91b7052a19742b18077051619e424b878f23164c641b790a324660bb472183c50afe0b041d6826d09721fc45188e531686073c0f7869b274635145d0406d8c72196c32e856302ea01b414584692402197c3c7918b214648cc33680070aca46dc7488e6f0b25158e1458469240218e432f865d214648cc98c866d02c2158c7489367223a0ad414892550b02164e7088dfb147616263158df5144a093c6d84581851618e432e920108d248cc851931902c2158c88e92550acb44dc8fb8b9e8ac718e432f865d0cf21e3c8c591b7054a0f141c982c10972118492a8d0685171e3c145927505490a2e919828b078a0aaa145c6390cba196432d8679250a4804919920d01a62fd42a0949b193e2fcc3f284f509e213dc30988f71d220a2a0e2c1c5207910867d784211b4d15666e58ab91c020684731452d8f9e13e487d452b8a5a14ac30f84128aaf3bbc3058ffe898f010c359808687eb2a7c4ec8a9a84470cf480541e18cca12343118223092207842ab83f5070e09921fac5df098e0fd42ab41e18cca424c0f1848d0812088c24881e10ab219e42ef85e90bde188c0ae91b70ac60ffc851890d0aca0f841e783c51d662d8460d8ee706fe12f22b2c37f121a12f43638791173e21b43c28eb307b60dbc2f585df18361af464790cb02de22c44838857094a27645ce45639b6e19e425e83e307ba426c3c583c51d6624345b08ee7183507861c386652126088c246862303c2078c1328177012e364a0f0c665091a0e1c311826524360aec0f045598bbe3c4488e846a8aaf02c476b454ba666151455f4513806e02cc0d0800d025d143615889348367007c5384147811a4b8c0d98629056208342ba814689c70b1c75044df8092021a26ec3b9010d136e22a8b30897f0c647cd444fa09e38b40d18e8a87531c142b88416874707340f842e581de520a0dac5771afd025e172816f07460b9404b81b509b6444c069826912de393442a43a382da0b9604b84db2226034c1d180bb05c90e8e04b80bb09b606d41d4898b01a621540029136812f136c91785e30bbe262c91880d3009628b43e18c950122025c1d1867f12621374227804b09b6262c1d187c3145a024449884be8753136c91785e30bbe262c91880d3009614cc1d48a2d0f86325404880970cfe24c437d84dd09be13c42318f2d1c2a054c29684130ed2531226fc0d32462262c91785e30a6613742ef844fa1ce262c23380d30a1a1054533875b0eca19dc22784c089bb16448fa879f0a1a1d6c53343a9817606d429984db2226012c1d48387085d136e12584d58576486a25fc4631b5912f655a8a6089372dd41798a9e84970adc15d804b027612f41259187263e3a12125c4bb21ee178c25e906f057646940258141291204ec0b5849b056e02946508c1b1d660f8488485c304961dc448686a326f62d8451881cf1356336c0c187070aee137a25ec37f09770aec1ee449b857648ca149c2930a5912662fe8237846e1172244cbcd14e62f245ea8a91179d11f600f80d3100910be00f80d30fea237a207cead23d510060b892e087e736a41938d9e87df0a749b88dac87cb078c0bb425584aa21721efc3350809) (ReplayFast.packedGroup 6 0x531c05684551abd02b630080ad1a8505a60f9816908a6350a159c5411c2905a60f98d691aca349c15981f31a4e35940528d690b52169c1c98d2d0e3e531c433888b0f3a34441cd836102d2110c2698caa87370e6c22183e989a6329a1cdc0a10c6a16942d385a322fe32dc666915d14f50e4e0f983e8856734ac8cf839283e735a46b286010b5218a4985883d104a1ecc3ed888703e60acc68082b113a64b8c1798642856735a46b285a9261620e443394c703e634b421a80a50b4a168c532859b0b0e16446668b35195a1c8425784b11a3e33241cd8acb17fa0ad46ca941883e7117c2d4930b1072219ca638827299618046a881f31a0a13d467c80370566348c4c585a926162094443883d0fda18a414882b52956190c68982eb10f107ce2d4930b107a1f6c0f984f519f10fa622a8d26874b16a42d391be873718fc0558ad0846b02342d485a5297a08d2012c52108fe104401280048727115469642358b4a168ca6040ada98620cc9ae409f800e4b6a04dc09b013d01ae035823501590e2e20a848b10150d6e087902a86ab007c069808300fe281211ed137047a3fe42118db085bf275433d42bd86de53da146cec11d8a1544763413d827a0a3474583251f350a3619382de851703c445e427986b20e6a124cfbb1dde092478f424f88423eea126d1a709a63d52125c065076d091e2bb81ed225643ac945422d86320cc472c421986663a2a0d3c96b051d066e4df8a6909522eaa09ac4431661005600a8023018903f600a80fc820b25ac3fd40fd80463b2a075c17b01061fea062cedf11f102e668c8fcc816711642e4401780920efa004c01f126d000603680bf048a000400480170166402ca649121008e007c8519183015e098c26e8105194102be1228c1b152e1a8c5b44017848a000400494a3016605ac05c8e530186333c0b88cc3002e13b40008009294605c400f806d21fa02ba061c01f018502e60008245001205ac0b880b3017e0314a518cc301fa012425a801702ba007c0698555026a0cec60a86972192435c09193370c82150c1ad84ed23c6243c04d80e301d5005e122815d002e107c05c9430826b0914000800902e205742aa816b017e0314a5180b3096a330c0cd8247002e007c09a8ef50a36126c0368c6a8337001c74988a5103200f419e8f210fb24454099810d1e1e04d61bf90d681fb09140008009294605ac05f80c5016612d4024817102ba001c00f80fd1d26229440c803d067a3c843ec911502660434787855521924cdc0cd893681fb03f4230824500020024a518cc302ba005c20f943081fb091c00080092946091400f9507034e03f416082ed05b20af207ec009000209140b580bf018a528ca8380370bc6178405984b5003e18ec07e8135051a098c61241a780120004122816b017e031401b815d2946005c02e824703ea53742ff80b3096a0fa47298eb9021a0e4c099871f0f6e0e943c9808d08b23baa09ac38d072e0d5207ec001001218eca83816b017e03140038c15058a0684146918903e103161228e73223a2c3a05fc245000200240b8816b02ba02fc73b841b1d0502fe0598245000200240b88007017e03f4661904920963a444718feb018a3d4a07ec001017e010c1fb80b3048a00240b8815d003e106c043901f002e017c74888e3140e0b5c19d80c380da306a05fc001048a057405f8cc30836005a05fc24500020024023803f01660fdc05f817102ba001c00f83f91036208c84787bf0f66030c28985ad29c203f420d8f25209248e47a940fd9e36407491c8f468187249471140bf8bfe18542f640b3848a00040ae800929be005c66180b308365322059c24500020024a6f8cc302e205ac0ae8007003e183427985051c2a0e94036838b1b7e1fbc8c18cf5165e1af42d880af957e1304a1840179a523b92004c2452826447400480012826011c122815d2542475489085e3010e017c00b8fab1f9a34940b68a091cca0a2c97d8f66802f0914000815d049a3c6478d8f2b08363a740b68a091c8e0a2c97d8f0e8013504c122800109764482000c1a7017e030c8db80fd1b8a3b346cc803b014a001c12283e71036208c3ee87bf0f6602bc9bd91a5253e35ec8af801701660004004800d05ce0bcc09a8df50642175c6d1822d06824f52057c3e7103a222440f889110461ecc40d87dd0076001c12285b904f2430c42683231af60bcc17485d71b4643dc05785e3001241bc1a0822c81fb46dc0d38d99017e030c12280fd07ce206c84787f72472366c15a9367245a086410b85e115c200549918564834f030c05f803b000e46dc12280f1049e092c9bd922d034e0ad47948f09113a0f9a0d3c24f01e2069c72380071d9a06847948d6f07cd092e12791b7018602fc07881a71c8e001c1258ecd1e5209e619d87210b09092e01d8f2907ce206c41187f70f664b449888f091e3a0ad489f838d072e09e478741a78076001c12291a526ce3ca49bd83e7104620743d9888925a200049888f091e3a0ad476690c3034e19c475584551e3d02fe05f80c3a36e0914061824f223a3c62061d1b7048a44746d840bfa36e091405f824b1d9a030c6b886511af5092e8db82451d2235c2061c0bf000e46dc1228d71009a03f494f937b11c61c840618d9a817f001c8db8245225e093c0268e911e2a3ca410b929f11c64dec78487210c56)) (q (ReplayFast.packedGroup 6 0x2c5a08dc01f0d76080434887310e6a1cdc1b0811b08de0a1419f847103421f141c941a18d221cdc1b0811b08de08043988735050a0cfc23881a106ba4c641c9428587924ad208dc4ff0e6a1a441e4873107360a14189811b0ece05da1cdc3a50d220f2418980230e6e157c1cd43a58d22183439a82010f2d0e6e30683610402230c9a0839308d90e56226846c86c30f241b0439385de13021b0c691220a0c4c1e78dce867f230c22288ee825b0a5c0968e7c856738940bb425582c20632001c00322dd09360018a38846b000c94d41f3800624aa0edc00303b50796001875883b3000c44141c7800622020d0c7350e621dba0b4c16f02da09aa080c9c908dd02b60e38caf03be0d548a940418c4e129c2548c04804b007c53f400d8a561042005c0071331000e0058d5b020200340128003008202b468d8d5304aa140c67d40ad815a3422080c00b0202356a012c025001904062748040804b002c6ad804102de33ec01284e91aa500960568d09297e209c40f827080070034056800b000600946ad8d390b2a337c68480650202010c305948b02da034c048824519f605c40158d1b0216286a056c0ad0019056e13481118e223ad2056c0250b2a056c22b8cfb1a8600fc056400d804a0cfc697400b8b2a0094006800b007e115c6a180ad83ca3592049c19f0261002e697800d004a118401284650a9a16a422d800b0a8e14c42019089297d0036012800d03420034020811109ee05a42ce8d2b012620e441380ad0726345a0b4c02508ca118c2ce400d8082003427b8cfa801b33ec0b484290b2a00946a98cdf0202034c012804b1206000c01285a90b4a169c22b82711036209442384cb001a042c21d802b00ca34d20b4cd0902b7173c01240038006356c20d81f2800735940018d2f0b2a00940ec810102d2180c6a18439107a20d43ed8799046a0e94686806302e233f41db8d1b02b634220ecc1d903e7000c6974169804a115c2ca4093804a115c0b48d32812302440498a088007000c005c041004a1184279852e8007000c697802508c2002c4258837004a11942a685a908b6151c20185308017000c01280410b5216942d394bf09961324006800b0bb617642038829106e1104126850b03e61672126c025034333c423085aa8007106c001881b108e52fc12640038b4a169c0d084cb0992000c2ea83f883430684126cd5b046b53340ecc41d19bd068620e8d5b19be16544248799074a21443ed80250202343467e817100c6342468d83b70c16056e1228d14804b07642ca845502b643f467582350b4a168c6af824d0342068c2bd886310ce211c40f94bf07ce07642ca8d3d004a355a126c24d19f633ac11a803b0b5216942d385a3034615ec431886b10ce1e543df881f26ba1744670840683b30acc2c8815a8343093467d415b8b4a168c1b081d9166a0934675815b0342068c67d415b82b60e520d0c5950b4a168c2d48361195a11fc11a84550b4a168c2d38cb71a6e106c2a08d5882b716942d181d906c22cd467581a1034608d41fb80410d361d3c3a48a6502b633348d1889282b716942d181d906c22cd42d48cad0b2a33ac11a803b02b61d5c3a484b1095e2b2c66480ab05e619cc1758bfd126a079461d8d031a420ad46ca43618b0e0d821cac24d19d608d401d8cf303ca33fa1b0c395241a19b40ec824d0b2a08d467585a90b4a169c2d184af16522af4055836107360f9c6fa881b0bb6211c2648cf7034635421cdc3950b2a12bc1f44395803e0e521b0c24d06c233aa1cac5950566110c260436199fe068c6b142b3846a0fdc23741d985661654257819f0b4a168c0ec84550b1e167c6648ccd1aca33ac11a803b0c7e0d846a141d98b2a0acc25884af049a08d41fb85a50b4632bc237848308fe110c6648acb05e62e8c0ec8355047907662d28595056612c42d18443159612bc6648421090609340e683af033e33ac11a803b00821a6c0ad87570eaa1d3c0ec87490a66202c0c78c990a7e332c37188a7115e203444b83951c7e0bac34f862b1c890ace15985a50b4616a4656824d0b2a11543f942b38b4a168c2d48cad046a0fdc2c7846e849b09343648040849b0e6c2ca804109ee140c211824d08fe0aca126c5950736010427b8503049a108c30484490f3d108e87e84218b4a169c2d18ca7088632da126c595049a10842118443194d108e25c8594849b165425c85a30b521654257804109ee0e6c2d28cad2502324426c8503214e321c90680d3084616bca43824c884701042d485a30d721aec62f8cb11dce32ca210c5a90b4a169c2d18cb7096632921cdc4550b290e4e020876720ca16a42d285a70b4613dc2819281214e32dc2568ca4846b33ac697859508be114c020850b1abe33ec11a8d4286c3530c84f92be8223142c02040ad8d1204442684041815a33ac020833f88c216520b4c4391a4d01060b48595015a35a40208ce51a6634b4a5d81f388ae349a020c361003e05a42ca81f31ac60e4c67c80971a0a010419f439382d2358c2ca803f067f079419f41f39ad20e4c01f81f31ac90e4e1b0801f1aca35a40f9804119f6025c6844361815a33aa19fc4571a8107ce303833f298d07960f2843882d316540568d6908c611546778ce519ce10e441c8825104e206c8578ce3299613c467440ad8b2a35a46b28169007618041fc881f10ce) (q (ReplayFast.packedGroup 6 0x62619984be822b40c477686f520650146028830081f325ac742403d822a3f3422f846108a600f47018fb31cca13cc7e3803703463f0408794d5072500f673281151f9a117c279846108a63e7407c803d038e06220e4c1471f8d06267028fb51f863f240878188838f118470181151f9a117c279846108a603e43028f9d1cca071c4f08fb10a3e08320e3c1151f9a117c279860d08c2114c07c8e651f3a071c19b8325006e043c0e88fc707263d840e48f9e83a33994192860d0ab2068c7b281c98236428c68c41c79cca00dc30282110fb227bc4f589e081f303e476241158d36118408a829113163e7208ac4531f96117c7e684611cca3f1c7d9871f0c02045444687b11c06068c01b92be831b00dc0c4c1a3072503e6732810f1f3a3b1c6ec89a71d8200dc1c940db893e000205cc01f01a502d600f80d30bbe17a411b408187620002013d0a3016a19b400389ff003e11ec0138b550a76009c0038081169a02e40138007003e296c4ff8b5503de02d4336847b19ba12ac3fe8b4b0d4603e41bf83dd01b60ebc20681f081f3001c0138081169a02d4336801f19ba27fc5aa8a5b095607bc23d874b01f241845ad932924c20dbc06d81f081f31d443a6874b000e009c0408b4d016a007c52d89ff16aa3ac443988ab10de19b423d824d017341845ad4081816a007c003802714b627fc5aa866d095607bc23d80b901021c1c3848b5b16a61e1417d8630810302e404083d5016a007c003802714b627fc5aa8eb110de20343368cdd095607bc23d87791dae071c337864f1c961d4c5a7831d0722365205cc081016a007c003802714b627fc5aa8eb110de2034336847b1dae0bb43a586c50d8e2d445a591d9017206244b88b5281030e3405a866d003e3374013800701020ed407c40b9804e001c05a866d003e11ec3638b4b0e961afc52d89ff16aa3ac443988ab10de33740f780b9220a2d6c35183b503e60dbc37440b9871a21bc0f7808106fe07ca013c01f13fe001c05a82f314fe19b423d8ed71a8e0bb45398377055a2a1435183c903e2127437488b1114e21dc400802714ea0dfc8ee8151017206341074027800e1b1c7738a7720e60f1c0fb818f07ba0be4939835304aa07440e4856f004d127600380b505e6007c4ff8a7f0cda14ec23d43c9800e02d4179801f055a2a14539866d08f60ddc4ff93a314fd0ab600380b505e6007c539866d08f627fc53f878520c20f8c53b837f035a29d207cd10516b502d600380b500da2d5a05ac06d003e02d44ff93d2816b001c05a806d214603e46058bd506ee0f1c0f883c92746303207cc00700da442460290a318160ab45f080f90937007c54042ad86fe0f7205ac06d000e02d40f891052146302c5f48c0d055a2f54773837f17c10ab600f800717d202d40f89105181a428c6058bd51dce2f843518377130a0bb476b8a8123ba126c05c934f245a095a05cc2ad0171126e1ee81bf222602bc12b40b580da007c85180071dae11ec5f48a810936301424e84a3095e14ec05a44af800e2a044c38983214611ec1b7837707c646b43c28c0c893b2fec1ff898c8937067c24d40b5800e2a040f589871306428c23d8c0509461dec2df8873115602d41f18785181a2eec32a40b5a14611ec003837f016a2f8224dd10905de0f4a220c441043235e2220cd83268a35d221dc52d157d10e629b8eb08773054469843b78ce238aa145c00713b5086e003828a81730914036801f19ba02be1f1878521460f74036801f226602bc05c92a11a92452c000821b06bd0eae00f819a86bf3b5c1e2844c8437007c66788f104c6130410d40b9815e428c1ee806d003e44cc220835f078a0eac1cb80b886bf110405790a307ba0d7c1d5843b0772365415a8e528757448421c435f875602be1f187850eb61d7485183dd00da007c899914322ea05440bb83b7088202bc0cd835e88830f8c3ae83dd00da007c22083c50936450c8ba91fb0bd6098c189449b87ba01b422083c507c61e14851801f089210ec226c4bd121a3acc7738b608883007c76b43b980da007c89988f106be0f8c3af83b907ba11041e28449010e011c7294449803e29e2220c01f224213043c343ab803e29e41ee435f87c61d74036913306be0eaa1dbc063003e4a8427d8d490d2247ec274854304c60edc4ca91ed0ad2307400380e9167a01042609034815f0f8c3ae917522861e14851806d003e44cc057835f2192526c1d58497081e2afa1afc3dd00da007c89983c506be02e68908d950982001c24e8786815f007c8fd85df015e2a5c1bb80b88877394c8ea8d4d000110e609e80071b710eae8ba90c92286007ca4d92490756098c67e83130f7217ac3c3851523f6108e26d84c081b7108c1f187850eba0f74851913329ee0f1c0038b5516b62d245ac80db03de1a8c8ba815121920504a4d817716a214cc3628e4a88470f8c3c290a322660f7400f8a6d14d229bc52f842314c6075c52494f71c11108e1e283c714b648dc524412182423b72210c05f09290fa608d8d18874b1f5c2ed90ba87373f747f18fdb1d9e0d7601e835c872723643d592be86c31a9c0da8acf0ae62b521aec9df0fb244543e88847067a1fa4267857521550cfe241825884330cc410c406b80ce01aa142ca7324e22f4a113cec721ea3ea2100c319044e247204ac0952361068603a8b1b0a6e) (ReplayFast.packedGroup 6 0x139c6e68e2d1c4200c419a8683021e04ca06bc0d70856387206bc07306de14cc22f84531c56389c70c817b06de184402a907d0522142c27a8e2d1c4206fc300871f1c16035c4808df283830cd42808dcc826713e47138133222a228445d8e2a837f14cc34d86e1062d06e615480131cb503b60768c052356009a076c3f301da07c48828c0d0eee16cc0138bd5003e06e40388a81008203640f7927117ee21bc406926d07ba37c460583af078e1d743fe86c517d22f8411a81af270e0be45e182cd1e0d03b624d81b9004e428c1c383dd1be2302c11583af0eb61e14606871310e622ac076854117ee2f54351928c81db16cc07680410e2621bc42d8873105a0e1c0f689851f8a1f2c0df80731e162ffc68583a923f202a49988432837f43745ea837317c106e6851853b1815069e6c4848127bd04f609e84bb0666132a0c8c2111c7102ae2bb865501564a2a0c7c01f073904fe00f807101a60aca09cc537242245842dd412b924e24a2080c0571d1639b41918e5880af015c7ba833b1f35015e190805680e306fc25e81bf29ee04fc080821d0bbe007c88e813901a605bc0b5816100e21f24502806f047901c609f8139037e063c00f8097020208742f08161032205ac0b783cd00e204aa0c8c1c103720b0c28e81a680e3040488e807100d208f2038c01b02c204fc080821d0bc2007c04b911d0cfe06e403881912451063e0df8101027204fc00f818f079607540b7816b02c2126488e809705860a5411e4499837e0f2c16280cd037d0756a7b81bf8202009a0dbd151228504061c38139027e53dc080851d24360f8c0e081bf036e0f1c3af852705b609ac89f890108dd040608081bf243504061ee810103aa480409c813f13fe07040db842f04d624c44e4899108d904060ea94f7027204fc917898b0bbe0f740e081b7085e040487386670479040600f8097020107560ea921a86d712bc1b541d5893204e4a7b83c702d248bc2f181d4893353dc0db816d02d248bc2ef893b04d10ece23f846e8747007c24642af855e51121cdc3b307450cfe052839a81ff03fc19f414f829e188223bc1f50afd0d9e23b8498842308441b344d7800e27ca04fc033013d040e0ef8102816b0e0c05a41998ade0662016c7850059061630c818489330e0c24c44d1803e152a0c5c007031504860908ef883ff07fc54644cf87a64a0459e44cb863a0cd471944bf9cca3b2419e8fcc89773a2c7cd831b027912761b084a905c9119e0698497157e110c24e83fb08cd127622181950b623b8c1fe8466870b0e140c4849d1bcd1286541837314e90bc617889ff17590bc617884bf09962ed457684cf171a12845d884bb29e601d2250c4bf15da133c5c684cb176a0a444ad89570cda1e3c25090d2899f465c5b5801f14da0bac0368bb08997460c178cb5900da0bc45d844c99bbe333a250d20d14da125c2509099172d0bc600f82f0897f325c01344bd819a148a25dc01f14d912e604b8e6c896b0f141ee44b386620cac73644afa2ce1b5432344ad82de08f224fc1891b0203c474c849d863a375a226c44d0185042683a8108891b001c52b4485a6063eda240c1891b1111ee9e680d30bcd039e073848b03c210521d8c0d307621302210c6d111cd02de85a80b71151101e009801f280e243a1f9c387004d03e64c78143104204ec07c43a3830643621cdc1270ade068c1d14061803e44241ee94a300c20bf47ef84c108c20e6c31c42fd892e288a146c17107b9068638f8601066a0bf2030c06108a606841f98049093906860308473040a1da43af848509020fec23088c308be12b4879842108d2528c37b868114563fcc7058fd91fe23f5c78a8629261607d430c805d106a1e843cc87cd080e180428c8ff509fe142c1468feb24c63a940d0442180c211841cdc2c505d90186030845b140201241cd89d5010d0e6e030839b08b611ea1cdc06107360814024846508b62804770848d1d7e144426b842087370184024820509fe142c279860d0a0a116c500840d03c24b0ca4d8769040a531475f877f0bba17dc39f92d480c301840a0d4a307b901861fd86790282018427f84e70a0239b424f845903e60914257839a8963283476a44af800e0b141e8c01f008105062a480618092127c2218459040a12bc00b808712fe01843af914d11860f445de85c71fe212c40a0926289632cbc7f544af893e116410284af05f701fc17d44af9cda073400382c5034a07c224fc0491402127690d808688f712342a0842183c24b0a11bc01f046d10366bb848f0d1e1a44128420b800e082a1e1d2451acd0abe15783c287e7019421043c98982111c24a43b181c6186a1c9c61707c90e460ca891a86a711a400043178df6289a180c10f07bd0bee4e48820855b05449b9428d851a0ab47d183310636264c76942ad86420cb419b8f67107e3b22146ce651cda0cac18b8e41107e396212ac0010a1e4d7a11bc00700810846197832d1d1507260fe806309be097401e850b09be091422f804908c213d42298f9d12ce380c0e48a8d0581072637d8fc5042207249238fb51f923f0c2a88c00839307247d9421185fe0a34600420f87fa376a09ac13509810836106934f01e237dc1938dd8841b0fcc6c141f79902273462d89d10ca907ce1628026801b121c00641d18cba52420e3c33706723a2a0d5c3590355))))) (q (q (q (ReplayFast.packedGroup 6 0x41745d28b7907022e2c095857117020ed43da4149804e03745d989ff175605245bc81d717160f142e1414993fe0eaa06ec149004e0f3c06e4149a20a007c4ff82f1175614ec5bc8a6b054249c4437880d15d6009c2cc942921360b2c380837f17160e6c5c04133a7b603c470e412d80823872092c29d25c204cc0a4816d015e04cca3f812525c20a740b6812d037e0a5c099947f024a01047ff93f921e9052685180b5846e1e143b8813322660894020801f053a4b8405a94f707ba0f1c1d782490292067a124c00701da14cc03a8dfd14e62f4c5ec8285179605b405691eb1c5207bc439886f07aa1c1c2b78bcd179222ac20b864f0d8e093205ac007026644cc122947f024a007c14e853325c205b4096814900ea3ffc124829709ae1f5c40480b506f207c45398bd30d8e07ac3948e4a849304cca3f8125037f06fc1ee4149826651fc0928331066a052418d82971f0a28fc7c5860f07d108de2a9829c844b1e3c16f41258cf20dbc00f92e1024a11a48998237000202d40cd419f82da04b2092c29706de007c14e92e1226605b409683311da90106020829d003e4b8409980b52136010c1de8087214601b41ee91e70002017c09282b9078a1d7c16d844c80830a74970816d008204b61128e7c808304b433c801f000e27fc020412d804e0914099947f25c20a7400f816d0122010c067819f01a601fc015810b025a4b8400f80d3053a0244021802700fe00ac085947f0cf2001c07694f507be16847c24225883239ca0fbc3bd049106fe970829d008e007c0698007037e024415d8011080e0aac7c2802b01da042c20294f4837f06fc15a92e108d2011c00f80b504c6328406141bfa5c20a74003817128fe16847c2867908e203b4a7a84e506b60f7a0a4c29d25c20cb40a440b5853a4b840b8947f03ee25b412c8225016a06fc7c24259853a4b840b8826503ee25b423580b50582026c8f5827f059e157450441f7853a4b840b8909b003e034c970808300fe02f4015810b019a19e4122829d02e251fc0b6829104b20aec14b91331be21d6c13a8f85043207da13ac01f01a60a7427d84e9126a27e4a7a82e52009096614e828d25c1089614e81d189f611c205ac29d08e202d427d8f84816b4b8414e801f08d6026c04181710d3643bc0e880b50612455c1b382c10586111423482591365074600f80d325c2020c03f829d08d6026c015810b0cf205c4a3f816d2266428c90d83c50c5e0844160846903a207dc35183351cfa4f942538ad683ef0a74970817128fe05b400f8ed51ffe0f7c73e41d1803e074419a8ed526b2307a0e8c01f1cfa4f942538ad8837f007c06992e1008e01fc14e846b013600ac08584710cf20854234816d052214cc8f587c10616114411285830b1a2afc73e833507be53d463c81f7163904b614b85571cfa0cc4096413388020a72083c5f1060e0a3a001c1830e0e000a077c133037e09841ee8133078a0ad415d81bf04c2426c89994f708d20a4402381fb20a2007c8518df100fe1d743ad875f24f60b6408381d100560c347858f9b03aa3d6c7e68f2b209e0844164834306c203bc6108c11185253cc58141d588b213e428388d102ed07460fd802302760bd427c8f5b0c563a2c7958e2d089e0b2401b8e44820f04cc0df807f056a0aec14881fb20a207448058107286620841b48def1eb5041e828813308d206fc13082bb056a53dc899909b214637c43b8875d24f6011c03f81fb03a200ac80587a3020e1d7c16c801f078a0ebc81e84c110420bd42a081d50ade115427283a104ea121c128830f0d02407c1b483f9103611dc795427583d212541ff827483ab11bc28a8483023907462348133056a06fc6f8875f05b21d7493d875b0ee2428c00f83c505760ebc130909b226653dc10a81fb03a20ffc0ea8497098211fc8f4846f0c6e15bc11f827582fa007c1088275145e049c25b904b04ef14ec599427580e614cc115c5b7243a21ca108caad143a0baca7741d583aa40f41828abe83a307440eac991250507461e484930c3e40f20dfc4690002011c8518087003e460c00e805f024a06fc1ee82b503a106fe2348047010e017c0928065003a460c00f90a3000205c40df94e103a30f14650844c837f44241f0875d193e2e7c8254133a6d606fc37d913308d2412c00387ef216a007c09941c1800e03b20dfd36b08d2007c85191e70eba450c099d133000e03b4020903d1f9a3cac2608ccf091a4e6409982eb094237f2099ca7117720d2433140d7892e066c0e8899a81130ad446840518df60bc2007c00f1c060e1c88e400f86de0f7404481331c46003c71684f31c42447406b8d7104ba37a430890a307d201d46fc83430a720142044c00f1c5a13cc71085051c4e142c6e68133223a035c6b8825d1bd20dbc308805520fa0a44122832d063601846fc82b50d220fa41888e2b1be61a54a2d862b05924a5c04487eb0fce1e843ef8b911c264ccc23981bf08a6100c70c41bf9c4e388c70e87890b6a0edc61f408984ee09d4044838d08424ad2007c61100aa04cc71180d71ae20dbc83e82910d361b840df86fb00c201d415a83351c5637cc6e686010a0e13d47138e210e3e1a0c007413389fe139c71684f90a0238840e08e271b9a1a0c308805520fa0a44715895511760edc44d8e1d108e114c69d8e1881af035c711850109fe) (ReplayFast.packedGroup 6 0xf7c7d190af1036211c266851910461ea43df803100e60fb434d8405025e015c0dc8f1503ea016c3c980a700f64dfc1378245018e0e04046847f1fb1029e053838101ee3f7a0c9cff30d36049c13880730986064c14242718d36262c14884f929123fc438f827108c2114c705818d1fb109c600f8fdf0cf2415c2c0424b80c2007c2d6423f8a0e13f47f5933d125e3f7c7e9823f049501465208050847f011403284551406057c7ec890312d6382c79f823f07ce3fca11fc38d103502fe7f98603003e02fc7fa837b217e09c205fc007003e027c1c58ed321ea24d42598299048a02fc50b8fa30d22009c11f827b165509ce0b58fa2813f007c04b8ed31fe6180c1fb809f04de092e0b68a06813f09cc003809f0bf636ac122824a87170e2c4d2438d904a423c00388790c5a0b242398eaf1e290e2e0668b648703007c70580971cda181c857881d11120dee003846308ae3fc47ec92d91fe509c613890af09723b4a1bcc11f14110da6570907c86cf00f406b4105808a0412020c043291601021adc071120646c2191c32327690d2630683e88687011ca4541b984b606e21a0c64d21390cb670c8e131bd237cc003907e864706c46dd4255a56e023c73e419b892e09ac12a819a862739dc1928f828503355473e4229916a0b0414092e8844b0fec5fa420b887a41c20fec5412969069e00f87ba81472644051419d8a9e5204469857315dd0666314893f2621055e00e81570a5505e60ce8ef8822b415c06e40b19fbe1c8481e408f9ffe0c240078501011e0e1c88e90fb0b860bc428585070e823f7c08a80710a762852047c50b207a141c81a850b1dfa023c391871f1fc1023e7ef8fbb065e1aac45187a506f5003e7ff8309001e023c28580b10a023f14819850709ea40b481386831dfa05e481886a911461f6c9a89033206218047768333041505e60479033204e1a0c7e28e1b000e05e47768333119d05e64808312816305bc817808f811e1b7c299850b1dfa13d429980b1070e14a2058c5070f9e0e1c5cf408f84520bc41c3822905e202c4047853300e2142c02984f50a0e1f3c33c8ea1073e08940cc8178811f02c404780b10dce08bc11880710a1614cc0fe826b0c220ad489287f90cf23ad428387cf1042112c1128b39073d02c6285853300a6035c031815f016208bc19181a7211a280c4a48a3486470bb407c40b1803e0c8c058848c8647142c0af80d700a6069c50181ff12920b02114c50b0a6627f2047c61104d500ce13582f0801f0c247ff83231e3e142c00785330066023c46a8026806740ec285903d001e3bbc29980330572387497187d10fae211c44884f520561a0c1968229255a3e2a114ceef207a40ec1488e1d25c61f5444487d10fba045c51a8507061a40d41a08147116e40842eb8229259d0cb635485072069023e37d8efd04ca0bc2019c2911dde0b047a69359065a05ac6dd805b0066174c047845b20410cb681e8fbb0df63bf4491400f81ae184491782b5224a3c7c6dd800f20763d3491c808b0fd61ec400543239ffe0c8c285903c86470c8c0b7902e86471a6c7ff850106421bec77e8fc512463bb2190c0d711b90c4e819902d2062386c3678f4a86133ffc555935f048a036c7ff4107820e3794189423f86b24a720d0c1431405035e33c801f0c22185402a898b29ee426c29684f906420f74077814126a2035a0a0c3091daa050419a8fc68283140474340d7864203bc308861500aa13e428084e7206a003c81d8e7d2056068c0d08fba80ab007c02a81fb030e11a4000814101ae19e455f89d500fe3afc09d814d0d6505060a0902e83ab1bb411f88c329e1050633c81410c22185402a81fb0646005c032921b1be21f2c9a8875f0046075475f846d0822272406c43238c2218544c5909b29ee007c29683210df6050402a81fb08d20f7425a935123aa07541f187cb08da0e543ae8023088e2724225845d193e2afc146830d165e1c647dc414193160ad40a043218c22475429684f30a0a142c27f898b0c2a01540fd909b29ee486ca7193510cf2007c35990a30f962344223843b205e066481a40ad80e202b213fc27f1cf908968da8597003e0c84118806f04490c860bd91b50b2e007c13580970642089475084f509e211c2112c6fb13aa124c84d8224864309ac119832123d6426c4c583ee864308bc0bd801f01a63abc75a84910142208218bc1471f650c46022816b02da007c06989c909061fea0d3c6fb1dfa069c03a430b82d611e2184c46709390c1600f835f01850b669ca82d885c72c943b142df8e96392a166cc5b18b22a7421c8c568597007c06982e2856700e4434418d821e0632154c53524e10a764b582c0852f0e1c2fc8172852b001c869428f80e205ca146c0d9139d0a1677d8fde84ff3bbc81e902b06ba40d213ac01f04a909668f5823f1d590016002838a849324440004225800e089211bd2c3223e199a112c4a31dfa12320e7c01f1da904c63df8130837f368c20e8f82833f4ddc66782d909821d7c2e5414987262cda095c49308ae1252055c1eb0e2643ac05540dd93fe2eac09582f10a7603745d989ff1756052409582f1033e0dbc5bc86a312d22e2c1ee83c50381067e4ff8bab01ba2ecc0a4812b05e22eec5bc4149804e325c575412b81ba2ecc4ff8bab004e0524575859b039e03341e68cd320c6)) (q (ReplayFast.packedGroup 6 0x1cc31283ff011210c2046cc5b01563202044c3ff1daa14cc415882f10a621d42a08c8d285a0fd203dc05f02e201540238469003e098c10b806d06a60f7415a80af19422d7202fc05f07ba017c02a8047003e0984a6f861529460d0c13185e3126e0f843ae8c9f0ab5017e8518055008e11a400f805f26d60984a7082630002328403683b9078a0f3c226405f802201541f28a2f008e007c069806d226605dc40583e3029a1e8c3af805f20fa0224023801f00aa0f940369133145e202c0bb814d01a61e8c1f1875f121e11a4046832100f502369c283c880f7007c06981251d7e4cca02fc0d30bbe184411b83c91db20fba02ac04708d205b40b588f3000201b402a808726ce0874641830b00be0ad42f182d713660c1202ac06d11e60ebc0b5816d00e2007c04b815f024e011c23480d300fe01ec1fb80551202117c85184530c22262c27a84970126067c4b3813b0f9627540469133078a028c1d8817d07fe426c6f88771012b007c0398211012a10b441788750b6e49c41b04095965e12dc13b408d8526395a03dc07f02d605b400f8097008e034c046807b08e211ac27889c900561fec2458157082101ee479807b08d202340b5816d0df63adc00f815f18da0ffc03f806d075e01c404b812701a601cc24b80f905f611bc2b784f1001a24c40be83eb226637c43b8875d0f0a449c10884b704ee08aa03dc01f011a01fc4798097008e538c74b850908e21b240b5816d003e034c03d409380fe01b4479816b003e025c0af804708d2034c9ff836506d60c1c3ae83971406150c17d879f014502360b5812500fe01b400f80d313aa44cc26083110c2e125203dc9c901fe1fea02dd24904c9015e15580ec809b19e406e4041837e3df2018c2bb0182004623c82bb222600c412e91110bc20aac0268011003e010407783a705b2397c6fe86a30919010615d926d222500c615d91110bbe444c00f804d012e07ec13480310176236a018c2ed019e32549a685e5048500be235850508d9002e01f80a51fe6002c769802f1fa60b1401382450a19002e0208fa3014e015c7f88ff3007e00bc7e980311b5651a42e084551fb2023400380950f66002a02bc0411f4600fc01780a5006215bc02b8e6d00b605ac049846e80b701047d18ff3007e01ec7fa871f0ade1d0402b8e6d003e3c5402d800102d629bc0788daa80b700bc7e9803f00f63fd42f988230f52016c0208fa3007609141308e8d1b5501ee02b8e6d00b601047d1802f02de537ca34405b805e3f4c01f80a51fe63b4c157807b1b56094c02d407b80ae39b4020827280af3fcc01f80a500ae0abc162833e80af015c7fa80411f463fcc01f802f1fa60f9c41187b329be086c6d540579fe600fc0178fd3014a15bc093846f034a131479f86350142073434d80c70e3e1d042be854f164245fc2b1402f807e02947f98031003e01846d5845f1fe200bc0e68ea500ae3fd43a0871f01e2296202bc03f0062117c7f884531fb200bc736805709e63f9a02bc0a5031a0a444c583c2805f00c42298fd908be3fc401f80611b5600bc7f9800701e2242403d8ed2807f00c47058457006200fc2308fd2807f015c01f809f1cd900fe79f80411f463fcc01f8899103a222440d908f0c063f64018800706f64cc443c8ff505920ba478a89351a1e3b4a04ac603107a223c0d34093a67209ba03dc01f012e382c314931103321ecc7f3888f09ee22dc7fa405b926a3b4a02bc0bf006101061b783dc806300c402083c30cf20b1403d404180ae018400f805b048a010202dc057008601847e980311da63f7c00f8205125e0494020809100ca05b40158e6d02e23e8c90084b309a204dc7f3852101ce047202bcff30062015c133805a80af19e402b937f0cf236ac0188ed3000e09ac82b80ed0ffe3724314845b1fb101ee82b80ec80b719e402bc115147a00c61ee801f0062382c04b80571fa6016c7fa94df26fd015e0188e0b1fbe007c030911d131632a433c8dab048a415c15b8f1501ee3cfc16482f7152a3a5c7eb40319fbe00c40b5937f0a023bea018c0311fea537c9bf8fdf00623fd4a6f8dab01e639b4052801f0cf2415c28281a5039a2952018ce6d0d3600c402d8fe71fa6447403d805706fa435a02dce6d215e208c3ed809305222064769809500b63e8c13092fb1eea19e482b81b90002037203dcfdf003e01ea04ac3f726fd024e1fb937f1cda42bc41187bf003e016c7d1936b1fe63b4c19e872905360f0c0498094818f39b40308fd3018e17d476940c780b63e8c03080470c2a09840b885e3077e39b40188fe71fa61a6c97d8f7502461554a0e405b9cda01847e990af10460cd4087805b1fe2031c1c081a30261031e0308fd3215e20744448ff31fbe0a2c7f8405b821e016c063410f9cda01847e990af10461f6c26b8ed2818f018473680311fce13944978fde80b7016c0638e6c80b701847e983810076016c0b6810f047e3dd2087c36f0d36290495e85ee818f3fcc00380611fa642bc40e8889103e216441187b31036209497d8f7500623f9c1c0803b092e0dbc34d801f08aa3f64314930b011a4cc495f9347087e11cc336871d0a9e4e4c8e093371fd6290428c853c80f7415c07a8679154900c60188dab014e01ec7d140a7808e05c4130824a80f700c46d5806106023f4a02dc6011fe500c60c9810f1fa6) (q (ReplayFast.packedGroup 6 0xf3456f407b80f6030a04ac6a3116222fc28b913c80f701b40c98027079a0f3c1e281f9027201ec06082e9011501ee85181b50d46025417480d31dce01ec1bf80d322660d8c04d81f5013d0256351810b1dce02fc1bf913306c6029c04a81f58a6e25a209cd0a3036a1a8c1bb82f305ce081c6168ee7184e07ac17382f3214606d43b9837f03ea44cc61c8ea30aee04e20c9c027032601b406e83cd05f9064e036819283eb15045644193a146009c1e783c504a207e41bf90a305e21a8c10e80dd22660d8c0fa94f3032625a217ecadd05d6039a17dc4531662182217bc60902490bd6186830f003a4c52169c92905a625820e9c1d31bc107de002824503ed0b667e38fcd1cca3f041ae8ec8807750cc81e401f803e00ea112c01f14f902e605c8224820b02e4082419b803e066a083c0b9020d075605c81d484b302e412c429781720a5a166c0b90bf10abe05c89bc829302e40a442ab803e1272154c0b915a50a6e00f9398816f02e405b4293803e0bf2145c01f15810a1600f84a0850702e4206427781720e4a139c01f076109c600f84b084c7007c2114135803e04d2130c01f06c1097600f835a84a3007c1af424b803e10ea11fc0b9050503ae05c80ea846f007c244422b81720bd210fc0b904a1087600f8b608437007c6fe42178172259a108c01f1cbd081600f8e2e83f7007c31941f9803e3aca0fac01f10d9074e00f8c728397007c60d41bf81721dfa0dac01f1219069e05c867c834b02e43fd419f803e23c20ccc0b913f5065e05c89208327007c1f8418b81720d320c2c01f0dc9060605c88f482af02e44754141803e524209bc0b911bd04c605c88c2825f02e4410412381721f2a08ec0b90f45045600f88e4821f007c470410b803e2a2a07fc01f153903de00f8aa881e7007c551402b817200aa077c01f14b9039e00f8a4881c7007c54240d7803e29ca069c01f156d033e00f8a76818f007c53140c1803e293205fc01f151102ee00f8a868157007c54c40a7803e2a4a051c01f1589027e00f8ac68137007c5684097803e29a204ac01f151d024e00f8a4e811b007c537408b803e2952044c01f15ad01ee00f8aae80bf007c56c405d803e2a5202ac01f15a9011e0ce8ba911a62e8a01ac50b007900467418e73083639da002c05f02e211a403d8df10eba450c3c2875b0ee246ac9369201243601fc2998055008e007c0698011000a1a6c30784ff09f613a410f94e307d2245c4fc82a7078a15042388211092e017404482e516720d8401a82eb0d8a308a044cfc71d0e0c6c7ca405d80ea313c01a85b710e622ac71d40358cc60d82002c04700f6486c02f8171002211a46f8875d22861e14936920100aa007c04480ef006a017419a831d011a0b6419a81df24020914049803b078a0c3c18685eb285611cc6e68e471d12392431592390116062c3f58e770f4200149858e7a811b0ad41b48e5880bb01ec9008047243603bc01a805f02e2004402a846906ce39941948fab215e206c8478f131f96380c7b392391e720ad41b4403b891a1a8c72f40358112007c03d846900be05c490d803500ba0ad416c8df10eba450c1e2830d2856042c18785f10bd6085486b82f9240246ac76a926d00ea00443c28771075e0914299805501a601cc01d83f701ae08942b68433105620bc4068875059a436c6338aa1055231c201dc17105b2007c76a853300e6150428a92c30ade084409285b7090621cc4168431086610147238e49065a00ec045818480bb017c0b8846900f6480400f804724360da416c8dfc806b0224046807b240246ac00f8ed500be05c490d801100aa011c23480d300ba39f472c8dcd1c8e3a2473984c1090e120c0fc803b08e6038c73b8e7b021600d202ec0d300ba4bec7c584c1075a1012046c07b2356480402f8055008e007c06980d709ce0944260405d9ffe383478c8f7d201213042438483006e07d408684731ff23ff401ac05d0069022602f8089021601ec900817102ce0d5490d8df10f0a007c0698a0907d60f4c07782b508d21d748a18d9d008e01fc0c0875f05ba00443b891ab24da14cc02a821101263b5404a808d1bf23c3c7cc8e591e6a00dc00c9238811b007c0fc8097163a02345524097803e01cc04b8aa915362a7452781b5150e0d140e54097a4e207bc175887310e22c0460f8c13105a43a40e188ad080a10ca04ac07b240211a402a805f02e2486c6f8875d228628246ce80ef0126022408e8367032d02364e8808c8127074c19a831d1cb1022602a805f02e201ec90d84691be21d748a18a092402059c1aa8785003e034c1f583d301de0a5c04482b50eb61d7c04d8637042a011c03f818102fa0b740088771075e46ac93680930bfa18941ff809707ee0d9c521845f02820cd42a08094812f11a403d8df12436017c0b383550f0a007c0698a0907d60f4c15a81710eb61d7c02a8297013618dc10a80930bfa18941ff926d0eba450c90091ab05ba084400887710a6601cc235849708de15bc115409380f6486c02f817108d237c43ae9143141236743af91ab2402007c2f58092811301ec90d805f02ce0d546f88785003e034c50483eb07a60ad40b8875b0ebe026c31b821508d21d748a18d9d2356480404485fd012708ec96284e707920492044c07b235637c402f8469003e480476a926d00ea05c43ae91430a66) (ReplayFast.packedGroup 6 0x172200bc01708ca19e42e4845b0092020e0438a010c3d005e33c80830166005c30f827723d6124ca36845907f6110c09483ab02920c0c9b082aa8107005c0178fc501f63ebc17f808d1f6611d41588ac30fc23f32023c0351f96369c04180471f66012404480ad0cba0502056d31b264e47dc1454089811211642e4861e8113005c8f5807a808f369c7e5803501063ecc7e5803508b619c47648459007309147ce8e031f8e00e438192011f9a02b42e4850b0ac2011a041cec90106091406d4083800e020c37d8679030e19c466a84a70111020e30280830f5903ae30282b28107181444787db028a142c732403d807a03ac764845b08b2380c7e3808302da3992041c71f067a020a075c4ff1f9900f627f8fcd09ce05b4732803d08ca03ac764833d01da3ec45618dfe81db3e7445240eb9c3a1214761403d82da0124236803d048a07dc00b83d910be11ec149403d89fe0b6201acda7007a05b46d38fcb0392099401a86fb1f8a117c230845301d60bc417f808d062e022a075c1c90001039e032850b09e618341f2867503aa3ba2026c26b04ae0132072c5cf04ad038e0a68176818f0f9406340e1885606c2006c1e30019035e038818e81a7275403d40d1848a09d2067c1cd0b2503261dd88fe818f053c075400d80d2003205bc6db016d029624b824a80d708c403540838c0a431c1d291f280fb0b0416982288063119427f8740804b109c2c4833b26fd00860138387004e49b40368479000e00940138021226638a4018807108fa0364146828f06aa03a411b4031804201d40038027004a38a45e486c707ae03b406b913317a612ac5ec81f1225600c4299800722662f4c07680d7095644ac437885b004e00947148541007e492411b8b31081e10d409a91f917a100c643988ab10de14ec824866f049900861ee802505da009c0039133004214cc01f87ef0462054c07c86b28043001c0128027004230246038e290d462f7c5f38373078e3f347e284fb09d2133c7e34021800e03b4012802700fa00c401093ab208600fc3048263046203a46ca924902a6439c08286b2804301f4018800701da1df41d78025004e00fc1e88221045e16dc43988711006227c0108be3010615045fc86cd029649bc18e83568107009c6f8800707a20ebc012872b0e0a30042c3923d0c1240d2010c77d0b6e21cc45586a300421d2c71d407d800e03b4012802701c6303c7588e2910e62f9445586c706e60b82018c56f004a0bb401380070aee07c403880ad029e0294018934d0376032413582650332282411980e907a2104c304878709fe04b2012c027000e034c299920122660f746f88479214603b41d183af0eb6084414d807d04d601cc03f816701060f4401281f1078e0d540ab821b019e034438380210ade02b405281851bd6318c1124021a35e0082012c00701da44cc14d83af004901f68998007004e4804076829b08f20f741d790a301a614cc002807d03e20096012821b04221c4c438889f0aee0e8c00f872f227a19c416f407d804e09a485192010746001c076847900e2179403e8d490436007c0638fcc81a7009c06991b5223e09ac13489952592262c11e40d3804e0914003800500da03b410d913308f2428c00f829b074614ec7e28ef92096031c49a83b90a16400a067c0071866033a063c007050a0dcc1758bb8808f07ec2528046804b07b40f580248187454c0b991e90239025e38c8fbd1ec60ca473240958886085a046ce031c9e388a045cfc7209e1b848214047894e022a01fc265000a09a200dd4ad0341002603d8027001209b413d801b014a0ae406181d3171e00fa00dc0470cf203741d58009011a011c013807b04f609b400d8de1171e009c03d827b0266415c06980e5015d011e013807b001209ec13684971bc22e3c17c90a305e2030c06e80ef02ba011c5d780e10a6614dc2aa8ba0808f009c03d800904f609b424b8de1171e006c85182f1008e2e245718577225621dc04a80d306de02ba023d0a305e20024136802700f609ec24b8de10d4605741508b8f05f21c1c783880d11721cac09a8046811b009c03d827b04da025c073808d0416031a077c009092e009c03d827b04da37845c7801b0016034c07785e52406058a077c02700f6002413d80e587b60dfc16940e195de0e3c5d740d380f6050c5018117211a047411c837f036d030e913807a8013006c03d80270186429487c80e50342002416081b9000a480a004c0c30cf201ec06190a508c2077c01380cb08c6115c74b80091082011c65c8390818701ec6ca819f0186009c74b8609024a3d34160807b058e001c22d8465204240d40ce8af68187447405340bfa32e3aa459583dc814f01ec6ca8e9705ed006e03d802701c209f46ca90a5033e01ec070802704fa006c07e88cb214a365474b860905120c8c09285010bc901ee036807b014e009c64b918303f2072c05f80dd05d6034c07340bf804e072c8c181f9017e0dfc64b80a700f60ba4173800101164a748c383c1147902fe03d83dc814f01b405f807b2212030c75180a6818701ec0138c97230607e40e580c30182034e1e0800a818701ec01381cb230607e41ee836f192e428c0da80bf2746081a05fc07b2146009c17880ef017e2d9c03680dd0956072c1ee8c9723060dbc56e81f922560f042bb8877012902fe03d9108813f)))) (q (q (ReplayFast.packedGroup 6 0x18f43378235006e48ac34392d1021a1eac3fb91fd10f900f600c8021007a460c07b403d8006006403680930042015c068824701fe465c1e280bb05d2486c2de401980ae0bac010803d0032460c60f4019807a006403d406d992e008200cc021192e486c1e2803d0006015c06882eb1602304c2bb8018807b008403a83cf007a325c02b800300da2c842b98c77011e37c43ae923d0b1631944218c6e811f008403a83cf016a01b601e802100ae000c2bb807500da0bcc04f406d804200f42b78c97000615dc7148b11232e2c4c38383d5038607bc02b877d1be21d743ad923d0b162c540368b1680eb0084059826d192e465c02b80d12306486c1798de0807b00840478075007a02a403ccc9700f102a61798056811f460c01040759c5200f6010803d00ea460c62a4075807a008403a8c97162101d6010800300ae440401e80a9137221c444f90e910de0b1c0f7877d01a2465c851921b189601d41d78707011e4a2c39690cd21521b0c360909c8153015c1798b6e807b008401e80a9230602d602b82f316f902a6010803d192e015c05482f315bd02a601e8021232e000c02b82c701a200641798b7080334404438889f21d221bc40681ef0efa4a2c39688ad219a48ac054810d00324c92047c80d0efa4a2c383922b0e5a08d41dd80d4807b031401091970006015c8808873105a0344003926d1be2486c1c3807520da1b1c09185330a82492401e82b505720b3c49486630d3602d4207814902ae023a05ac0b11c3a03c405a83f7086500f61c38231025e37c43af824505b636540f1803d01620a5c00293e50412361a06ad0cd0d4244b43428340818b0e1c01f40ad878a486a03cc009035d01961e29197243601ea02bc139000e015c001806501de01e406f80db078a0f340938295025101e6001800700ae0194077921b01be036c03d9197024e0a5464b812880cb001c8c180568007052c08280f3023a0414032836f213631f40568b1b00f2000c62f80f31be20f741e28c5905d630646678d95026a08c41368c7b102620c4097923d01b231c47568e0f23f102b615e806480f303cc0f58c971635000e07980d5020a193c032836f018a316403c94f71636426c63e82e30eea000c6288e290159000e383818307aa000c1a5834703b62fba001c70707aa07940018815068a48aa08ec2f316ed03168cb80ac80cb019403cc10516ee0bcc0794065870e02b403c800717a60314032813502e60474109820e80f301946d380f300f22dda09ac0071be241b45e940c580ca369c079807916ee001c6f88bd30ebe050c09d80c501590196851806502da03cc03a810500ca14cc03980d10a8231a432588b1102e10c48cc82eb07fe317c60c91eb029204d40038073005e0fdc0028bd3044e33d484d865680cb01d47e289b101b20014032812f03fe240c6f682c117a501967e28073005e0fdc0328c168297001c5e9400383d6000a068c85f027102ce05982c2817f10a47d5406d8c9e035446386cd02fa07642b58845053d015672083351e0901361118e72806311841fb80310612119405f84ff0a02139c13f4031817e059c026845b08ca118427f80310526124402a816d02e2052a02ac07b00aa0a940b0404d809e118422d80bf004202f427f816700da03441498153009a04cc16a82670356394c09c406d852601b424881e102e20b348c680d305aa52344eb81fc82cf118423287ce82c3235c0e2871f03b9020e027819680d303c424f906f0881017e22180b080ab015425384a900d1015602f84a500a901b60368082814f01b4053415780da0bea00fc06d003d054e036819a81bb01b406e414f80da07020a6c06d04e5052e036827081a301b4068414980da098a09ac06d0269029603680a4828301b4172413f80da2bc209cc06d039d04ce03683aa825b01b4335412980da2c72093c06d18b5026e036809a820b01b463c40fb80da311202fc06d00bd0176036805c81f301b461640ef80da3202076c06d187d03ae0368b0a81bf01b44e640db80da2742034c06d19ad012e0368c468057037c2e7804b02c205ac09d89490056036c042806904ce01ec16b82dd050e4c7a06fc0df070e469206fc16f0a16142427b80df02d636b4237800d267211fc133944305ba01ea06fc16b01b7142c25640bf813a262a019c257006502e61ac82f48167027415f4047808e08f2058c06d0c1102b6036938901e5027626a807b056e0aec78885df0bc63aa405f83e1035e1d7ca58408f8f8e3582026c5cf009a361c056404d8522173c093809d26be095481d808f02de13ac135804d20ce40ac03d8e971d5a09ec3b38f8b2172080483a80de811f40ec2e7935f011e17ec3eb88910c16049c12a903d02de09ac026906700f60ccc74b8ead050e1484058944f205502762e78501013a19c4056c16f0099028e07b80f30126433407f408d80223aec1c4408b86da429a044ce9700f5011e756807a807b078c03380f9240500e61628020805f3eac00bcda7000a369c7e58035007a3eec023802f08b600bc00b8fc508b2107c29c853b1d923ebc01c92010952172430f80a3088a102405c402f802e0914044802f1f8a0bfc0468fb3056203aa044c67901121194024861f1402078409f80ad01ce105404580b30cc202e2059c61f212653140ef818b0ace06fc8ae82aa815b09dc247408988ca) (q (ReplayFast.packedGroup 6 0x282a022c02f04060044135826706b236740298117008a0182026c02104060044135826706b208a416082cf02c500be03f802700a2019c0158691009a00bc00892250bca0c3a03fc02f009a019c10180111d2a4ad4912802080cf000c01780110406019c005833912f1019e0338027005e000c033807900e201040268011016609ec8c18b8f28d1019e026802f0022080c74a826704620234846897b0341014601783dc809b01ec0268051008200441018267141e08f2028c2030022000c026802f04ce283c4e540458a3a19fa017c02f008a42341cb80511b2a010408b801102863284757823c80a300bc022804d00c2014403d4061a0de17ac6ce824300ce19fa028c0110406099a026c011040609ac03d4045805e010400890dc8077010486e402f802200ec348802f055a05d2017c03b008a00bc1bf92b4808b00ec348811b0022080c13582570a920ab414780088077000c02680070022080c49a825306a100be1e28020802301cc001803b00220144022802b00fe028c017832b00c101fe00380871269014601d800300222c62022c0110076000c101817f02d64162008c051002213dc02285090ece4a04020802b022e00ec055825d120601c40599477085d0046001803b0022018419b805109e613fc00382030a0a01fc230845b27ca3a047418e891d0e39f473d87250c8a16d42a8857880ff0b1406740118076000c03f809b00220cdc00540118182004204dc17100ff00ec1ee4051813600ec001807300a20184195816b002d014604d80410076001c00180870156240c0d0816b126a01fc7038050815700ec1018038813700ec046c00300f3071c005403b8406023401d807907ee000c039850b02d60624017407982be05ac03c403b811a026c22d8461040600ec05584ff000613cc2e68281083e0c4c0248eb70cea087c849409b8406023401d80ab0006021c28280ad0136114c6e68e89281e051c73d409b815a023401d82030156141427f800327ca17346e6940f050203d42da8187013502b6046803b040602ac28284f3000e000c19280ad08a637e47c7940f031a3e22056c003064a023401d82030156141400380871f3218140a287d90f6237e4a07884f050100ee00182031ca602b40468003010e02fc064846108ca00ec06e838321ae144201dc03b067a4f92064c0ad0406008451a838706fe112205fc171015b02b4046800300e60fdc01782190157428c1a4408d800e021c49a80ab040605ac0018171017e0234060c38702b902fe055816502e205ac1018021017e1a442a1890f098e28d460e92b507060f6205fc0ab02d6001c0438935009b013400140ab800e021c0558935000601cc01783191ef902b604a80028157080c055815f00f301e4049802080f3045c0228041025e10bc03180788157001c0438935000601cc01783311ce5028e0018073005e0cac18c8f6c812b080c1168cec8127240c14e4087a146000c12282030002018c0438045015e0dfc94e802700bb05ac1bf9183232e000c17a825f1a92394a02cd197003d012e02c8028803f01ec8d590a300ba012c00f405d817e01ec056805c803f3104049801e80bb428c049801f00ba008200fc04b003d017603d805d1be21d7400191ab192e024c62180ed18822c2450e86a3035e0be4864922b2936204461b88ab11f901768518c2f009630ac8d5807a803f007c624404b8a76007c049809500f602b4618805d070e0f741d780031be21d6c3ae804b1d6221bc40681ad185205440d7815905f2432486d8c3d1e16161c0978569023e0a5a04ac093003e001c5e340938f0a37c403d405d803e01ec055800703660f3c50c401f803e017400381b280bb007c02e807b192e03040568003021612940eb401f803e024c64b80071789024e00f8093192e053a049c09510e622ac04940958a763ac2049c53b003e000c35186e906de53dc010401f83de1ddc03d801f161a03ac255813f0a7649c443988ab012623f405186e9160a1afc3a586c706de2c0c06481590ade15c4583878d2496134c26c8041062a025410986ff041d0326438889f0eee01ec7a0872a803f15dc0f7877700f6000c00f814f01f61a8c90d83c501f2075c07a80c8803f000c2bb81ef09564404a798871113e1c6c03d80d5003e1a8c06840d5878215dc3bb872b0e96001c03d80a3178a03460568c2e817f001c5e040bb858e4b3a05ac649016211b457283c5016501e61cc836b211901a65f58d8e80830104010405f899202c2020c05f0082460c281803102de0f74143913302da000c0a1816901ca184c03d807902123a3a02fd1832146140c0b783dd078a0f8c899807109d605b4001804102d2095c019800900f208141c2823b00d20832020c5490082173c28084fd08e201d42378005028602c4223848302760aa2020c5cf0a0213f4238807508de01c40b780030a0600140a180b100be00a43878041088e120c1978a03146609bc1cc8dd28153015425f40a38a76392a04fc1c71a9d024e3518002811f369c05f8fc480ab086402a404180521c3c18e804080eb0ecc058403d807a00a2036c1910005019636c80290636010202bc13d000500f672886d8803319a4074812a800727fc010918300da0084032801901ee015c0688003012644ac437880d0aee00f408a810f0efa001c07f80a303060eec1b8862b096e) (ReplayFast.packedGroup 6 0x6400f801b002200c451a83db06fe01f200fce530005006e00180110012028c03f80671ca643c403d8083010e1514058401980060044004800502e20f640b5815d012a0dfc028401180120064002801b008201ec001911d0022025415a80ac8037000c00c80050012447401e807b192602b200cd0a3001200640a18041019e0bc40408032803302a400140098012486a008d46906ea0cbc04740098012010400880c50032001410a823d0076114c15a92cd013a050c1574019818a004400480410286001c0b5815f00c6024c1154011801201040628011042a4b3415a801b015a13d42714011818a002400880410286028c27a84e3015a0ae400f401180de01040a1816b02be024c5018181034a0444271802e8013486c0088009003213cc0118213042a00148518349007200ec229802905de1ad40588131043e1252014c009214600641a48011056a084c10a802904b602e403580348073002485180190692004415a8005015a056c03583cf0069002690d80230032004410a809d000a428c15a83e9047a02b4035815b00720024177912280731cdc01ac3db054500a6008800502f6008e90d80190022008c274825b09fe084c10a809d000a428c15a83e909f602fc23880291bf628ec36c8abb10820b240d180d08053428c27d84ff00ea0bbc2e292d500f20a8a011c019002213fc001809d000a09a4011804b03a213fc99c84fb08dd008e00c8011000a09a427f8003042a428c15a83e90222019200cc3870022001400c817a80370ad40028269047a492475a83c502a900661c380110426085404e800504d2006427c84e7004600a4059806d0036036c11f928100d602d4a6892030925006e008809d003208540118a43005202cc050863500da13e400282690176006c01c810301a6069a014c3c500220ad401180190006001401480ad00a6093c0e280a5066a0952014c011013a006400182130046001413485e50186023405280968047486c00882b5000a084c04e9133018602c200cc011000600141348005007a150492440178106510c0274015810602c2008c3870022000c1358073002a010c00c801700aa061c04d401980220494011804c802b09ac0088015003213fc28280e313ea0b3200cc26b002a01cc00b80550005005601f82c1058a0044092804d08d611c402d86231d5e533c22184fb0a4a015c0de947703d100461c3801108c209ac0088049007e428c16282c113aa0054517801909e60d244f880ab09c644cc0a64019800609ac039801100aa00d200ac00304d601cc008803509fe0152008c26b007e00540218011012a016c05e80b703520f72008c26b002a024423182cd0a9202c4066845700460064008909b032a050417582610021008e2a0805a802b00fc00189d50046011404a933908de015427784e3002a031a011c2c5007e017c27d846f267200a41e28003058202ec06492b50045017e001803f13aa0b0413590ef00ae28d402f80550051017e04c86231d5e121c1bc894d061a035402f404d81ae013400e40519ca6435c18680511469025604a8005047903462628a24811f023c00280448053011400280288097012c020823c818301fc06c80c08137183427f846108b6035c073828305250136212809a8047034418d804c803f008c00f40dba44a007a02ec05d003d006600c801e800f001c0bc407b858e01ea06cc157003d035e0038eee81ab0b1c08340d384b2007a00ac015003d03460038e40819f001c30e40cb89ba007a064d3e3003d0306003869c817f0a9c00f40b99b22007a056ce97003d02ae168801e8147001c090409b800e3b7204ac0070711023616392d2810f3ab400f4083999e007a03fc00716c501e6163812c80d70b1c0694067800e287a030c0071b0d017e1a7801e80a7365400f404f85ba007a026c0071d7101160038ec8807308cc00f402f859e007a013c27d003d00760038ef8803708bc00f4011800e3bfa007c1a31c89002611e80751b59001e01c8007001201040138011001e02f4165400f8072001c0048041028601ec013801104060b0413e81368013000c00380090129001e01c8027000e00240088203001e00ac00182531199003e003800304a60072003c0070036000a003c00f0006001c0158041005d001e001800f000e002449a8ebc801f00e402280bd019600c40268461006211942e483f70266003a026c011032d011610182c107ee00e406e80090006013402090a305e2011413d8cd1035e36fc51882050956003c229805e809b000c10182c10022011413e804d09fe0ff40cb404d80124baa022c03900f500ee9da80e106464ed420f8db4807300441018a46803700241018299001600ac00d402f84060044004802f119a10a40048f7d064e402a017c0091165008e16082cf02260b4200ec0090022300a00dc31f0013006c0088203003a095c8998479004e53dc004401d803600bc008801d009e00c4013807b232e02e407e837f211a065a00ec01b0046007401340238036008c01383db0022080c1e285e500f9008e10181f2803b00441018a350076423200dc01d005e080c008826b04ce000c01c8031003601e468e80230105006e06b80b300d6006a01cc203007200760178203002209ac133873d008a0074026803100a31194288401d84f20d6427f83491a3a1bc4377801d0816))) (q (ReplayFast.packedGroup 3 0x4400590f70bbe027488e8005008208f4001800d28d201ec06d80690166009c038867f0dfa00b45c7400b80120044003911d000a003400181010ac600940dc807b0106036c04380b10a8a022c2704007801a000c0088009058a003c020816b00e2028c003800b00f6079c230845b01b609245c7400f801a000c04f800a801b002400c800d223a0ad40078041011208f2007c00d056a002488e809d00320a4403d80a7015a02540928a3b15761b646fd85c10c5600dc0078840801b0064004801b0082028c00384f51afa000406e807b00c2003400b401b80320044004807b003e006c003807721e202b44ba80168037) (q (ReplayFast.packedGroup 2 0x1c004807b000600ac00087e5010e27fc060400180060dfc8519183001201ec02c805d02e227fc000801d146214ec1784003801201ec8998003120a021c060400387c61d7c004807b000602bc0a180ca800f002400680b3000e001488e800b0286010411e807b004e003c0008d7d02320212007c009000e) (ReplayFast.packedGroup 1 0x42428c004800700f6460c6a48001000a469488e929f0fca179402380130a92090400a84368003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36259 : (runProg 6 (evenMask 217) (s36259,get4 s36259 0) p36259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h52 h76 h88 h90 h96 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36259 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,Z7754,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4507,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),Z5410,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2546 49),Z6978,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3771,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1057,Z4796,Z1057,Z1057⟩,⟨Z2006,(R Z5585 u90 90),Z2006,Z2006⟩,⟨Z2912,(R (R Z7160 u52 52) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z392,Z4040,Z392,Z392⟩,⟨Z1259,(R Z5088 u90 90),Z1259,Z1259⟩,⟨(R u106 Z2177 106),Z6195,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3124,Z7289,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),Z4300,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 Z1427 96),Z5244,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2375 106),Z6751,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3292 127),Z7601,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R (R Z7800 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z917,Z4686,Z917,Z917⟩,⟨(R u36 Z1825 36),Z5431,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2635 113),(R (R Z7024 u52 52) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1087 24),(R Z4821 u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2039,Z5704,Z2039,Z2039⟩,⟨Z2976,Z7197,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1294,(R Z5114 u90 90),Z1294,Z1294⟩,⟨Z2217,Z6503,Z2217,Z2217⟩,⟨Z3195,(R (R Z7385 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z688,Z4324,Z688,Z688⟩,⟨Z1483,Z5302,Z1483,Z1483⟩,⟨Z2401,Z6814,Z2401,Z2401⟩,⟨Z3326,Z7639,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R (R Z7837 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z967,Z4724,Z967,Z967⟩,⟨Z1897,Z5504,Z1897,Z1897⟩,⟨Z2771,(R (R Z7050 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u102 Z286 102),Z3879,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4881,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2081 u100 100),Z5859,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3019 63),Z7230,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4206,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1341,Z5190,Z1341,Z1341⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6615,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R Z3228 u118 118),(R Z7442 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z716,(R Z4392 u90 90),Z716,Z716⟩,⟨Z1519,Z5323,Z1519,Z1519⟩,⟨Z2491,(R (R Z6878 u52 52) u116 116),Z2491,Z2491⟩,⟨Z3451,(R (R Z7675 u52 52) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1010,Z4771,Z1010,Z1010⟩,⟨(R u102 Z1963 102),(R Z5563 u90 90),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2846 127),Z7111,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3993 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1183 24),Z5060,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2125,(R (R Z6020 u52 52) u116 116),Z2125,Z2125⟩,⟨Z3087,Z7256,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z594 76),Z4252,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1376,Z5210,Z1376,Z1376⟩,⟨Z2338,(R (R Z6692 u52 52) u116 116),Z2338,Z2338⟩,⟨(R u127 Z3251 127),Z7570,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4424,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5349,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2526 113),Z6912,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3501,(R Z7716 u118 118),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R (R (R Z7766 u52 52) u116 116) u118 118),(R u1 Z8 1)⟩,⟨Z885,Z4628,Z885,Z885⟩,⟨Z1808,Z5414,Z1808,Z1808⟩,⟨(R u49 Z2550 49),Z6987,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨Z1071,Z4800,Z1071,Z1071⟩,⟨Z2013,Z5639,Z2013,Z2013⟩,⟨(R u49 Z2932 49),(R (R (R Z7170 u52 52) u116 116) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4048,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1277,Z5098,Z1277,Z1277⟩,⟨(R u106 Z2181 106),(R (R Z6223 u52 52) u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3140 63),(R (R Z7304 u52 52) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4304,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1438 96),Z5254,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2380 106),Z6759,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3296 127),(R (R Z7609 u52 52) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7819,(R u65 Z32 65)⟩,⟨Z939,Z4696,Z939,Z939⟩,⟨(R u36 Z1833 36),Z5442,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2706 49),Z7033,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z258,Z3859,Z258,Z258⟩,⟨(R u24 Z1091 24),(R Z4825 u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u36 Z2049 36),Z5825,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2986 u42 42),Z7201,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z465,Z4180,Z465,Z465⟩,⟨Z1298,Z5168,Z1298,Z1298⟩,⟨Z2236,Z6543,Z2236,Z2236⟩,⟨Z3199,(R (R (R Z7395 u52 52) u116 116) u118 118),Z3199,Z3199⟩⟩,⟨⟨Z692,Z4350,Z692,Z692⟩,⟨(R Z1496 u95 95),Z5306,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6828,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,Z7648,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,(R (R (R Z7846 u52 52) u116 116) u118 118),(R u65 Z65 65)⟩,⟨Z972,Z4751,Z972,Z972⟩,⟨(R u102 Z1905 102),Z5508,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2779 u38 38),(R (R Z7079 u52 52) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3885,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1130 24),Z4892,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2104 u42 42),Z5863,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3031 63),(R (R Z7235 u52 52) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4232,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1350,(R Z5194 u90 90),Z1350,Z1350⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6639,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u63 Z3235 63),Z7467,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4406 u90 90),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u96 Z1530 96),(R Z5327 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2502 u80 80),Z6884,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3458,(R Z7683 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1021 u88 88) u116 116),Z4780,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u102 Z1972 102),(R Z5573 u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2852 127),Z7121,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3998,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1189 24),Z5069,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u106 Z2165 106),Z6079,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3095 u52 52),Z7267,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4260 u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1390 u95 95),Z5219,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2344,(R (R Z6707 u52 52) u116 116),Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z7576 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4456,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5360,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6929 u52 52) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3521,Z7723,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7776,(R u1 Z18 1)⟩,⟨Z889,Z4638,Z889,Z889⟩,⟨(R Z1813 u100 100),(R Z5418 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2577 113),Z7000,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,Z4808,Z1076,Z1076⟩,⟨Z2027,Z5683,Z2027,Z2027⟩,⟨(R u113 Z2947 113),Z7179,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R Z5102 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2185 106),Z6311,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 Z3163 127),Z7331,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4308,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1469,Z5286,Z1469,Z1469⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6763,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z7624 u52 52) u116 116),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3658,(R Z7825 u118 118),(R u1 Z37 1)⟩,⟨Z949,Z4710,Z949,Z949⟩,⟨(R (R u36 Z1843 36) u52 52),Z5453,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u113 Z2739 113),Z7038,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3863,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1095,Z4836,Z1095,Z1095⟩,⟨(R u102 Z2060 102),Z5833,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2991 u42 42),Z7218,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4188,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1302,Z5180,Z1302,Z1302⟩,⟨Z2241,(R (R Z6560 u52 52) u116 116),Z2241,Z2241⟩,⟨Z3210,Z7417,Z3210,Z3210⟩⟩,⟨⟨Z696,Z4358,Z696,Z696⟩,⟨Z1505,Z5310,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6845 u52 52) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,Z7661,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R (R (R Z7852 u52 52) u116 116) u118 118),(R u65 Z69 65)⟩,⟨(R u24 Z981 24),Z4763,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1923,(R Z5517 u90 90),Z1923,Z1923⟩,⟨(R u63 Z2815 63),Z7097,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3915,Z300,Z300⟩,⟨Z1168,Z4898,Z1168,Z1168⟩,⟨Z2109,Z5867,Z2109,Z2109⟩,⟨(R u127 Z3051 127),Z7243,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4240,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1363,Z5202,Z1363,Z1363⟩,⟨Z2300,Z6659,Z2300,Z2300⟩,⟨(R u63 Z3240 63),Z7478,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4411 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u96 Z1542 96),(R Z5335 u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2509 49),Z6900,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,Z7692,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨Z1031,Z4784,Z1031,Z1031⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5577 u90 90),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u24 Z2875 24),Z7132,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u24 Z365 24),Z4018,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1198 24),Z5073,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u106 Z2169 106),Z6131,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3110,(R Z7276 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u76 Z611 76),Z4268,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1396,(R Z5223 u90 90),Z1396,Z1396⟩,⟨Z2351,(R (R Z6728 u52 52) u116 116),Z2351,Z2351⟩,⟨Z3264,Z7583,Z3264,Z3264⟩⟩,⟨⟨Z811,Z4468,Z811,Z811⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5395,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6941,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3546,(R (R Z7727 u52 52) u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7788 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R Z912 u90 90),Z4676,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u36 Z1819 36),(R Z5427 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2610 49),(R (R Z7013 u52 52) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1082,Z4812,Z1082,Z1082⟩,⟨(R u36 Z2035 36),Z5698,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2961,Z7190,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),(R Z4136 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1290,(R Z5110 u90 90),Z1290,Z1290⟩,⟨Z2189,(R (R Z6440 u52 52) u116 116),Z2189,Z2189⟩,⟨Z3175,(R (R Z7359 u52 52) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),(R Z4316 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1479,Z5291,Z1479,Z1479⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6776 u52 52) u116 116),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3320,(R (R (R Z7630 u52 52) u116 116) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,Z7829,(R u1 Z41 1)⟩,⟨Z960,Z4715,Z960,Z960⟩,⟨(R Z1892 u38 38),Z5496,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2755,Z7043,Z2755,Z2755⟩⟩,⟨⟨(R u102 Z277 102),Z3873,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1110,Z4847,Z1110,Z1110⟩,⟨(R u102 Z2070 102),Z5854,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u106 Z3005 106),(R (R Z7224 u52 52) u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4198 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1306,Z5185,Z1306,Z1306⟩,⟨(R u36 Z2250 36),(R (R Z6591 u52 52) u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3224 u118 118),(R (R Z7431 u52 52) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z704,(R Z4371 u90 90),Z704,Z704⟩,⟨Z1509,Z5314,Z1509,Z1509⟩,⟨Z2476,Z6865,Z2476,Z2476⟩,⟨Z3415,Z7669,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z88,Z88⟩,⟨(R Z994 u52 52),Z4767,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u102 Z1955 102),(R Z5528 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2834 127),(R (R Z7104 u52 52) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3982,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4902,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u106 Z2115 106),Z5871,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),Z7252,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4246,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1369,Z5206,Z1369,Z1369⟩,⟨Z2327,Z6675,Z2327,Z2327⟩,⟨(R u63 Z3247 63),(R (R (R Z7486 u52 52) u116 116) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4415 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5339 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),Z6905,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3495,(R (R Z7709 u52 52) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3763,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1048,Z4791,Z1048,Z1048⟩,⟨Z1989,(R Z5581 u90 90),Z1989,Z1989⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7144,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z375,Z4032,Z375,Z375⟩,⟨Z1235,Z5084,Z1235,Z1235⟩,⟨(R u106 Z2173 106),Z6155,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3120,(R (R Z7284 u52 52) u116 116),Z3120,Z3120⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4292,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5232 u90 90),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6736,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3269 63),Z7592,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4500,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5406,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2538 113),(R (R Z6968 u52 52) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3560,(R (R Z7738 u52 52) u116 116),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R (R Z7760 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z864,Z4508,Z864,Z864⟩,⟨Z1782,Z5411,Z1782,Z1782⟩,⟨(R u49 Z2547 49),(R (R Z6979 u52 52) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3773,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1058,Z4797,Z1058,Z1058⟩,⟨Z2007,(R Z5586 u90 90),Z2007,Z2007⟩,⟨(R u49 Z2920 49),(R (R Z7164 u52 52) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4042,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1260,Z5089,Z1260,Z1260⟩,⟨(R u106 Z2178 106),Z6203,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3125 63),(R (R (R Z7290 u52 52) u116 116) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4301,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1428 76),Z5246,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u102 Z2376 102),Z6752,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3293 127),(R (R Z7602 u52 52) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R (R Z7809 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z922,Z4688,Z922,Z922⟩,⟨(R u36 Z1827 36),Z5437,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2636 113),(R (R Z7028 u52 52) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z244,Z3849,Z244,Z244⟩,⟨(R u24 Z1088 24),(R Z4822 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2040,Z5705,Z2040,Z2040⟩,⟨Z2978,Z7198,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1295,Z5125,Z1295,Z1295⟩,⟨Z2223,Z6519,Z2223,Z2223⟩,⟨Z3196,Z7388,Z3196,Z3196⟩⟩,⟨⟨Z689,Z4338,Z689,Z689⟩,⟨Z1490,Z5303,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6815 u52 52) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3327,(R (R Z7640 u52 52) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R (R Z7843 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z969,Z4726,Z969,Z969⟩,⟨(R u102 Z1899 102),Z5505,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2776 u38 38),(R Z7051 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨(R (R Z1126 u88 88) u118 118),Z4889,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2083,Z5860,Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z7231,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4222,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1343,Z5191,Z1343,Z1343⟩,⟨Z2274,(R (R Z6619 u52 52) u116 116),Z2274,Z2274⟩,⟨(R Z3229 u118 118),Z7448,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z717,(R Z4400 u90 90),Z717,Z717⟩,⟨Z1520,Z5324,Z1520,Z1520⟩,⟨Z2492,Z6880,Z2492,Z2492⟩,⟨Z3452,(R Z7676 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1017 u88 88),Z4772,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u102 Z1965 102),(R Z5564 u90 90),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2847 127),Z7114,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3994 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1185 24),Z5061,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2135,Z6031,Z2135,Z2135⟩,⟨(R Z3092 u52 52),Z7260,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u76 Z595 76),Z4254,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1381,Z5214,Z1381,Z1381⟩,⟨Z2339,(R Z6695 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3253 127),Z7571,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4440,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5350,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2527 113),(R (R Z6914 u52 52) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3510,Z7717,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3587,(R (R Z7767 u52 52) u116 116),(R u1 Z9 1)⟩,⟨Z886,Z4632,Z886,Z886⟩,⟨Z1809,Z5415,Z1809,Z1809⟩,⟨(R u49 Z2551 49),(R (R Z6989 u52 52) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3814,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1072,Z4801,Z1072,Z1072⟩,⟨Z2016,Z5647,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R (R Z7171 u52 52) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z4122,Z406,Z406⟩,⟨Z1280,Z5099,Z1280,Z1280⟩,⟨(R u106 Z2182 106),(R (R Z6224 u52 52) u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3153 127),Z7321,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4305,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5255,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u106 Z2381 106),Z6760,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7615 u52 52) u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3652,(R (R Z7820 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z940,Z4700,Z940,Z940⟩,⟨(R u36 Z1836 36),Z5450,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2707 49),(R (R (R Z7034 u52 52) u116 116) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z261,Z3860,Z261,Z261⟩,⟨(R u24 Z1092 24),Z4832,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2050,Z5827,Z2050,Z2050⟩,⟨(R Z2988 u42 42),Z7215,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z476,Z4181,Z476,Z476⟩,⟨Z1299,Z5169,Z1299,Z1299⟩,⟨Z2237,Z6547,Z2237,Z2237⟩,⟨Z3200,(R (R Z7396 u52 52) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z693,Z4352,Z693,Z693⟩,⟨(R Z1497 u95 95),Z5307,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6836 u52 52) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3372,(R (R Z7649 u52 52) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3701,(R (R Z7847 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z973,Z4752,Z973,Z973⟩,⟨(R u102 Z1906 102),(R Z5509 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2806,(R Z7080 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u102 Z292 102),Z3886,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1132 24),Z4894,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2105 u42 42),Z5864,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3036 63),(R Z7236 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4234,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1351,Z5195,Z1351,Z1351⟩,⟨(R u106 (R u76 Z2284 76) 106),(R (R Z6643 u52 52) u116 116),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u63 Z3237 63),Z7469,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4408 u90 90),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1534,(R Z5328 u90 90),Z1534,Z1534⟩,⟨(R Z2503 u80 80),Z6889,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3460,(R (R (R Z7685 u52 52) u116 116) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4781,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5574 u90 90),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2855,Z7123,Z2855,Z2855⟩⟩,⟨⟨Z349,Z4000,Z349,Z349⟩,⟨(R u24 Z1192 24),Z5070,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2166 106),(R (R Z6091 u52 52) u116 116),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3096 u52 52),(R (R Z7269 u52 52) u116 116),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u76 Z605 76),Z4262,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1392 u95 95),Z5220,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2345,(R (R Z6708 u52 52) u116 116),Z2345,Z2345⟩,⟨(R u127 Z3258 127),Z7577,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4458,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5361,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6930 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R (R Z7724 u52 52) u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7778,(R u65 Z19 65)⟩,⟨Z902,Z4640,Z902,Z902⟩,⟨(R Z1814 u100 100),(R Z5419 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R Z7006 u52 52) u116 116),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3827,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1077 24),Z4809,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2028,Z5694,Z2028,Z2028⟩,⟨(R u113 Z2953 113),(R (R Z7185 u52 52) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4130,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R Z5103 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2186 106),Z6335,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3164 127),(R (R Z7340 u52 52) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4310,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1470,Z5288,Z1470,Z1470⟩,⟨(R u106 Z2386 106),Z6769,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3317,Z7626,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z7826,(R u1 Z38 1)⟩,⟨Z950,Z4712,Z950,Z950⟩,⟨(R (R u36 Z1844 36) u52 52),Z5484,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u113 Z2744 113),Z7040,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3864,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1096,Z4843,Z1096,Z1096⟩,⟨Z2064,Z5834,Z2064,Z2064⟩,⟨(R u106 Z2994 106),Z7220,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4190,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1303,Z5181,Z1303,Z1303⟩,⟨Z2242,(R Z6563 u118 118),Z2242,Z2242⟩,⟨Z3213,Z7419,Z3213,Z3213⟩⟩,⟨⟨Z697,Z4362,Z697,Z697⟩,⟨Z1506,Z5311,Z1506,Z1506⟩,⟨Z2454,Z6852,Z2454,Z2454⟩,⟨Z3380,(R (R Z7664 u52 52) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z982 24),Z4764,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1951 102),(R Z5519 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2823 63),Z7098,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3919 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1171,Z4899,Z1171,Z1171⟩,⟨(R u106 Z2110 106),Z5868,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),(R (R Z7245 u52 52) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4242,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1364,Z5203,Z1364,Z1364⟩,⟨Z2318,(R (R Z6663 u52 52) u116 116),Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R (R Z7480 u52 52) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4412 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1551 u90 90),(R Z5336 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2510 49),Z6901,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3489,(R (R Z7694 u52 52) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z1032,(R Z4785 u90 90),Z1032,Z1032⟩,⟨Z1977,(R Z5578 u90 90),Z1977,Z1977⟩,⟨(R Z2880 u52 52),(R (R Z7134 u52 52) u116 116),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z366,Z4020,Z366,Z366⟩,⟨(R u24 Z1201 24),(R Z5074 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u106 Z2170 106),Z6139,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3113,Z7277,Z3113,Z3113⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4282,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1398,(R Z5227 u90 90),Z1398,Z1398⟩,⟨Z2352,Z6730,Z2352,Z2352⟩,⟨(R u63 Z3265 63),Z7584,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4484,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5396,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6943 u52 52) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3547,(R (R (R Z7730 u52 52) u116 116) u118 118),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z7791 u52 52) u116 116),(R u65 Z24 65)⟩,⟨Z913,Z4678,Z913,Z913⟩,⟨(R u36 Z1820 36),(R Z5428 u90 90),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2632 113),Z7017,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1083,(R Z4813 u90 90),Z1083,Z1083⟩,⟨(R u36 Z2036 36),Z5700,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2965,Z7194,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1291,(R Z5111 u90 90),Z1291,Z1291⟩,⟨Z2191,(R (R Z6483 u52 52) u116 116),Z2191,Z2191⟩,⟨Z3177,(R (R Z7367 u52 52) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4318,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,Z5299,Z1480,Z1480⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6790 u52 52) u116 116),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3321,(R (R Z7631 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R (R (R Z7830 u52 52) u116 116) u118 118),(R u1 Z42 1)⟩,⟨Z964,Z4716,Z964,Z964⟩,⟨(R Z1893 u38 38),Z5499,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2762,Z7044,Z2762,Z2762⟩⟩,⟨⟨(R u102 Z282 102),Z3874,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1119,Z4877,Z1119,Z1119⟩,⟨(R u102 Z2071 102),Z5855,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u106 Z3008 106),(R Z7225 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4200 u90 90),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1307,Z5187,Z1307,Z1307⟩,⟨(R u36 Z2259 36),(R (R Z6592 u52 52) u116 116),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3225 u118 118),(R Z7432 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z705,(R Z4372 u90 90),Z705,Z705⟩,⟨Z1510,Z5315,Z1510,Z1510⟩,⟨Z2477,(R (R Z6866 u52 52) u116 116),Z2477,Z2477⟩,⟨Z3417,(R (R Z7670 u52 52) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z998,Z4768,Z998,Z998⟩,⟨(R u102 Z1957 102),(R Z5529 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2837 127),(R Z7105 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3984,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5057,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u106 Z2116 106),Z5872,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),Z7253,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4247,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1370,Z5207,Z1370,Z1370⟩,⟨Z2328,(R (R Z6679 u52 52) u116 116),Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R (R Z7487 u52 52) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4416 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u96 Z1645 96),Z5344,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2518 49),Z6907,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3496,Z7712,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3764,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1051,Z4793,Z1051,Z1051⟩,⟨Z2001,(R Z5582 u90 90),Z2001,Z2001⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7149 u52 52) u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z380,Z4034,Z380,Z380⟩,⟨Z1236,Z5085,Z1236,Z1236⟩,⟨(R u106 Z2174 106),(R (R Z6159 u52 52) u116 116),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3121 u116 116),(R Z7285 u118 118),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4294,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R (R Z1420 u12 12) u32 32),(R Z5233 u90 90),(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6745 u52 52) u116 116),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3270 63),Z7593,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4502,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5407,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2539 113),(R Z6969 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3563,Z7743,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,(R (R Z7763 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z875,Z4510,Z875,Z875⟩,⟨Z1785,Z5412,Z1785,Z1785⟩,⟨(R u49 Z2548 49),(R Z6980 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3774,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1063,Z4798,Z1063,Z1063⟩,⟨Z2009,Z5596,Z2009,Z2009⟩,⟨(R u49 Z2921 49),Z7166,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4044,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1273,Z5096,Z1273,Z1273⟩,⟨(R u106 Z2179 106),Z6219,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3127 63),(R (R Z7291 u52 52) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4302,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u76 Z1430 76),Z5250,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2377,Z6754,Z2377,Z2377⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7604,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R (R Z7812 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z925,Z4692,Z925,Z925⟩,⟨(R u36 Z1829 36),Z5439,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2645 u116 116),(R Z7029 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u24 Z1089 24),(R Z4823 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u36 Z2047 36),Z5823,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2980,(R (R Z7199 u52 52) u116 116),Z2980,Z2980⟩⟩,⟨⟨Z455,Z4176,Z455,Z455⟩,⟨Z1296,Z5134,Z1296,Z1296⟩,⟨Z2224,(R (R Z6524 u52 52) u116 116),Z2224,Z2224⟩,⟨Z3197,(R (R Z7389 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z690,Z4346,Z690,Z690⟩,⟨(R Z1494 u95 95),Z5304,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6817,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3328,Z7642,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R Z7844 u118 118),(R u65 Z63 65)⟩,⟨Z970,Z4728,Z970,Z970⟩,⟨(R u102 Z1900 102),Z5506,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2777 u38 38),Z7052,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3881,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1128 u88 88) u118 118),Z4890,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2095,Z5861,Z2095,Z2095⟩,⟨(R u63 Z3024 63),Z7232,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4224,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1344,Z5192,Z1344,Z1344⟩,⟨(R u76 Z2275 76),(R (R Z6620 u52 52) u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3232 63),(R (R Z7450 u52 52) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4402 u90 90),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 Z1528 96),Z5325,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2497,(R (R (R Z6881 u52 52) u116 116) u118 118),Z2497,Z2497⟩,⟨Z3454,(R (R Z7679 u52 52) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4776,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u102 Z1968 102),(R Z5565 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2849 127),(R (R Z7115 u52 52) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3995 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1186 24),Z5067,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u106 Z2163 106),Z6063,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3093 u52 52),(R (R Z7262 u52 52) u116 116),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u76 Z599 76),Z4256,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1388 u95 95),Z5216,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2342,(R (R (R Z6703 u52 52) u116 116) u118 118),Z2342,Z2342⟩,⟨(R u127 Z3254 127),Z7574,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4448,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,Z5351,Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R Z6915 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,Z7718,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7768 u118 118),(R u1 Z12 1)⟩,⟨Z887,Z4634,Z887,Z887⟩,⟨Z1810,Z5416,Z1810,Z1810⟩,⟨(R u113 Z2575 113),(R (R Z6998 u52 52) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3816,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1074,Z4805,Z1074,Z1074⟩,⟨Z2024,Z5648,Z2024,Z2024⟩,⟨(R u113 Z2943 113),(R Z7172 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4124,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),Z5100,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2183 106),(R (R Z6283 u52 52) u116 116),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u127 Z3154 127),Z7328,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4306,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,Z5256,Z1447,Z1447⟩,⟨(R u102 Z2382 102),(R (R Z6761 u52 52) u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3298 127),Z7617,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z35,Z3654,Z7823,Z35⟩,⟨Z943,Z4704,Z943,Z943⟩,⟨(R u36 Z1840 36),Z5451,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u49 Z2719 49),(R (R Z7035 u52 52) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨Z1093,Z4834,Z1093,Z1093⟩,⟨(R u102 Z2058 102),Z5828,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2989 u42 42),Z7216,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z480 u12 12),Z4183,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1300,Z5170,Z1300,Z1300⟩,⟨Z2238,Z6555,Z2238,Z2238⟩,⟨Z3201,Z7411,Z3201,Z3201⟩⟩,⟨⟨Z694,Z4354,Z694,Z694⟩,⟨(R Z1499 u95 95),Z5308,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6838,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,Z7651,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3703,(R (R (R Z7849 u52 52) u116 116) u118 118),(R u65 Z67 65)⟩,⟨(R u24 Z975 24),Z4753,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1907 102),(R Z5513 u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2811 63),Z7095,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3895,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1133 24),Z4896,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R Z2107 u42 42),Z5865,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),Z7237,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4236,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1357,Z5196,Z1357,Z1357⟩,⟨(R u76 Z2287 76),(R (R Z6644 u52 52) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3238 63),(R (R Z7471 u52 52) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z723 u80 80),(R Z4409 u90 90),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u96 Z1540 96),(R Z5332 u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R Z2504 u80 80),(R (R Z6898 u52 52) u116 116),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3465,(R (R Z7686 u52 52) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1023,Z4782,Z1023,Z1023⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5575 u90 90),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2859,(R (R Z7125 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,⟨(R u24 Z1194 24),Z5071,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u106 Z2167 106),(R (R Z6092 u52 52) u116 116),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3097 u52 52),Z7273,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u76 Z606 76),Z4264,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1393 u95 95),Z5221,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2347,Z6713,Z2347,Z2347⟩,⟨(R u127 Z3260 127),Z7578,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4460,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5393,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6934,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3525,(R Z7725 u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R (R Z7779 u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z903,Z4644,Z903,Z903⟩,⟨(R Z1815 u100 100),(R Z5423 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,(R Z7007 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z226 65),Z3828,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1079 24),Z4810,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2029,Z5695,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z7187,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,(R Z5107 u90 90),Z1287,Z1287⟩,⟨(R u106 Z2187 106),(R (R Z6340 u52 52) u116 116),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3165 127),(R (R Z7350 u52 52) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4312,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1471,Z5289,Z1471,Z1471⟩,⟨(R u106 Z2387 106),Z6774,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3318,(R (R Z7627 u52 52) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R (R Z7827 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z951,Z4713,Z951,Z951⟩,⟨Z1871,Z5487,Z1871,Z1871⟩,⟨(R u113 Z2745 113),Z7041,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3866,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1107,Z4845,Z1107,Z1107⟩,⟨Z2065,Z5835,Z2065,Z2065⟩,⟨(R u106 Z2997 106),Z7222,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4192,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1304,Z5183,Z1304,Z1304⟩,⟨(R u36 Z2247 36),Z6571,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3216,(R (R Z7420 u52 52) u116 116),Z3216,Z3216⟩⟩,⟨⟨Z702,Z4364,Z702,Z702⟩,⟨Z1507,Z5312,Z1507,Z1507⟩,⟨Z2465,(R (R Z6853 u52 52) u116 116),Z2465,Z2465⟩,⟨Z3395,(R Z7665 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z984,Z4765,Z984,Z984⟩,⟨(R u102 Z1952 102),(R Z5520 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2824 63),Z7100,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3978,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1174,Z4900,Z1174,Z1174⟩,⟨(R u106 Z2112 106),Z5869,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),Z7247,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4244,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1366,Z5204,Z1366,Z1366⟩,⟨Z2319,(R (R Z6664 u52 52) u116 116),Z2319,Z2319⟩,⟨(R u63 Z3242 63),(R Z7481 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4413 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5337 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z6902,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3491,Z7697,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3761,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨Z1045,Z4786,Z1045,Z1045⟩,⟨Z1978,(R Z5579 u90 90),Z1978,Z1978⟩,⟨(R (R Z2906 u116 116) u118 118),Z7136,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u24 Z369 24),Z4028,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R u24 Z1203 24) u32 32),Z5075,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨(R u106 Z2171 106),Z6143,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3118 u116 116),(R (R Z7280 u52 52) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4284,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1403,(R Z5229 u90 90),Z1403,Z1403⟩,⟨Z2358,Z6731,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R (R Z7585 u52 52) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4492,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5404,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6944 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3551,(R (R Z7731 u52 52) u116 116),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R (R (R Z7794 u52 52) u116 116) u118 118),(R u65 Z25 65)⟩,⟨(R Z914 u90 90),Z4680,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u36 Z1822 36),(R Z5429 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2633 113),(R (R Z7019 u52 52) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3845,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1085,(R Z4814 u90 90),Z1085,Z1085⟩,⟨(R u36 Z2037 36),Z5702,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2969,Z7195,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z447 65),Z4144,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1292,(R Z5112 u90 90),Z1292,Z1292⟩,⟨Z2192,(R (R Z6484 u52 52) u116 116),Z2192,Z2192⟩,⟨Z3182,(R (R Z7374 u52 52) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z669,Z4320,Z669,Z669⟩,⟨Z1481,Z5300,Z1481,Z1481⟩,⟨(R u106 Z2393 106),(R Z6791 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3324,(R Z7632 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R (R Z7831 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z965,Z4720,Z965,Z965⟩,⟨(R Z1894 u38 38),Z5502,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2764,Z7046,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z283 102),Z3875,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1123 u88 88),Z4879,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u102 Z2072 102),Z5857,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3013 u90 90),Z7226,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u106 Z492 106),Z4202,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1308,Z5188,Z1308,Z1308⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6595 u118 118),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3226,Z7433,Z3226,Z3226⟩⟩,⟨⟨Z707,(R Z4374 u90 90),Z707,Z707⟩,⟨Z1517,Z5319,Z1517,Z1517⟩,⟨Z2478,Z6874,Z2478,Z2478⟩,⟨Z3418,Z7672,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z4769,Z999,Z999⟩,⟨(R u102 Z1959 102),(R Z5530 u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2840 127),Z7106,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3986,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5058,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u106 Z2119 106),(R (R Z5942 u52 52) u116 116),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3068,(R (R Z7254 u52 52) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),Z4248,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1371,(R Z5208 u90 90),Z1371,Z1371⟩,⟨Z2330,(R (R Z6680 u52 52) u116 116),Z2330,Z2330⟩,⟨(R u127 Z3249 127),(R Z7488 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4418 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5346,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2524 49),Z6908,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,Z7714,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3765,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1052,Z4794,Z1052,Z1052⟩,⟨Z2002,(R Z5583 u90 90),Z2002,Z2002⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7155 u52 52) u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z383,Z4036,Z383,Z383⟩,⟨Z1242,Z5086,Z1242,Z1242⟩,⟨(R u106 Z2175 106),(R (R Z6160 u52 52) u116 116),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3122 u116 116),Z7286,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z618,Z4296,Z618,Z618⟩,⟨(R u96 Z1425 96),(R Z5234 u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6747,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3272 63),(R (R Z7594 u52 52) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4504,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5408,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2540 113),Z6971,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3564,(R (R Z7745 u52 52) u116 116),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z7765,(R u1 Z7 1)⟩,⟨Z878,Z4512,Z878,Z878⟩,⟨Z1791,Z5413,Z1791,Z1791⟩,⟨(R u49 Z2549 49),Z6981,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3810,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1070,(R Z4799 u90 90),Z1070,Z1070⟩,⟨Z2010,Z5628,Z2010,Z2010⟩,⟨(R u49 Z2927 49),(R (R Z7167 u52 52) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4046,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1274,Z5097,Z1274,Z1274⟩,⟨(R u106 Z2180 106),Z6220,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3128 63),(R Z7292 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4303,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u96 (R u76 Z1437 76) 96),Z5252,(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6755,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3295 127),Z7608,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z7818,(R u65 Z30 65)⟩,⟨Z926,Z4694,Z926,Z926⟩,⟨(R u36 Z1831 36),Z5440,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2700,(R (R Z7031 u52 52) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z249,Z3858,Z249,Z249⟩,⟨(R u24 Z1090 24),(R Z4824 u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u36 Z2048 36),Z5824,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2983,(R Z7200 u118 118),Z2983,Z2983⟩⟩,⟨⟨Z459,Z4178,Z459,Z459⟩,⟨Z1297,Z5136,Z1297,Z1297⟩,⟨Z2229,Z6539,Z2229,Z2229⟩,⟨Z3198,(R (R Z7392 u52 52) u116 116),Z3198,Z3198⟩⟩,⟨⟨Z691,Z4348,Z691,Z691⟩,⟨(R Z1495 u95 95),Z5305,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6826 u52 52) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z7647,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,Z7845,(R u65 Z64 65)⟩,⟨(R u24 Z971 24),Z4732,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1901 102),Z5507,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2778 u38 38),(R (R Z7065 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3882,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1129,Z4891,Z1129,Z1129⟩,⟨Z2096,Z5862,Z2096,Z2096⟩,⟨(R u63 Z3025 63),Z7234,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4230,Z512,Z512⟩,⟨Z1345,Z5193,Z1345,Z1345⟩,⟨(R u106 Z2280 106),Z6631,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3233 63),(R (R Z7458 u52 52) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4404 u90 90),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u96 Z1529 96),Z5326,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2501,(R (R Z6882 u52 52) u116 116),Z2501,Z2501⟩,⟨Z3456,(R (R Z7682 u52 52) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z4778,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5572 u90 90),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u127 Z2850 127),Z7117,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3996 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1188 24),Z5068,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u106 Z2164 106),Z6071,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3094,Z7264,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z600 76),(R Z4258 u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1389 u95 95),Z5218,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2343,(R (R (R Z6704 u52 52) u116 116) u118 118),Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R (R Z7575 u52 52) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4452,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5359,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6916,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3519,(R (R Z7720 u52 52) u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,Z7769,(R u1 Z13 1)⟩,⟨Z888,Z4636,Z888,Z888⟩,⟨(R Z1812 u100 100),Z5417,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2576 113),(R Z6999 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1075,Z4807,Z1075,Z1075⟩,⟨Z2025,Z5652,Z2025,Z2025⟩,⟨(R u113 Z2946 113),Z7175,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4126,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),Z5101,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2184 106),(R (R Z6284 u52 52) u116 116),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u127 Z3162 127),(R (R Z7329 u52 52) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4307,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1468,Z5257,Z1468,Z1468⟩,⟨(R u102 Z2383 102),(R Z6762 u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7620 u52 52) u116 116),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R (R Z7824 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z948,Z4708,Z948,Z948⟩,⟨(R (R u36 Z1842 36) u52 52),Z5452,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u113 Z2738 113),(R Z7036 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3862,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1094,Z4835,Z1094,Z1094⟩,⟨(R u102 Z2059 102),Z5832,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2990 u42 42),Z7217,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4184,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1301,Z5179,Z1301,Z1301⟩,⟨Z2240,(R (R Z6559 u52 52) u116 116),Z2240,Z2240⟩,⟨Z3203,Z7415,Z3203,Z3203⟩⟩,⟨⟨Z695,Z4356,Z695,Z695⟩,⟨Z1500,Z5309,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6839,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3376,(R (R Z7657 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R (R Z7850 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u24 Z976 24),(R Z4754 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1912,(R Z5515 u90 90),Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z7096,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z294,Z3911,Z294,Z294⟩,⟨Z1167,Z4897,Z1167,Z1167⟩,⟨(R Z2108 u42 42),Z5866,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3050 127),Z7241,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4238,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1362,Z5200,Z1362,Z1362⟩,⟨Z2295,(R Z6647 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3239 63),(R Z7472 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4410 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u96 Z1541 96),(R Z5334 u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2505 u80 80),(R Z6899 u118 118),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3467,(R Z7687 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,Z4783,Z1025,Z1025⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5576 u90 90),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u24 Z2863 24),Z7127,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u24 Z356 24),Z4004,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1195 24),Z5072,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u106 Z2168 106),(R Z6095 u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3101,(R (R Z7275 u52 52) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u76 Z607 76),Z4266,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1394,(R Z5222 u90 90),Z1394,Z1394⟩,⟨Z2348,Z6714,Z2348,Z2348⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7581,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4464,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5394,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6939,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3545,Z7726,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R (R Z7784 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R Z911 u90 90),Z4648,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1817,(R Z5425 u90 90),Z1817,Z1817⟩,⟨(R u49 Z2608 49),Z7008,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1080 24),Z4811,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2030,Z5696,Z2030,Z2030⟩,⟨(R u113 Z2958 113),Z7189,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4134 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1289,(R Z5109 u90 90),Z1289,Z1289⟩,⟨(R u106 Z2188 106),Z6411,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 Z3166 127),Z7352,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4314 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1478,Z5290,Z1478,Z1478⟩,⟨(R u102 Z2388 102),Z6775,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3319,Z7629,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R Z7828 u118 118),(R u1 Z40 1)⟩,⟨Z952,Z4714,Z952,Z952⟩,⟨Z1886,Z5495,Z1886,Z1886⟩,⟨(R Z2750 u118 118),Z7042,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z275,Z3868,Z275,Z275⟩,⟨Z1108,Z4846,Z1108,Z1108⟩,⟨Z2066,Z5853,Z2066,Z2066⟩,⟨(R u106 Z3003 106),Z7223,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4194,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1305,Z5184,Z1305,Z1305⟩,⟨Z2248,Z6587,Z2248,Z2248⟩,⟨Z3222,(R Z7421 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z703,Z4366,Z703,Z703⟩,⟨Z1508,(R Z5313 u90 90),Z1508,Z1508⟩,⟨Z2475,(R (R Z6860 u52 52) u116 116),Z2475,Z2475⟩,⟨Z3412,Z7667,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨(R u24 Z987 24),Z4766,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1954 102),(R Z5526 u90 90),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2826 63),Z7102,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3980,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4901,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u106 Z2113 106),Z5870,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),Z7248,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4245,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1367,Z5205,Z1367,Z1367⟩,⟨Z2326,(R Z6667 u118 118),Z2326,Z2326⟩,⟨(R u63 Z3244 63),Z7485,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4414 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5338 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z6904,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3493,(R (R Z7702 u52 52) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3762,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1046,Z4787,Z1046,Z1046⟩,⟨Z1980,(R Z5580 u90 90),Z1980,Z1980⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7142 u52 52) u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u24 Z372 24),Z4030,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1205 24),Z5083,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u106 Z2172 106),Z6147,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3119 u116 116),Z7283,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4290,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1409,(R Z5231 u90 90),Z1409,Z1409⟩,⟨Z2364,Z6735,Z2364,Z2364⟩,⟨(R u63 Z3267 63),Z7587,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4496,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,Z5405,Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6959,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,Z7736,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R (R Z7795 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),Z4684,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1823 36),(R Z5430 u90 90),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2634 113),(R Z7020 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1086,(R Z4820 u90 90),Z1086,Z1086⟩,⟨Z2038,Z5703,Z2038,Z2038⟩,⟨Z2972,Z7196,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,(R Z5113 u90 90),Z1293,Z1293⟩,⟨Z2214,Z6495,Z2214,Z2214⟩,⟨Z3194,(R (R Z7380 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨Z1482,Z5301,Z1482,Z1482⟩,⟨(R u102 Z2394 102),Z6806,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3325,Z7635,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R (R Z7834 u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z966,Z4722,Z966,Z966⟩,⟨(R Z1896 u38 38),Z5503,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2768,Z7048,Z2768,Z2768⟩⟩,⟨⟨Z284,Z3878,Z284,Z284⟩,⟨(R (R Z1124 u88 88) u118 118),Z4880,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2076,Z5858,Z2076,Z2076⟩,⟨Z3018,Z7227,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z496 76),Z4204,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1310,Z5189,Z1310,Z1310⟩,⟨(R u106 Z2271 106),Z6603,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3227 u118 118),(R (R Z7441 u52 52) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z714,(R Z4376 u90 90),Z714,Z714⟩,⟨Z1518,Z5321,Z1518,Z1518⟩,⟨Z2479,(R (R Z6875 u52 52) u116 116),Z2479,Z2479⟩,⟨Z3420,Z7674,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,(R Z4770 u90 90),Z1004,Z1004⟩,⟨(R u102 Z1961 102),(R Z5562 u90 90),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2841 127),Z7107,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3988,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1181 u95 95),(R Z5059 u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2121,(R (R Z6019 u52 52) u116 116),Z2121,Z2121⟩,⟨Z3071,(R Z7255 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z593 76),Z4250,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1375,Z5209,Z1375,Z1375⟩,⟨Z2331,(R (R Z6691 u52 52) u116 116),Z2331,Z2331⟩,⟨(R u127 Z3250 127),Z7567,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4420 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5348,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2525 113),Z6910,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,(R (R Z7715 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3769,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1053,Z4795,Z1053,Z1053⟩,⟨Z2004,(R Z5584 u90 90),Z2004,Z2004⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7157,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z386,Z4038,Z386,Z386⟩,⟨Z1248,Z5087,Z1248,Z1248⟩,⟨(R u106 Z2176 106),(R Z6163 u118 118),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3123 u116 116),(R (R Z7287 u52 52) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z619 15),Z4298,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5243,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6749,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3291 127),Z7596,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4505,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,Z5409,Z1765,Z1765⟩,⟨Z2541,Z6976,Z2541,Z2541⟩,⟨Z3570,(R (R Z7751 u52 52) u116 116),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36259 ok36259)
