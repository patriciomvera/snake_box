import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s14558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134155384815696) (lf 57349) (lf 57349)) (lf 32439284424723) (lf 1974385) (lf 1116982327450206224)) (node (node (lf 3154239495) (lf 666609713080860684) (lf 3154239495) (lf 3154239495)) (lf 9224227823600260169882) (lf 16846250203) (lf 756688305919426584)) (node (node (lf 1269787) (lf 11140923430) (lf 1269787) (lf 1269787)) (lf 184723389923344) (lf 3326221) (lf 138550143057966)) (node (lf 1400995) (lf 1990819) (lf 3211601) (lf 1004400583371014164))) (node (node (node (lf 1409392645) (lf 81366276538376) (lf 1409392645) (lf 1409392645)) (lf 1499191) (lf 7986896947) (lf 819749701120606252)) (node (node (lf 9731948684) (lf 111060070252556) (lf 9731948684) (lf 9731948684)) (lf 532543) (lf 1007735) (lf 94568469331996)) (node (node (lf 18143888187405) (lf 11946229810) (lf 18143888187405) (lf 18143888187405)) (lf 64327135158293) (lf 3359007) (lf 119860592590926)) (node (lf 8486322024707295297670) (lf 13282196222757368004648) (lf 3162467) (lf 765703202493775910))) (node (node (node (lf 2885787659) (lf 11140382728) (lf 2885787659) (lf 2885787659)) (lf 1515577) (lf 138555110105330) (lf 688163)) (node (node (lf 10182728842672787832836) (lf 9932963860) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12027736550504854511682) (lf 2023615) (lf 9297933724652820332584)) (node (node (lf 1319063) (lf 134153975529546) (lf 1319063) (lf 1319063)) (lf 104576584825607806998102042) (lf 3457325) (lf 122609103093823)) (node (lf 1400875) (lf 68727060930661) (lf 3539313) (lf 1826896))) (node (node (node (lf 24740957888517) (lf 990893079265738760) (lf 24740957888517) (lf 24740957888517)) (lf 136901614297257) (lf 66528440393785) (lf 94567664025616)) (node (node (lf 12282159251) (lf 852004) (lf 12282159251) (lf 12282159251)) (lf 1941725) (lf 1157563659344281792) (lf 95669054717996)) (node (node (lf 2214797329) (lf 1098999263142838342) (lf 2214797329) (lf 2214797329)) (lf 778327) (lf 3473729) (lf 122604942032908)) (node (lf 11611234445) (lf 7584211023) (lf 3383707) (lf 1004423675531460664)))) (node (node (node (node (lf 90119) (lf 1062972122370768988) (lf 90119) (lf 90119)) (lf 16308953267) (lf 13577380161132323209296) (lf 756694358065217564)) (node (node (lf 11745239183) (lf 765688905285795852) (lf 11745239183) (lf 11745239183)) (lf 1532061) (lf 14020102025499227619436) (lf 94568200896536)) (node (node (lf 3959644171) (lf 101166478721066) (lf 3959644171) (lf 3959644171)) (lf 50033618231379) (lf 3490065) (lf 136351656640566)) (node (lf 10773348921001831055364) (lf 7047258149) (lf 3162451) (lf 1004418175557320724))) (node (node (node (lf 4764803079) (lf 81369229328392) (lf 4764803079) (lf 4764803079)) (lf 30239992635415) (lf 16577880275) (lf 11544059948)) (node (node (lf 1812111379) (lf 129751768203276) (lf 1812111379) (lf 1812111379)) (lf 1581247) (lf 115457138689183988937637950) (lf 927827290783072284)) (node (node (lf 10478164982626875817996) (lf 12348883000) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 12618104422856248672278) (lf 3522847) (lf 14362001492)) (node (lf 57727112241189) (lf 7449960523) (lf 3178857) (lf 801734198536060970))) (node (node (node (lf 5033517067) (lf 573448) (lf 5033517067) (lf 5033517067)) (lf 31339772715033) (lf 7986667575) (lf 14631067738)) (node (node (lf 10182981046451145187332) (lf 8117477200926966628372) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 12175256455500754599946) (lf 8658067577) (lf 9150404808059149271080)) (node (node (lf 1269911) (lf 15838576720) (lf 1269911) (lf 1269911)) (lf 1810525) (lf 3506479) (lf 14965571592)) (node (lf 6862972516324592599178) (lf 13429734148749317144620) (lf 3309941) (lf 14967079004))) (node (node (node (lf 9887652997285959254020) (lf 6979895304) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 12416524441) (lf 13872528070710259417144) (lf 7896134284241535614992)) (node (node (lf 14429905047) (lf 1062950674377408548) (lf 14429905047) (lf 14429905047)) (lf 129757137682572) (lf 3219847) (lf 11543412780)) (node (lf 10805813393) (lf 1827023) (lf 3162439) (lf 9396019212)) (node (lf 1433647) (lf 7449927727) (lf 92369916026920) (lf 122609640030278)))) (node (node (node (node (lf 1138823) (lf 76968229961736) (lf 1138823) (lf 1138823)) (lf 1466517) (lf 140753663541484) (lf 774711505823563816)) (node (node (lf 13892968591) (lf 93467883945996) (lf 13892968591) (lf 13892968591)) (lf 1581213) (lf 139105067245805) (lf 9150404799263056248856)) (node (node (lf 14698127515) (lf 11409358890) (lf 14698127515) (lf 14698127515)) (lf 133605092909203) (lf 3293461) (lf 113262583201856)) (node (lf 88859811120682653817520134) (lf 1892455) (lf 3490135) (lf 122607894986788))) (node (node (node (lf 11208351879) (lf 101158828146696) (lf 11208351879) (lf 11208351879)) (lf 93696104730989123407757334) (lf 2007157) (lf 864793393975787578)) (node (node (lf 12013707411) (lf 9002956940865608237068) (lf 12013707411) (lf 12013707411)) (lf 1441187619047669792) (lf 2105567) (lf 1080949679992766492)) (node (node (lf 270363) (lf 14764703814) (lf 270363) (lf 270363)) (lf 2040023) (lf 3260709) (lf 16912449620)) (node (lf 57728185999397) (lf 16846266603) (lf 3342697) (lf 12819300408))) (node (node (node (lf 11476787339) (lf 14764703752) (lf 11476787339) (lf 11476787339)) (lf 66524816023593) (lf 16577880279) (lf 702640712344371216)) (node (node (lf 85772108734610) (lf 828755793682972708) (lf 85772108734610) (lf 85772108734610)) (lf 14698537163) (lf 8658034753) (lf 113260972589096)) (node (node (lf 1564823) (lf 129757136912476) (lf 1564823) (lf 1564823)) (lf 68725718556701) (lf 3424567) (lf 111057050353672)) (node (lf 1417261) (lf 16175177963) (lf 3449251) (lf 15839256684))) (node (node (node (lf 11611021453) (lf 120952453726216) (lf 11611021453) (lf 11611021453)) (lf 9150449853405433495704) (lf 1153058410315284664) (lf 9664364560)) (node (node (lf 31337759285257) (lf 93469628776486) (lf 31337759285257) (lf 31337759285257)) (lf 100949364644900102929432590) (lf 3318163) (lf 131952938975276)) (node (lf 12953329809) (lf 942183) (lf 3162443) (lf 1004413776973873164)) (node (lf 131403384971431) (lf 16175194319) (lf 756694357259911184) (lf 122609103142986)))) (node (node (node (node (lf 89070240874630) (lf 909804095508938760) (lf 89070240874630) (lf 89070240874630)) (lf 2007225) (lf 7986913395) (lf 963862690173468712)) (node (node (lf 10035172900632860393480) (lf 9002776796880513089548) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 2072749) (lf 16980484317) (lf 10201235480)) (node (node (lf 14698373275) (lf 8117396148228301717546) (lf 14698373275) (lf 14698373275)) (lf 133055538421906) (lf 3375389) (lf 136352327729216)) (node (lf 6715398561535624495238) (lf 16040911015) (lf 3293533) (lf 122609640030244))) (node (node (node (lf 22541666230281) (lf 115454224138248) (lf 22541666230281) (lf 22541666230281)) (lf 9076653869361651925158) (lf 13724936101522781798484) (lf 12886237248)) (node (node (lf 1220629) (lf 9932685332) (lf 1220629) (lf 1220629)) (lf 1153027620231119008) (lf 2056415) (lf 138548935098396)) (node (node (lf 188431) (lf 13556645962) (lf 188431) (lf 188431)) (lf 1794139) (lf 3309863) (lf 136355548954736)) (node (lf 12349415590) (lf 15772246187) (lf 3285391) (lf 14966931530))) (node (node (node (lf 1155085) (lf 101159767834632) (lf 1155085) (lf 1155085)) (lf 12416639145) (lf 16577650871) (lf 7600815242275805528080)) (node (node (lf 5838921751) (lf 573476) (lf 5838921751) (lf 5838921751)) (lf 1053962173398212746) (lf 17249050817) (lf 119858042454056)) (node (node (lf 8191210140627507527822) (lf 990893079265853496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 139103053766813) (lf 3350935) (lf 120952453586952)) (node (lf 59926403915789) (lf 16175177901) (lf 3391869) (lf 1004418177570586674))) (node (node (node (lf 1140973579) (lf 1098993765584617480) (lf 1140973579) (lf 1140973579)) (lf 11585104751532957909018) (lf 8255266875) (lf 85772107743256)) (node (node (lf 10268893333) (lf 101166210285606) (lf 10268893333) (lf 10268893333)) (lf 130856783569038) (lf 3293449) (lf 105564793733166)) (node (lf 319523) (lf 1990887) (lf 3342667) (lf 1062972117002059788)) (node (lf 1071961176664260750) (lf 16040911055) (lf 864780748316999696) (lf 1099000918181838922))))) (node (node (node (node (node (lf 90117) (lf 1004423677276291154) (lf 90117) (lf 90117)) (lf 63225878470707) (lf 62129722695761) (lf 1134996725959720976)) (node (node (lf 5301985295) (lf 81373255860236) (lf 5301985295) (lf 5301985295)) (lf 1581243) (lf 16846119099) (lf 92369177608216)) (node (node (lf 3959660571) (lf 129753513033766) (lf 3959660571) (lf 3959660571)) (lf 1513271052884099088) (lf 3375377) (lf 105565330604086)) (node (lf 1466531) (lf 133056612319394) (lf 3244369) (lf 122605479182356))) (node (node (node (lf 2483134469) (lf 9932275720) (lf 2483134469) (lf 2483134469)) (lf 31339772796967) (lf 8255332435) (lf 864785697394393132)) (node (node (lf 10738606222) (lf 9395896332) (lf 10738606222) (lf 10738606222)) (lf 516155) (lf 1007727) (lf 95667980976156)) (node (node (lf 51129237020685) (lf 111063023042616) (lf 51129237020685) (lf 51129237020685)) (lf 64327672045589) (lf 3408159) (lf 8855419053356566134862)) (node (lf 1384489) (lf 1925227) (lf 3260771) (lf 12819152934))) (node (node (node (lf 5033271307) (lf 11408850952) (lf 5033271307) (lf 5033271307)) (lf 35737953558569) (lf 2023543) (lf 1335380)) (node (node (lf 10182981046451145187346) (lf 129752305074196) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12027736546106338197510) (lf 1958111) (lf 8855220874082240544808)) (node (node (lf 1319055) (lf 14093533264) (lf 1319055) (lf 1319055)) (lf 9224371956933029675210) (lf 3359023) (lf 76972189384712)) (node (lf 32438747504683) (lf 68727060930605) (lf 3178869) (lf 14094426194))) (node (node (node (lf 9887580933094851559428) (lf 101162049536008) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 12953526441) (lf 70926621122665) (lf 95667175669776)) (node (node (lf 14429642899) (lf 15838576676) (lf 14429642899) (lf 14429642899)) (lf 1810573) (lf 3162371) (lf 105564659515436)) (node (node (lf 4362346521) (lf 9003002010946742485066) (lf 4362346521) (lf 4362346521)) (lf 778319) (lf 3506497) (lf 860280996711710732)) (node (lf 15906218155) (lf 7584210991) (lf 3506559) (lf 111057050353734)))) (node (node (node (node (lf 155655) (lf 1099000919389798492) (lf 155655) (lf 155655)) (lf 8929061901273685835922) (lf 140753663541484) (lf 774708756574732316)) (node (node (lf 13892722831) (lf 9395535884) (lf 13892722831) (lf 13892722831)) (lf 2072763) (lf 14020102025499227619420) (lf 9150359763266782461976)) (node (node (lf 6107389979) (lf 11409080362) (lf 6107389979) (lf 6107389979)) (lf 63228026216531) (lf 3522833) (lf 105565599039546)) (node (lf 10773348923200854310916) (lf 7852630117) (lf 3227987) (lf 1004423673115541524))) (node (node (node (lf 4764852231) (lf 945837291111350280) (lf 4764852231) (lf 4764852231)) (lf 65424633258023) (lf 16846315731) (lf 1135001675037114412)) (node (node (lf 3422724115) (lf 134149814779916) (lf 3422724115) (lf 3422724115)) (lf 1564859) (lf 2105595) (lf 113260167282716)) (node (node (lf 10537312397) (lf 129754720993336) (lf 10537312397) (lf 10537312397)) (lf 16577650899) (lf 3178789) (lf 14630469716)) (node (lf 57728185999399) (lf 8255266891) (lf 3211625) (lf 828755796300333098))) (node (node (node (lf 9597722763) (lf 13556596744) (lf 9597722763) (lf 9597722763)) (lf 66524279136297) (lf 16712130803) (lf 16107462768)) (node (node (lf 10268876947) (lf 765703198936973348) (lf 10268876947) (lf 10268876947)) (lf 12175328513094792527882) (lf 8658067569) (lf 102265856147496)) (node (node (lf 1269903) (lf 16375513168) (lf 1269903) (lf 1269903)) (lf 68725718605909) (lf 3162419) (lf 1564680)) (node (lf 8633913991695816810658) (lf 13429788193594314407980) (lf 3342709) (lf 1564776))) (node (node (node (lf 9887652997286160605188) (lf 945866977925742600) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 16711622825) (lf 16712130805) (lf 8043708236831480463376)) (node (node (lf 1253401) (lf 120953259130916) (lf 1253401) (lf 1253401)) (lf 1695823) (lf 3260675) (lf 8855401020266358947884)) (node (lf 12953329821) (lf 876645) (lf 3211591) (lf 14966423564)) (node (lf 11142328850567594852366) (lf 7449731119) (lf 1335363) (lf 122610311200838)))) (node (node (node (node (lf 1204359) (lf 9395339272) (lf 1204359) (lf 1204359)) (lf 2007219) (lf 17181843694) (lf 819747502097350696)) (node (node (lf 7600842263877932630150) (lf 6567806579146423091212) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 2072769) (lf 16980599021) (lf 105563317338136)) (node (node (lf 14698111123) (lf 129753781469226) (lf 14698111123) (lf 14698111123)) (lf 133055538446547) (lf 3408153) (lf 12885590080)) (node (lf 96218610196615) (lf 7047274567) (lf 3539287) (lf 6375915556))) (node (node (node (lf 11208417415) (lf 4697915400) (lf 11208417415) (lf 11208417415)) (lf 101717107957927) (lf 68727597867093) (lf 12483584058)) (node (node (lf 14161191059) (lf 9003001976861882023948) (lf 14161191059) (lf 14161191059)) (lf 1441222253865320504) (lf 2105535) (lf 119857237147676)) (node (node (lf 270351) (lf 852038) (lf 270351) (lf 270351)) (lf 1761433) (lf 3309861) (lf 131955757547606)) (node (lf 57727112224777) (lf 15906726059) (lf 3178861) (lf 14966784056))) (node (node (node (lf 11476885643) (lf 851976) (lf 11476885643) (lf 11476885643)) (lf 66524816023577) (lf 16577880247) (lf 85771570872336)) (node (node (lf 1237015) (lf 909820588183601188) (lf 1237015) (lf 1237015)) (lf 15772377291) (lf 8657969217) (lf 8855364989270316662824)) (node (node (lf 1826967) (lf 15838576744) (lf 1826967) (lf 1826967)) (lf 1567303803656110108) (lf 3359035) (lf 122609103093768)) (node (lf 24741897609229) (lf 16980484331) (lf 3187075) (lf 15838576735))) (node (node (node (lf 11611119757) (lf 6979977224) (lf 11611119757) (lf 11611119757)) (lf 32439015923739) (lf 2056315) (lf 119856431841296)) (node (node (lf 10330320810210796666888) (lf 6567806593440074252326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 130856783569098) (lf 3326211) (lf 136350985551916)) (node (lf 864779649611399312) (lf 942187) (lf 3195211) (lf 76972189941772)) (node (lf 131403384971407) (lf 16175194287) (lf 774708755769425936) (lf 1004418179181199434)))) (node (node (node (node (lf 872488965) (lf 76971182751752) (lf 872488965) (lf 872488965)) (lf 16443187349) (lf 8255348851) (lf 981877088682983464)) (node (node (lf 10035389081661512728588) (lf 97865930522636) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 2072733) (lf 9445872513900345131228) (lf 131951596797976)) (node (node (lf 8043618171440365453450) (lf 8707691958588081111082) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 1089990970954113170) (lf 3391773) (lf 138551351017536)) (node (lf 8486322024707362447522) (lf 16577781927) (lf 3342685) (lf 122610311200804))) (node (node (node (lf 79790579942186610048679940) (lf 120952453365768) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 9076653869361651925142) (lf 16712114419) (lf 981897979403911246)) (node (node (lf 46730922074131) (lf 111060607123476) (lf 46730922074131) (lf 46730922074131)) (lf 581699) (lf 2056383) (lf 7084324435803647606824)) (node (node (lf 516111) (lf 120959835799626) (lf 516111) (lf 516111)) (lf 51133398278219) (lf 3326251) (lf 138554572243056)) (node (lf 1384614) (lf 9224444023324234301610) (lf 3375473) (lf 655423))) (node (node (node (lf 15944059559941) (lf 909828284765110280) (lf 15944059559941) (lf 15944059559941)) (lf 12416639129) (lf 9150697582724241866934) (lf 756683907872915472)) (node (node (lf 10268893331) (lf 13556596772) (lf 10268893331) (lf 10268893331)) (lf 1810635) (lf 17249018097) (lf 131952670539816)) (node (node (lf 2214830105) (lf 8117477220718175928376) (lf 2214830105) (lf 2214830105)) (lf 138553297944732) (lf 3375425) (lf 122610311200776)) (node (lf 1351104630041640972) (lf 16980484269) (lf 3416479) (lf 1099000916571226162))) (node (node (node (lf 3154255887) (lf 120953259130888) (lf 3154255887) (lf 3154255887)) (lf 11585104751532957843482) (lf 8255135803) (lf 6346436649659320827928)) (node (node (lf 10805780629) (lf 11140644902) (lf 10805780629) (lf 10805780629)) (lf 1071978770998050958) (lf 3326217) (lf 11677630510)) (node (lf 352291) (lf 1892515) (lf 3457359) (lf 1099000914021089292)) (node (lf 1071961176664227982) (lf 16040911023) (lf 963859940119330832) (lf 122609640030288))))) (node (node (node (node (node (lf 155653) (lf 1062972121699680338) (lf 155653) (lf 155653)) (lf 11289920813158002606098) (lf 13577380161132323242088) (lf 756694357796782104)) (node (node (lf 9731956875) (lf 7748299120674179547148) (lf 9731956875) (lf 9731956875)) (lf 12953542829) (lf 2072701) (lf 9150341748868272947224)) (node (node (lf 6107144219) (lf 134151559610406) (lf 6107144219) (lf 6107144219)) (lf 184725470322704) (lf 3408145) (lf 9150449851752004452406)) (node (lf 10773348923201055662114) (lf 7315726437) (lf 3293521) (lf 1004413777510744084))) (node (node (node (lf 2483200005) (lf 81368558239752) (lf 2483200005) (lf 2483200005)) (lf 31339772796951) (lf 7718199347) (lf 927836092177694764)) (node (node (lf 10738606220) (lf 120955675049996) (lf 10738606220) (lf 10738606220)) (lf 516151) (lf 974959) (lf 864776895999770652)) (node (node (lf 10477894764999764770828) (lf 12348686392) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1761367) (lf 3473695) (lf 136353267253326)) (node (lf 31338833174565) (lf 7315742795) (lf 3309923) (lf 12819185706))) (node (node (node (lf 5033287691) (lf 11945787400) (lf 5033287691) (lf 5033287691)) (lf 35737953558553) (lf 8121147479) (lf 688195)) (node (node (lf 10182981044251920580612) (lf 134150351650836) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12027736550504384708614) (lf 1958079) (lf 7084369471799921393704)) (node (node (lf 1564833) (lf 14764703824) (lf 1564833) (lf 1564833)) (lf 8191345281055680184474) (lf 3408175) (lf 122604941836296)) (node (lf 90068884478223274941366282) (lf 13429788193594314408036) (lf 3195253) (lf 14966997074))) (node (node (node (lf 9887652990688889487364) (lf 111055641034760) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12953526425) (lf 70926621122617) (lf 105562780467216)) (node (node (lf 12282159239) (lf 16375513124) (lf 12282159239) (lf 12282159239)) (lf 1941645) (lf 3187075) (lf 9150449846254446313516)) (node (node (lf 4362346513) (lf 1062970465587101788) (lf 4362346513) (lf 4362346513)) (lf 1827035) (lf 3522881) (lf 1004396184787566604)) (node (lf 15906218125) (lf 7449960527) (lf 3539327) (lf 122609103093830)))) (node (node (node (node (lf 155659) (lf 1099008066416705644) (lf 155659) (lf 155659)) (lf 1515699) (lf 140753663541484) (lf 927831143905607708)) (node (node (lf 13892706443) (lf 828739301008506892) (lf 13892706443) (lf 13892706443)) (lf 16980074653) (lf 14020102025499227553884) (lf 95667712540696)) (node (node (lf 10537361555) (lf 111062083518506) (lf 10537361555) (lf 10537361555)) (lf 102158438020455122562727954) (lf 3178773) (lf 12482936890)) (node (lf 1368103) (lf 7315693605) (lf 3408215) (lf 1564708))) (node (node (node (lf 4764917767) (lf 990873288056143880) (lf 4764917767) (lf 4764917767)) (lf 65424633159703) (lf 16309182643) (lf 11678277678)) (node (node (lf 5570207763) (lf 8707691942095406694412) (lf 5570207763) (lf 5570207763)) (lf 1564855) (lf 2105591) (lf 981870486714220572)) (node (node (lf 14832345237) (lf 655430) (lf 14832345237) (lf 14832345237)) (lf 14430134423) (lf 3195173) (lf 16107044948)) (node (lf 57727112241161) (lf 7181262891) (lf 3228009) (lf 1062972119015325738))) (node (node (node (lf 10403029131) (lf 655368) (lf 10403029131) (lf 10403029131)) (lf 66524279136281) (lf 16712130791) (lf 16912769148)) (node (node (lf 10537312403) (lf 11140382756) (lf 10537312403) (lf 10537312403)) (lf 12175328519691862294538) (lf 8658067521) (lf 105564391079976)) (node (node (lf 1826971) (lf 14093713490) (lf 1826971) (lf 1826971)) (lf 51133398294557) (lf 3309875) (lf 1826824)) (node (lf 8633859947400709554314) (lf 13429788191944845590572) (lf 3252619) (lf 852063))) (node (node (node (lf 9731940491) (lf 990902974870536200) (lf 9731940491) (lf 9731940491)) (lf 16711622809) (lf 17249018101) (lf 113259361976336)) (node (node (lf 13745439023113) (lf 1062970465587003428) (lf 13745439023113) (lf 13745439023113)) (lf 44535523139655) (lf 3285391) (lf 119858310889516)) (node (lf 10805780625) (lf 942181) (lf 3227975) (lf 76972189859852)) (node (lf 11142328850567594819598) (lf 16175194347) (lf 734170311808974864) (lf 129757338239046)))) (node (node (node (node (lf 1204363) (lf 828739301008310280) (lf 1204363) (lf 1204363)) (lf 16443138197) (lf 17181843692) (lf 837761900606865448)) (node (node (lf 1187857) (lf 6789167508031340363788) (lf 1187857) (lf 1187857)) (lf 16980123821) (lf 17249050861) (lf 9150449835259330035736)) (node (node (lf 12550627467) (lf 134151828045866) (lf 12550627467) (lf 12550627467)) (lf 119861130453138) (lf 3424537) (lf 117660629778496)) (node (lf 127005338443943) (lf 7047274535) (lf 3391835) (lf 122609103093796))) (node (node (node (lf 13745036271623) (lf 111055640756232) (lf 13745036271623) (lf 13745036271623)) (lf 135802102669479) (lf 13724936103172250681444) (lf 927847087293972544)) (node (node (lf 14161436819) (lf 9932406804) (lf 14161436819) (lf 14161436819)) (lf 11806492703664705568800) (lf 2056439) (lf 131951865233436)) (node (node (lf 221207) (lf 15838576710) (lf 221207) (lf 221207)) (lf 2039961) (lf 3326245) (lf 131956025983066)) (node (lf 57728185999369) (lf 16040943787) (lf 3244397) (lf 1564742))) (node (node (node (lf 13624500363) (lf 15838576648) (lf 13624500363) (lf 13624500363)) (lf 66524279021593) (lf 16577781975) (lf 6346436645261274316816)) (node (node (lf 3691192343) (lf 11945787428) (lf 3691192343) (lf 3691192343)) (lf 14698504331) (lf 17249050873) (lf 11274977320)) (node (node (lf 1564815) (lf 16375513192) (lf 1564815) (lf 1564815)) (lf 16980353243) (lf 3391803) (lf 14965932040)) (node (lf 59926403964965) (lf 15906726061) (lf 3219847) (lf 15839518828))) (node (node (node (lf 774704907479523466) (lf 990907372917112840) (lf 774704907479523466) (lf 774704907479523466)) (lf 67623924949035) (lf 8389615707) (lf 136349106503696)) (node (node (lf 10330428900450345598996) (lf 6789167522324991524902) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 122059683872910) (lf 3178761) (lf 138550008840236)) (node (lf 1335331) (lf 106994141370981130044981282) (lf 3244363) (lf 122604942393356)) (node (lf 855780147877691534) (lf 16040943823) (lf 819744752043212816) (lf 1004423676739420234)))) (node (node (node (node (lf 1409359877) (lf 76972793364488) (lf 1409359877) (lf 1409359877)) (lf 2007189) (lf 7852679251) (lf 11275624488)) (node (node (lf 10035389081661512728584) (lf 101164465455116) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 16979959965) (lf 1056891) (lf 136349643374616)) (node (node (lf 1286173) (lf 9003001993354556440618) (lf 1286173) (lf 1286173)) (lf 64327672045651) (lf 3490077) (lf 981897974504915022)) (node (lf 8486285992611741450374) (lf 66528037642281) (lf 3318163) (lf 129757338239012))) (node (node (node (lf 9740061023700435124228) (lf 6979616776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 9076653869361651826838) (lf 16980549875) (lf 13825761358)) (node (node (lf 15944596496389) (lf 9932767252) (lf 15944596496389) (lf 15944596496389)) (lf 614467) (lf 2023663) (lf 94569274638376)) (node (node (lf 86441664369572614215221262) (lf 13556842570) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 67626072694859) (lf 3375405) (lf 138555109113976)) (node (lf 12349415590) (lf 1941613) (lf 3457393) (lf 1564752))) (node (node (node (lf 24740152582149) (lf 101160438923272) (lf 24740152582149) (lf 24740152582149)) (lf 16711622839) (lf 2039929) (lf 92368640737296)) (node (node (lf 10268893319) (lf 655396) (lf 10268893319) (lf 10268893319)) (lf 1941707) (lf 17249018049) (lf 136350717116456)) (node (node (lf 2214830097) (lf 990893080071340088) (lf 2214830097) (lf 2214830097)) (lf 1826911) (lf 3408193) (lf 129757338238984)) (node (lf 1351139264859291684) (lf 1135039063399415980) (lf 3539325) (lf 122607895183416))) (node (node (node (lf 5301739535) (lf 1062970465587003400) (lf 5301739535) (lf 5301739535)) (lf 12550758555) (lf 16980599003) (lf 6715371531134182948888)) (node (node (lf 12416393365) (lf 11140726822) (lf 12416393365) (lf 12416393365)) (lf 62127843434513) (lf 3260685) (lf 131953073193006)) (node (lf 417827) (lf 1990891) (lf 3490127) (lf 12819005460)) (node (lf 8781505959233624260750) (lf 16040714415) (lf 981874338628845584) (lf 122610311200848))))) (node (node (node (node (node (lf 548869) (lf 1099000918718709842) (lf 548869) (lf 548869)) (lf 12550856883) (lf 13577380161132323242064) (lf 10939990040)) (node (node (lf 9731956871) (lf 8117234002149041668108) (lf 9731956871) (lf 9731956871)) (lf 1532077) (lf 68727329366109) (lf 7084324427007554584600)) (node (node (lf 3959644179) (lf 97867943788586) (lf 3959644179) (lf 3959644179)) (lf 1728595) (lf 3457297) (lf 12214501430)) (node (lf 88255274378863047984037892) (lf 7852597349) (lf 3342673) (lf 122605479264276))) (node (node (node (lf 2617319431) (lf 909808493555515400) (lf 2617319431) (lf 2617319431)) (lf 31339772698647) (lf 16443662547) (lf 981879287706239020)) (node (node (lf 1204243) (lf 9396092940) (lf 1204243) (lf 1204243)) (lf 516143) (lf 909407) (lf 105563585773596)) (node (node (lf 10478164982626875818004) (lf 120958627840056) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 65426781003847) (lf 3490079) (lf 138552290541646)) (node (lf 22542605918217) (lf 7315742763) (lf 3342691) (lf 14966669354))) (node (node (node (lf 5033385995) (lf 12348489736) (lf 5033385995) (lf 5033385995)) (lf 66524816023607) (lf 8121147447) (lf 14362632278)) (node (node (lf 10182981046450943836164) (lf 990873288056553492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1663051) (lf 9445859000902036996286) (lf 100066832859176)) (node (node (lf 1826977) (lf 852048) (lf 1826977) (lf 1826977)) (lf 9224371956933029609626) (lf 3440943) (lf 122605478772744)) (node (lf 129205167055019) (lf 110016824881924623630630956) (lf 3277173) (lf 14765514844))) (node (node (node (lf 9887652997286160605194) (lf 120952453644296) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 16711688377) (lf 66528306077753) (lf 927820693713305616)) (node (node (lf 14429642887) (lf 990893079265738788) (lf 14429642887) (lf 14429642887)) (lf 15906611341) (lf 3195139) (lf 113261241024556)) (node (node (lf 10805813401) (lf 1098999263142936668) (lf 10805813401) (lf 10805813401)) (lf 1827031) (lf 3547567) (lf 12818939916)) (node (lf 129753983303820) (lf 7449960495) (lf 89619861889040) (lf 14965932102)))) (node (node (node (node (lf 77978150488493595035746308) (lf 666609712007053320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12416606357) (lf 16175186156) (lf 10940022812)) (node (node (lf 13892706439) (lf 6272640659568023879692) (lf 13892706439) (lf 13892706439)) (lf 1581229) (lf 14020102025498824900700) (lf 7084369463003828371480)) (node (node (lf 10537361547) (lf 11409162282) (lf 10537361547) (lf 10537361547)) (lf 133605361377491) (lf 3277077) (lf 119859250413626)) (node (lf 30239724216359) (lf 7852564517) (lf 3473751) (lf 1826852))) (node (node (node (lf 4765048839) (lf 294920) (lf 4765048839) (lf 4765048839)) (lf 93696104730989123407855638) (lf 9224480056519836713138) (lf 12215148598)) (node (node (lf 5570453523) (lf 8117513225325939146764) (lf 5570453523) (lf 5570453523)) (lf 1564847) (lf 2105583) (lf 10469670940)) (node (node (lf 8117288054694580748428) (lf 14093533254) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1108007568553951382) (lf 3227941) (lf 16643981396)) (node (lf 31338833158153) (lf 16040960235) (lf 3309929) (lf 12819251250))) (node (node (node (lf 11476770955) (lf 14093533192) (lf 11476770955) (lf 11476770955)) (lf 35737953443865) (lf 16712130743) (lf 83572547584016)) (node (node (lf 10537345173) (lf 11408850980) (lf 10537345173) (lf 10537345173)) (lf 99740291233317385788735498) (lf 8658034801) (lf 9150449844055423057960)) (node (node (lf 1237135) (lf 14764802140) (lf 1237135) (lf 1237135)) (lf 68725718605853) (lf 3359031) (lf 6375915528)) (node (lf 8633913990596238000266) (lf 13429788193594314358828) (lf 3424633) (lf 1826920))) (node (node (node (lf 10537279629) (lf 111057654333448) (lf 10537279629) (lf 10537279629)) (lf 136902151184537) (lf 16712114361) (lf 8855364976076177129488)) (node (node (lf 18143619751945) (lf 1098999263142838308) (lf 18143619751945) (lf 18143619751945)) (lf 100949364644900102929465358) (lf 3293443) (lf 8855419034664868462636)) (node (lf 12953329817) (lf 876647) (lf 3293511) (lf 122604942311436)) (node (lf 96218744414351) (lf 16175194343) (lf 734172510832263184) (lf 134155384815686)))) (node (node (node (node (lf 1335435) (lf 76970511663112) (lf 1335435) (lf 1335435)) (lf 1515669) (lf 1990771) (lf 864783498371137576)) (node (node (lf 44531361882121) (lf 8707628891700623392780) (lf 44531361882121) (lf 44531361882121)) (lf 1417373) (lf 16980549869) (lf 113259898847256)) (node (node (lf 14698111115) (lf 6789203553321033809962) (lf 14698111115) (lf 14698111115)) (lf 133055269986450) (lf 3490073) (lf 131954281152576)) (node (lf 127005875314855) (lf 6912794663) (lf 3490139) (lf 14965932068))) (node (node (node (lf 13745036271621) (lf 5369004040) (lf 13745036271621) (lf 13745036271621)) (lf 7010591510958326464662) (lf 13724918087124272316500) (lf 981890282822516800)) (node (node (lf 7748434236364146507923) (lf 93468420816916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1441222253865320480) (lf 2056431) (lf 136349911810076)) (node (node (lf 221199) (lf 16375513158) (lf 221199) (lf 221199)) (lf 16644751512) (lf 3162407) (lf 138553095848026)) (node (lf 12349415590) (lf 16846250155) (lf 3342701) (lf 1826886))) (node (node (node (lf 7453250302387237781643) (lf 16375513096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12953526455) (lf 16577781943) (lf 6715371526736136437776)) (node (node (lf 5838675991) (lf 12348489764) (lf 5838675991) (lf 5838675991)) (lf 129206509461643) (lf 17249050865) (lf 117659019165736)) (node (node (lf 1826959) (lf 134156257230956) (lf 1826959) (lf 1826959)) (lf 14832853149) (lf 3506491) (lf 122609640030216)) (node (lf 59926403964941) (lf 16980517101) (lf 3375485) (lf 16376127604))) (node (node (node (lf 1171471) (lf 115455700910088) (lf 1171471) (lf 1171471)) (lf 11585104751532957909034) (lf 8389615675) (lf 138548129792016)) (node (node (lf 10330428900450345598984) (lf 8707628905994274553894) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1071978770998050958) (lf 3211529) (lf 102266258800686)) (node (lf 303139) (lf 1925351) (lf 3293515) (lf 1004423672578670604)) (node (lf 1071961176664260774) (lf 16040943791) (lf 837759150552727568) (lf 1062972121162809418)))) (node (node (node (node (lf 2483101701) (lf 1098955282677071880) (lf 2483101701) (lf 2483101701)) (lf 134152768077972) (lf 7852679219) (lf 1134999476013858856)) (node (node (lf 87970662170764) (lf 9395814412) (lf 87970662170764) (lf 87970662170764)) (lf 1135012671697289372) (lf 1056879) (lf 92369446043676)) (node (node (lf 15944730714125) (lf 11946033202) (lf 15944730714125) (lf 15944730714125)) (lf 51132995624981) (lf 3522845) (lf 13825114190)) (node (lf 8486322021408760414342) (lf 13282160193960349040680) (lf 3514795) (lf 134155384815652))) (node (node (node (lf 9740061028098481635332) (lf 134148203511816) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 9076653868811560468630) (lf 16980582645) (lf 1135020366734786638)) (node (node (lf 46731190542357) (lf 120956211920916) (lf 46731190542357) (lf 46731190542357)) (lf 680003) (lf 2023647) (lf 9150359772062875484200)) (node (node (lf 1319067) (lf 129755928952906) (lf 1319067) (lf 1319067)) (lf 104576584825608357357961242) (lf 3391789) (lf 9298276037806919712880)) (node (lf 1507497) (lf 68727060930667) (lf 3482023) (lf 778320))) (node (node (node (lf 24740957921293) (lf 945857082320945160) (lf 24740957921293) (lf 24740957921293)) (lf 101717107875993) (lf 66528440393833) (lf 9297915697060171284496)) (node (node (lf 12282175639) (lf 14764703780) (lf 12282175639) (lf 12282175639)) (lf 1663117) (lf 17248952513) (lf 138549740404776)) (node (node (lf 4362346525) (lf 1062970465587003462) (lf 4362346525) (lf 4362346525)) (lf 778331) (lf 3440961) (lf 134155384815624)) (node (lf 1351139264859291660) (lf 1957999) (lf 3359103) (lf 1004418177973239864))) (node (node (node (lf 3154239499) (lf 1098999263142838280) (lf 3154239499) (lf 3154239499)) (lf 16845856939) (lf 16846315739) (lf 7084306412609045069848)) (node (node (lf 828750302635278484) (lf 120957419880486) (lf 828750302635278484) (lf 828750302635278484)) (lf 184725470322766) (lf 3293453) (lf 136351119769646)) (node (lf 1368227) (lf 1925283) (lf 3178833) (lf 14966489108)) (node (lf 1466419) (lf 8855513644349823500462) (lf 10939924496) (lf 129757338239056))))))
set_option maxRecDepth 524288 in
private def p14558 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb322edc0910bb5279e0a580a2937f07340e483b9137d279601c809c93c70adc09489e18a3a158a087c3f113910436086810f0031149607385248b7716ec20349df88a2131a4eec3eb05dd276e1f581ea93b30e844ebc4e90a592756295841f0b4114de29b852693a7138c295818a93a3133415b49cf80f6026a4e6c10308ee09ea4e5c4cd138d272626f8412938f0adc24689c58b7215724e1c1c304f526ce08889b29383134c4e045038a86140a28bc14f01fd03de28b80f68b7b0f842de4979856e25e404d49c1932a170420349bf82320d1a2eec3d9081d147e28f85dc937b042c23d827a937707040f349b992f20ada4dbc111068d26d60a5809e93670b441a349b1871a07644b989830799175e16882fa827711dc246813b0bae150c0f549af85a226b608c8483068d26ae05f8126932b057c4c4c4d3056d25e6284856283f302240fc496d8a82158234ac123118119fe08281288b7b01f417744098b7a10222f2c1030251178e23e83468bc3127415b45c18aca170228bc5170ac5177e1f981f88bb70ff40fc44eb8b4e13aa2ecc1ad11c114ee29d852882d705ac15c45d5827a1692285c09b080e142c2e045d380fa02722e6c3f10825171e1f981f6891f16e424745bf89160e2c246459f871625e22cec35f0d290fee15383fa849319fc1244597854226520e2c3ad0389159e012896c859f05dc4c441eb854e07aa162c2bd059d0b0615d82c084630aec1624191854a08c20bcc179032107b615381ec85970af41654277854609da0c4c177031106160bb8184831705dc0c542b585420ad2159c2a105650ac615082b085870aec16142ef86c60bba290c5670a4115962b385648a17159c285413d8b3e04f228ec59f0a3915f62cf857c8ab3167c2cb45098b3e142228bc59f0a2d003e2ac800e8a6b156429a45018ab2140227dc55909f513be2ce84ee8b3316742cc45858b3a161227fc59d09fd16f62df85bc8af716fc2bd45418b7e15022dcc5db0bb116562ed85948aab176c2aa453f8bb614fa2d1c5e10b4513ce2f084f28aa717842a9454f8bc2153a2d3c5b90b8d160e2e685828aeb17342ba45818baa16022d0c5d30b41138e2e984e28b13174c2c444a98bca12a22d2c5e30951168e2ef84a886eb168c1ba45a18b420dd2294c5a706e9149e2d28374827b149c09e45258a4a04f2290c529027913ce290813c801f13cc00744ef89de003a275c4eb001d139e273800e89c7138c0074279854609e213dc2a304f50d061af8340867f0d7c19f432986c20ca2178c36305e10b2615e82c8859b0af4166430d857e0c3218dc42d063525ce1c6897283f70abc0fd41f7855e07da0fec2af03f907260c081c8839b06040e641cb8302072a1a1c36506850bd61b482f485e70da417942f986d20be211cc2ad047108f6156823c847f0ab411f428185560a020cfc17f033d066e0bf819a834305fc0d041cf8302073a0ccc17f03310cbe1b3832e846f0ab411b423b855a08ea105c18304150d161b28344868f0d941a34971855a25c2382c3f30825152e05582050a96031a2e8c0a30062067228ac5d10a29148e291813c8b23167c2c845518ba21542367c16d01451b2628885c88d8b040c093451f8ace147a34ac10b08f60c2419f469182da03fa347c2ad01be08da2e7c5d10b9d19fe34786910cfe091c33e469184a60934362468f84aa092c128868e8d0b10b4348424984921a12348c0b5062d14ee2ac853a8493092412782450d91092636782490e09054e0a3815301fd1a16348868504861a524d4c367066d269e1b28367062526961cd8399098d08160be82049347059c07f49a181660c5a4cfc5af09f3167427c499d926e2504176894a87f701ec0f643f787f60fdc1c1499b908e025c44e487f8996122a288c59d0a2121e643f8323063e21e243fc875064221fa4ccc4b709720bca4cbc3e3054e01ec0f54995899a0ad22a5c0a50a19071602481c4814b174c2a540a1814a050c050431b816a0c6a117c2a5045d264e2ad85438bc2150a4c8c14502aa027a28dc5db0a35263e0b8898d8112028a4c5c8dd11fa069c426419d82fe067215cc2a905710bee1b4809105f526261c48188930f061c01e89858a5a13de2ea84f688230fcc20849838b6a14ba4c0c177036606224bfc1b3030d25f600d809700c925ee1ba85b30ba616824bcc487064610e24b9c177004625ca4bbc403074a0f222dac5cd0b6925d608e80d089db13b42e3843892e707640c5497188b203a411d496f864202b4063496d871e062a287c531082b16e428743cf87e210420fdc3f303f50f2e027807486d70f3c1b583ca881f103c257841492d70e941e6457186de0e7a278c54b0ba6170a000c39309e200020fcc2af03f10bee1fe82fa85ef0da417b456f8b3a15ba2b4c5d30ae11396272856891a715a42e985a88b570e9c1d288d289e315bc1d084f10b5d001e2b585728003001c00083930585162e1d084e989d216aa2b5c4e90ad515de2ba85cd0b1507d615781f48a6f13c42bb45078ba614da073c5bf0a0d038607180e70031037607280e10031036e06e80db003104ee09d813708ee09ec24685530bc2175a15bc2a1056d244e44881d9122525a644588e303ae233a0c3c177030d2206018803302b1203e4b4880f0036007c440480f92d22084011880e92d3007401080251021) (q (ReplayFast.packedGroup 6 0x1d6c3fe83890366007c3c484fb0b621e8c3bb47898eb600a43d68789007d1f163e2880b0642200a3e2c323063e201a3cfc36706ca0da44e38315134e00541be82d90faa0c8c3cf875f0ff21f1440047d58f361d6c3fe87f50f8b06cc1768a3b14ae15be2b785328f5b1f843ad801d1479054e2588367097e054a337c09705da100c337415382a61e9e23883368eef055c0a3875b1006202417282dd0eee1fd43fe809f0cd11e2e22e89a88f1303ac3c0400b83660e24510800b147d1e1e51c81888f0b04ac03a4783864210da3c0c36708de0cda3b5c3930f6d1d1e50e81888ddf16d41e246eb836628ea206c1b30e990f361b283690e410c6e09682e50ed50c2e3fb833b100904b63c7812d0f9e0c6c1858a67079a008c3ae84e7036619b429984f9007a025c3ff430b8efe1d1c0968a6706360f343e78059098612c420681e70616297c3e2430b82ee0e243db83a707261f0415f836706ca100c4bd86eb06161bba3a3c12d14ce1e9a1e6c1d903a61eb218dc2dd025b0c6c3bf878f025a008c3e783890f721f540ec8973074a010c1e6412d86ca04b2017c2ed005d16ce17685b30ad229521e6c3650a6614bc27f85b500d20f3408e848506b51cce1c283670ea61d5c3aa8043074a100c4bb85b30ad20b3439683090e6519b61c4897e89cf00a43f643978766073a18dc3970f161e143e7831b0f120cec3c3805902ae051c1b283690f061d1c04f8a688637010c15e836706ca0c6c3c0831502fa029c3a387830f0e006c176802909ce15ac52b43978fd601640ab814706d20e5c52f8a6b013e29b43fd87e90eae0bb404b866c94db1fac1cb8a6b14da0c74400805902ae051c3f7809f0ebe19a617680970cd129b63f5839714d60cec1b2872a8e3b0bb438e4a6b94be1fcc3fc831d0fe201640ab81470ea6027c04b8670872f297c40187f500b2055c0a383690ffa027c1cb47eb843a1dfa333c3b307b90e5e3ad87eb012e0bb43348666805f00bc1cb82c28cd71074364896e8cd30d9c1b283690cd20c24335402b8056138a534c09705da19aa356c059028e05341b280b9024604bc19d831f0d5913f603484fd082a0322533c36506d201541dc82d894cb025c3284a63938a1222530c36706ca0c6a364c6c90871276e10c849a832f08ec11e8209032e0e0a041c08313b527ee04183eb13f5158626184b108190ace26982b2881310242b04a5f86ce0d9424c49c7884e269a24cc0b3062904b624c812d06b509be2668475138d05be0b7826f057126d609f89b48acf07642b34a2d86e60c32514c043074a28b24bdc97b145129760e683770339296e4eb818694b3025c0354a558086295252bc39300520b0a52ac3a5059529161c98a4493f30e544fc4a5387260e8239cc4590e7129461c7841f03120814052c0a50a55293e4e884f30ab5278e0af89e2949b0e9c1e6444186fa110233ec0f10cf9292e1b88204942b009c0d38a149493119c21b47a583b2061a157c7a5055d1ed6021833b05990abe157878d0f960e243a5801f030e14ac299852d09ca13e427487bd0f6a291e1c98029073e00f417e82c28793260c1e44a45805229123d2c7cb0f1a06cc3a547a387261d8e201839e877700f44cf839e855f1e343d1876307760aba3b1c7a303a207243c681d30f490abe3d181d103921e343b181d5055d0eee17282df07760aba522c2ed058528be2ba85ac8fa30b943e8452787260e7a003c00705950abe3d181d103921f443d282e503a61d9a01dc0eb00750aae2b7852683930aac15682af039628bc0e44a4389f229022bdc57b0b1d2906014803e947f009407881af142928f601480f1007d0eee25d82ab098a0ab415781d1147a0ddc1dd81a10022072251ec2ab055e07440ea81cb0f4928ee00f82ce9473275c1cf4a37875a0b2a51ac0970f7927661c489d9059d28ce1c78188930b26140c34a3186c6020c09e4a21804a03c45104a2f86ee00440d0496b871a062c4c1896a945b14ac299852f0ad213fc2da82cb00ca0bf41e44a278086289a515c393058128a620183c8944f14cc27f806884170aac15680b5085a082a4ddc05913750f1e2da83c6944b107c0558a25040a153405285110b8603141298436944b091c12280c50d9210da511c04f03912886062850f059d08c61c980290461287e0c58437143b169c2984a1b883e10da151c2a308ee168a2a7c54f0ab525e6269816512f107de0c0817f03ed0c46188832e891b11dc2464a1982860bda4eec08313b9285e00f81af071e285601f8a13930a0622508c10308ee09e2507c1c31399283606b8445065114a629a8528941706bc4704a09908e24a40d988d6940f0d3c1a68730888f093406a84470321281645381d911c11ce6074832e85a7044416983468e4b01bc05046758e7219d417e872494070ff404882f8937b070c4de49ff84f627fc15b4a0184f627fe2aa855c93fb0ecc0e6454187c6070c0ef853d0a82150c2b081eb026626224fdc99303d5127e0e181df0a7a15042a1856103d6127c15b45bb8b4616ea292c525013527e6013817893ef07d40a7823e93eb0edc0e749f388ea12324f5c9eb024d04ee0e1813a93e307042ed49e98386265c4f4827a85ab0b5408b834693df0b4425584af13db0d1c0a582f68a3f147c09449eb8a3a155a4f4c5550a8914de0a5834685e30bc417783930a6e) (ReplayFast.packedGroup 6 0x71600d803c82f705ec0e2491b87e6030a440c881034109fe13f89f492270e3c50f442b820627ac4e64429885610a426348cd87d6063c1fd4127824e146c2ae82b089bb1134225838284cf09ac0df416b89ba099c0b5470989aa126a0d2c709034a06c40d588cc83fb05fc0fe490182ca101a47cc165056d143e01281890a1e0302474c433133902660b289b90131110622083dc91a30ddc1ee48ad85fa25e2384c9290e12235a28fc15d00be147a099c3b107b904c60e184d307c604c40f58133026e27fa098c5450a8615542ad827b02622622064c08313ba15f42a4400b80161f3a061c4db08250016064800501851a5634a88a6911b1b6436f834f0d3d1dc645381d312211afe1da86be8413114c1044723871a1c8a1acc47d06b10c4622c877081c7038c18842d389020b4a0d2c901034a23823adc497043d1c260d488f88e0725a4381891303a622a2031c123018e0034031469d869a1b620ebc1d70fd5092e128869c847f083411f42438496090c12887088a770e640cd41c5875a14ec0e246bf87321d6a0ebc8d103ae223235dc38900521d8a33dc6bb0cf6094c35f47eb91d222b40e9891a8e0725a40ea89128d23254c42a81b311c5101e203898884971c641258702848f1b3436382470db9101e2e08406887b012451b40e581ca0282216c2e309350fde1c7895681cb0b942168095096e12bc25e82e309361fac1498213043a10f421f80e504721e7c4bd86910491039625e817f07320fdc072819a933f0e640ce4987835227623b2c1a70ec9260620188548bb317644298981105d17664c385d91199261e0d981a71201261642981b1105d26060d981a9108110e620e843892ff215441781d5108525ee49588f9108e235c404c1a7101125de4a481d5121d202e0d987629013009c3fb4805874a24323fbc38d0ec7007c3b1442d814213dc17187f6816b10b405a4803871a06223fec8dd03b2228a3fbc7eb037d1fd6470891103aa254a3dac8d903aa242a33cc6790f691fae25b84af13b51f862a989bc8813134c20489948fbf150c04147dd8206278a3eac0ab14a1101e2698406885f02c4068440589a610120cbc507085d04d612c8135032d19e60b1815f0cf11f161a889aa816b02d418c47c1819e268a01fc985007d0ad626982b48a0f02cc06844518a0e11423dcc01f130d1e7e0a0879e8f6b1a4c0ad86a68f5b06040f3451584d206fa261c0710141013626284b7098612bc28a404b809a012c0ac47a5876a073228ac9a50341036e06d85150031005600a80d0827f04fc4f346318302060c31b854f0c6103d612980f48f4706040bf818313ed145606580fe836f05fc0db430f861e10ba07ac0bf02c60d442cb855f0ac6145428e80f481cb08ec11c80e5033915be334856f04611e7e0a780a28f370ebc1ee413582fe060c11c40f5826a03d2185c3f906150ae613182b88f3318a41c14209841208ea3b0c18102fe1d823cbc43309151e561aa83468f2301440e6448f8992058c24787908a47283c08185550a4509de23b82768f23094c2cb411182220d5c1a3435986b226da074c0e9047d1e2e06c83288f13058432e41b984b206e23c0c3470686044c18b477787262762033c02900ce149a247c48f0ab91dc6074823c878f0f1c297451f820a147c4f94765803e009c3b1ca13007904d609a81268a9f0464140406b89a2058c035444789ea00f2035c4470a9e0ad2033c99f0079000e035800300cd1d8604481f48eb707c41ff4757811205a4051439f872a0e7a096c0ab025919ae190866a8eab0e1c5244753870a1d8a3a2c01b14b11cce50289528e47008c3d2471d804a0622356c3850f4519be1c289768cdb0a9c5184669803e19b2228c1ad13f10c46228831085a70d5c16945e582be27422b0c357136507160bd81c489f7103c27bc2e5014110360a48141025d0c6e0da8a0a86170fd41c141cf809e073a0b7c4dd02dd055e0af85e4825b107c102409f815a02ac3ec400b898612c409684f700160ef4205866f0f81002e096856109ee271c04f8797001608643ee409f89ee02e43db8157028e0534185809f06360bb43dc82db025e0b743bc84fb10110c6e1b4871e86170d941b482e305be0b9440487f706161c72096c7b7138e0d941b4812d063610343ff877905c60b7c40487f706160bb4390440d825a158420687c1070a1edc3d185a90b62139429a8a5705da19a43b08771003e061c53381d50ec919a616f87b88ac3271c3db836506d21d5c334812d0e8a0b9417182df0ac21d743ad87530eaa100c176833b0e4519a64e3875709ee1d54334875d0ac219be201872c8cd30b9417082dd0e8a1d6c3568752881b19bc20686688cdf06c40da87488cd308643c84567867628b43da44fb8246299227bc0b90f6e055c0a3836909f60b8c16d880f0cd2271c1708561013e159c27b87610f2a1e7433787968acf02e440787490e8a1d4c3af875d0eaa05dc1c481d91452159a334c2db098612c433487490e8a0b84205875d03b21cca334c0b9101e0b6c0ab814709ee1d843ca8799013e19a43cb44f7871206cc3bb8a4109ee14b44c0477783660e243b580eb031214b4274878b074113ee3cf87c50eee0c7c3cc87570ff60e240d9801f005213ec01f80eb01e21e043ef44fb89ea13ec27285b114ae1e8c176880505ba1fca3bbc7c50f36))) (q (q (ReplayFast.packedGroup 6 0x158c2ae8843121e233c09e853f012e00d401b8109020e077c2778533100508b62f881610aea0364308807700f60a9c00b811d00be01d435d822b0506148c30a422b823a121430b829f0e9e11b430d40d980ee17c403d82a7052e0a6414782870c12187c30b861508921794081855b01b218142ba81f58ee613ca06cc077054e1a3c19986130c320d8406c410f821e020a0eec22d095106e632585ff037218e209ac15d0c1d032616882e88107020c0fa864a81070a74064828b05320a6c31e86290c6618e42ff816500ee0a340e1849d010615142aa89c30206183a064c29d01920a2414b864d026a18f202ec077038601ec456855b0a8607ac1f383e907be154c13b855d0b7214fc23b84cd02ca05d40d1840b077a127c0ee848900ba0e3c4ea8a32826b17fc31c86290c660594266828c8193183c32685ff053a032416c846d050e04d42b1822b053a18e209ac15d0a3a04d4311863700be0d3c33f4135826a017c3a7864885b3177414f40c98c7a183c32685ff02ba0324143863900ee08ac2b1855b0a8618cc30e8103119a19b4151c4df0c5d03262ff80c9002e01d431482a3053e11b4307801706fe0b6402f88a105da227a151c29f08da1894306863f0c6a101c31d429d851e005c1488075050617fc03b81810c5218cc3e9860e851b01dc0e189fb056d07d620280c8837301dc03d83e3120207d44bc40c9837203241438632819317fc0dc80c900ee18a4319860f00be11b40ae89cf0c921414082851b0b3a04a20dcc5ff051a06e4139c2990c9906e6146863d0192183c1478639020601dc1f58363045606e4266855b04e60a8a146c5ff019201dc31e86290c1e070c0ae805f0106140c4e740c9852217fc03b835f0c9a18f4146829d0c6618a40e180c901060b1c2a283590aaa26f4324435f86be06e60bf898b02fe18bc0dc861c86bf01dc31c863d099a23e42ad8543119a18740bf81ba826b0a7c236807700f60a9c1bf86270c1618ac312862306be11d4082815d0bca0fac266878b0ab6034c2d1844304e604d43104405880a17fa28fc34f0a3d0ee6086812e80ab01541dc81cc884f0bf432e42ab85560b0a186c0ad06190c5e25e84af08e10c262138316822f045c184422f8abe156c2a88553045d0dae243836a8f4705fc2ec4045830605fc12e80448d1f060c0bf825b0d1d075e0c081d68f2b12dc20943f588fa1e5215ac38912d107860b282b4809f013c0f042d787ea0b5a3b9c2ff0f7d1aee17f877280c70084031464782b61f12321c1b30d7501ae122806a8c63070c14486328c5b25dc46e46078fc6243a2e0c181119d15d60c1817f01aa035c30980e90c31137e0c1817f01d2191c06980d7046e096c30342b9932607b2152c60f069e192213ac47308ea11dc31842738ab6150c2b182a700f605941fd822d845a04f2115c4cd11f217942f741f78aea10f20fac0590f5902460e880170302137a03bc62d012218f4321861d12ae192c1f08363030605fc0c0876103ee07d42ff85c1097a12bc25b80770296050c3d182810c5e18cc11582b90c7108ae152818302fe06042698165123e243c47e827304ea08a411585d492af05fc0c085c68c8718b40bf81810b8e190a456c4cd11f1190e316876102fe192c4c585c18bfe18b4048840585fa18f2159c4050b820aca2cec6490c1e0d34321440780be1d3a0fec165080d024604883fd03f9045e08b859c8fc7228c0e988dc8f5b0ef43d6444f869e113a13cc4cb07861222117c279045d11b608c87e28623265c18881de88d711ac23684c683530e541c481a907411cde1a683510e6d22460af815d0cc91f8e0c1818109060a02224c15f02ba17e20f0c1e104fd0c26224830883cf01640f347d380be1f360e188908f170a840828a4e83ff154c50881ff043d0c26184878a8f27242446b81d5125515e648488d703a62272203c3e1080d036606c84f2889f11d4266848a8473017c4f14045889e08e2015c0450055003e007857905891c160bb80230086274a294c177071a0e94294818a8af7007c1c683c9030d137e03a870289af05844f243f187e20bca18cc42906310ec61d783b1098d11661ea838285af023416b82f68823137c382432987ae135c20842ef888a035c17e83e100fa0bbc2bd832881d31164074476d948614ca3b4c36713bd101e17e84068ea31cb438f82fd0ce11d3e2668105069e278a39cc07d115912864ca810314010c4629f854484f3128413c425784ae0c42240c38d0901109605a8738814b02bc05284248903008c0ec848083fb06040fe4747889e08ea3a1c38d07921c8a0b1c16302ca193a2cac38f0e8e10e22c6c0ad064210741864587871206cc33489d714a5045e2ca858c8227045c08945838912271415b457f86160be22b9c3f905a20bca089c11300310bfe17f87cc8a6f0bcc17a84b70a6d1206514897288ff14d4401430188fe12041c142ff8602100c1b182ff0afe13944bd874f0b0e1e4a2b5c56d0b060bfa180c7d305ca0b74180857f09ca15a42b589570e8515ae1b087e30ea10c063b485730ad61d0c180897b0e9d1d0e1b0874304621db23b4c7690602255c3a847e384621f8a180c363012e0c022c3c40306c60bfc2c389a38a6a1baa2c0c5810ae5255e1b1835f12ad071604b81c492f70d8c1b08a2a92d306c438e495780860b22212c4250409) (ReplayFast.packedGroup 6 0x6bc00f838f031214cc27c8a171482139c3b787e709021f92001c78f0e9a007c3d980030f9e1dfc3b581b301fa04ec4d440038e9a04e406980030ef21f3c3b7877503661bac4eb86ac8007000c3e787ed020e1ffa001c01f06ce25cc0ec85330a2213fc09e811d000601a400680c101d600e419b845d0f9e1dac4ec413d92e614b427480810f920d9416d87cf06b61dac0d984850ea626c41d287f0827711744ec413981020b8c3e4413590021fe43bd84811019043e00f89d8820f025c32140e9803e285206cc58b0b89034e04082e10f91033e2b485890acd02be0ea8a4c813f06cc3ea4081801602041a484b90962126c16e80ae81030204067809f0e61033e1b28737019e0d2c35c40cf86ca1cdc35940af810202bc06780d301d203641a683cc81a71fe418e80d281d30bb4074831d0fdd034e3f98a5f01a503a63f780d314be1fa206cc3690d55033e06787fb14be2004069c3230efd033e18e8800815f020405786af013e1cc41eb83bd0e5a0da438f83e105261c4c4e082ed0f6d02be040809f0e620f5c1b3835d06ca0da43a0829305161abc38f872b0e521cb4389870d020a0f844ca84d308f6158c2ad85590b460d0419387b6813f02043578365069e1caa048c07d07c20f0c285408180160202041c025130d0206040877f010600740128748810702bc04f8349029a051c040812f023a0b943e78091082a144429885c902a60834041859f0f3a1bac3ae409189620d9c25f8005018e03ac0488337041a11c2057c09f069205340a38081025e0da416f87f910021fbc176871e813f0d240a68147010204bc1b383650efe0c8c18f880714c20c4c16f82e50fb6105c3f787f9100220343af817d057600a43e783a505da0e143b582aa81230d9c1b280a7062a027a041c417083a107c4d387d88103085c067821d00ff12c425f8471135101de17e871e80d701ac0c681ba80c309441ce82b280bb0f441c1404586ca039421f84d508fa126c263803787a6137201ac43b0705003e3d18077006e0174301829305160a6c14c85f90bee17bc2f9815f0206003c2ab85630bc2270a007c05d006e180c14585f7030605fc28e8591006a003c10080af0bea03a434780450bf617b45068600806b017401b8603053217cc03b828b0bee070c0c18181120d003e0ba805d006e180c14c85f3053617bc0c081830bce005c03a82930bf2057c03b828b0bee070c0818091010201fc007803500c213bc2a6853909c614ac0bf808301a628cc0c4836d040a03643f5822311ed036602e80370c060a642f98077051617dc0e18181092e2452069c05d006e180c14c85f300ee0a2c2fb81c30b81020e0bf8181077a076446581d70446292c0bc40359112224c09280b9004a02ac3ad84e3112e14ac401400f80ee024403f80810272017401b860305260a642f9829b0bde0a2c2fb8103038617e40af801700ea179c01a81750302090410c8259056217d42ae822f0a7e0804101800f111204a4092889903be0094275859e801f017401b8603051617dc14c85f3053617bc0818077052617e40af82410562156c2a989c308f226f42fe803504b217d40488139045e080403f80810386179c04182eb02ea0604030800f05a22432048c05d006e180c14982990be60a6c2f7828b0bee040c03b81c30bf2057c01a82a70122034c120826904b20ac42f685f50ab603542a1813d094e07aa069c05d006e180c14d85ef051617dc0818293053217cc0488077038617e40af82a7030605fc0c080d30bea036447987a9122e089c09e40d980ee0a9c0bf818101b204f4114822511e903660bf81810f42088c3d540d380ba00dc301829b0bde0a2c2fb810305260a642f980910bf2057c03b82a7030605fc07482370bf6034c1b0813c80bb036402e829b0c1d017602e862901b20a2c319805f00ba036414d801700ea01dc0c087cc81b300dc326409180ee070c2a4855703d6128c4e1405d84e600de2ff80370bba192c01b82870c6600dc02e8297026a02442b189890c71024614b813500ee0f8c03d863913120ae414b813508ee132c03b83e300f60a9c4c485650c1e040c0dc82ff027a0774151405d851e00de02e8291021e024414180370996192a01bc0370c9601dc1f183c3027618ca048c01700ea1214041837f06920a9416889ef05d217341ee405d806a1214041809101b2017414f846d05490176144834900ee17ac31486390c6601740b284cd056e27bc2ad87e10c910366048808301b2041c16889990ac1041e31c864902ca133415b855b0aa601dc1c0837f06f60a2431989bd0f310366041860f090a0a7c23681830302036424e847304ea11d41408627020208e206cc485053e00dc31c81350306060426689cb04720ef4080828109560f3a048c48506fe06041ee80370e06024402c864b00ee0f0c3188310806f0e041bf837b0f3100d606c8037006a187a06cc0d90c2201dc0c1817f030203ac3478613020e182414480cf0c2a070c45b88cf11e2241c05582230a1e24241c782191229041e3478613006e187c06c86110be201dc0c1801702fe060408e805f00ea08ac14182650c2a070c449888f0446225201bc0d90c2217c403b801703020a2c14d861500ea1f4c30440358be218140b0857501b2184403b807b0bd20a9c0ba8181045a182414882890c2e18543b988ad0386)) (q (ReplayFast.packedGroup 6 0x58c34942438ee223820f2c66507621c5a019c1e5006606fa117c31508661d420f2c3db052e00cc06081e50cba1b5417081ef01f303e436f403384320f6414780328457041c4a241ef87d22512028c1ef00a1060e1bd887b036220ea0bcc1790ea10246265809082bf023c17a407f829601fa07bc3b501ed02c60c180b0821b0044086412782be049a048c2fd012101161aa80448453090c123422786fe1aba0f9c9ad08fa0b541cb41e98de2198417e86e682f30df41a88314826b221c4598321115d03de0f98790813f25b40ef4061895a08aa02bc3f905e500ce019821703a209ac136825d05ba0b94170820d08ba0f7c09a817b02e60c8c07b86d48067027c1ed82e105ca0b7401980eb042e07441de8297041a015c29b81350342041c2ec888c80af015c18a867502f6041c2198060813f09a40194057917a252c4a2832302f1013612f82fb009900ce00782dd05ca0f540198271044e078c04f8057045d027e0198217041a09c414b82dd03420b94407822105c207441de813502f605cc0838323072a1a5409188131116027c44d41a185f60982026c2f305ea00c402640338376078c16e824104b20a5c143820d0065041e452894f11be21440838930826b21344968029026905ee4aa88e5126e215c08388aa826b251c45e894b1272228c46e891f070e04d20b9c8231106230445c8107116900ce1ea83db001e07441de833709c205cc33c832504560f4c0bd803307060c9c08f8675062a11cc3a88433057e26743884033831a0abc1bc80e3045200cc0d0417b87b6003c0e881e91406065422c8417079e255448a88e5126e25041c4817a87d3214404b88a487bf0f7c4a743e790ae214418e884e87bf214446f858712610f4e42688dd125a15bc4a343cf8ea20c542198674879b19c433b834b0ce50f2635b83510e79098617a82f3011e267a0bac9a109320de40ba419d834209840ce43c791ba251c0d9884c8777237c4a781b310a10ec617e8710875b193c34b82fd0d350e5635886a50ca207f435440618daa1c4c39686af00c2281c1f083e30e560e0638f85d70df50dfe35c834b0d6503de389872d0e0e19c434c80d501ed0df635a865305fa1aaa115c4b5097a1304115437b835e06d4475436d8d5e017c33840f986a21a7a03ac3a51361012e07c804b00e900d627d800f006a030a1b4c4cd0b050d7e417884303a6204a0a7c35f0d05015e0a7805682bb05743274367871a0f240c54365874a15ea1b1c3c7030d09d608f827486c3237442681af12490d7e363824d0db9046e4cd89248067004408d803286bb215441781d910250d661e184cb0a3d0176226844b00b90d060448790864f0c2c179431b86fa0f7215fc433057d0c661ca8786862b1cec33b82fd0e4d0c3e187892881070abc3be87cb01061e32189c40312a10c4620188c2861f100c4954007926e241448a800712810c0e09e849107b906a60d4838914b50bfe4a388a7090224f20cbc42f032d0b6636d84270da105ee1c9817a826b02ac12a410f8366043a015c2bb005501fe0f781348043008403f40af871a02ba0a9c0df02a5017616c805c85d30bf42de405383c6014a16cc4fb001d093e3b0800e823f063408f4127849e049a12ac2bd0e09094e0ec874282f70af40bd425184a219ea125c2530496093c12a871884a71b3436e82530d0509161228706857f13345318596845708ac06c428187e614ea13ac0330339033606680188197032c00c425184a21b94127868a84a3094412a8686806b0fb41f78034823f0abc08f4149857a14a206ec34b0dd9033e18f80ce80af052402b80dc82d321844ae81b311cd01be03789b502d1045634186cd048a1b1a060c0c11411043602b810d022a0a7a103c8ab11ca074c48a41dd853e081c14040678712007c03341ad835a0772033c1b300cd012617683030b0210f2003c3ad000d00be14f820d04e9001e02482ed000e00ba15cc2ed14aa1604181424b84961a4a159c16d01b5020e1ca808285630e341fb42ab82c2194a152c0150f0908b6116829e85471b2c23b86de853b1b3c043808501b50a362678468816f083410b80b684fb13c42cf4277892e04f41ee42758906153a139c4ab0f290726019819882d305a409741358392050c09a423f8f020c4a11ec259037d04d63c88377026908be11f823c833f047c0cf422d841a0a02115c76908aa0e0a0cbc21d032d08a6180830e844f115c229838282270c04089834680a709f40298396844b124c24a80d8812705140aa80a280a3014404942058d92031a100c6ef0b5907ae25a84ab08e1078629389a30b6107760138395077500d601a8316816302c400c41d78ffa25220bcc945127205e445141c38f6a24d20dcc38f0e3906162da856c83030aec15f892e82f3010c091802109f905d61808346819f02b40918021019e143406341598286145a07bc03902c2093c07b81e082a7096c3e040d386a202a2019c0330062034a0a6c8e512aa06cc42b4147871a0612001c00308d504f600183b08277000c18c404b8006012a09cc003085104d60018880823f000c4d240d98006131a069c00302b1030618d8984815313243cb4081870e036421b407f8152047c063400d86de0b2a005c3730595000e3a6800b0f1e000c04087c905c60b8416d807f001a04d203fc24101d601fa006c78f0006) (ReplayFast.packedGroup 6 0x247c3428149041a0d820a4c3330d01031e298884d11ba1bac4a340a592862134052894b083a237400f838f048a22f40568321049214ac29985310b1214442d3830d018e10e41a7894505c20b6c17189491272075c01e81488493091445e88dd014a252c1e381b8848b085c0528947129623741c7884d124a06d60d7852d09d206d449640a58432250c12288bd109a237400f8361124a251c4968215123e0b3c3bb80a50279091642688dd003e08641b0892501e2251c15a853309f2290449640a5849a02920f7c3990561037606e81ef0cc108f644886a683ef1344266873e83b30c4c4a741998b2206aa0c3c1d9030d064617082e5080206442ec88a5129e237c47f838900460c620c8c5d901f1037606e86e882eb05d41a240678366019a0c7ca4505da07dc2b64183831e0fec2528190812b02540c18198830f025c1c681870f7214cc004825a822f09040df4035848206fc08b82410069045e207822504e60b7419b8241022e0b844db422585220922111c5b30cdd082e48e88b303a623ba0fcc281139209c20edc53106e613b2012c025037214cc288852b0b1216542c6834f12dd07263b985d483871dcc2dd41bd8ee614920d6c7730a4106ae3b985a4834b1dcc2d1419b85221a82002c11d0009020e0fc80830335067e1fe86fa82a3009c0514145848a1a62037c21900dd04f6375801f0ed9020e04181c880df020c037413b810609d207bc08304bd03a6041827681b3020c11240958106067a022c0830089000e04180028117020c09e4089810604ea043c08301b1021642a80f1118501fe4dd89cc80ab280c02a80f680cf06944eb8722807b251c1c9892c804f00f402c802711ba238c4708403010a022404381d1028a070404584fb02a2076c0dd853d0d861f7c369402780920214044808703a200f40a28095004e2154429884d08060544420839f0b5e16141824049871a0e244a9402783a200f41a08377028603a40338049004e01fc4814049809203a2033c1d1012a019c0a8876511f9019e00f8095080606b403381d111f605461a08377028601fe15f823d00fd03a60428089010e074401e814501d200a44994145834629742ec40e9812a1d8a024c095101500f604a862d12fe1fd40e180290092007c0d98067007a100c27a84e5148a0b7c49f4049838618b43fa809511c6233c201804905be236a049c5310b4e0982041c78d01061f2c1c4845d01261ec4157818d055a0aa43a581bb04e203ac07440838106024c10b87b081271f2c04987af0426024c3d782110efa082c3e187d7070e119c13085cb0a6a0ad43c64093855e06ac120818d055a088c0a280930ece06f43a58991146a195a0a2c2af04461df415781ab048206340a88145055a06f43a580ff0cf90bbe17c837c836b119c0da8a52858b22a404b89488587107c2a5400d80520032100c3a504010afe4c685d08097024c02541f387b607ca0dbc1b7137d0146018805083e70d540f94135826a0afc462831f11610afe18e832311090ace43c882d118a0c7441542b1875e0ffa14ec853012e251a13fc2dd05e5094e3a8831506960f3439082fd0e690036021801b012e003422341a58712100c2b8825282ab052c0a1812e81c328641dc400d8ad2139401482ed001a0b0a030c0e100c1024e049827f043a0b7c3eb84bb098a055425981a505c61f443de82f70f8e121c18a427f898a12cc20940dd81ba1bd2132c4c3006503de17980f705e9072603781be823f12d4256811f0391098620e8782835f0e3c00f81af031103ee529852714ae08c41778a40809703ec058804a84b713fc4be41a788060d9201fc027034e00fa127c38d06c5091e0118a27030d08de011801f102508d613f8708840b107c055820480bb11c402e840a83c7078c33340f981f21b520c3c023030d00fe00f803e83e30eac19e830d0aee0b120e7c921108a06cc46a41cd916a23040d98822839308d40cd41c79116204c0d988a680df085c03741b7876e07320d2c2e5085902de13086e880df028417180b70142130c0d184fb012a04e417282df00de12141458a23036e069420186f1038625fc32185ab040101be050809503460b7c172813900de098c14f89ad036e089c0d2840310a2237c03389308273071c4a340b781420b9405081bb032606543cf813f049e130c131826b034601b400c80b70272121414580e503f2073c1d18163012a06dc0e381a5080608041e2884911b216dc00f847e834b069447141c791ba2134321892c836f214c4998029048d04e605081830eae04fc12784fb053e08b427081c703e204e41c141a590aa190c49a4183896e013c0fc416d87160e144aa4159874e2012058c725098602c208bc42512e102c608b81b702da028c0ac813f131a024c3cf8085010e02c411b81c9034a1874159411784ca06dc05082e301420b7c172813f02da2634049825b0392176404a83330306045c14f89ad1119060e0c188df10a2202447f41178516178c08b41b782da09a40db829c84030e1420182010d59098637a83510d41089e1138a070e6e1caa08bc1170da9060e43e88ed12be190c4b241178dae1a7c36386d90d960d3408b4169830605a2030c061065d08de11b823b0736174212fc4b509560c0a123c85312a61fdc47041638562238c1c288e082bb058c12381610cc9056e0ad815c848f)))) (q (q (ReplayFast.packedGroup 6 0x113c1b4872b07820efc180857300831cb426982a10ce21904322804080af040c05c81e70249000e02b872d0ce200c438980330e1a00dc14f81d100d61abc4ca855b0aa61cc44e68a110ac611dc2ae85b90afa134c0b282a10c821914007805f0862113c1b483c1077e000c020c7510e3e0f8439c807d08120694020842105e1000e21d830b000501ae35789950ab6154c3988a110aba16e4081816508ba09ac12e826d00a21b5438386990e56089c09380390406113c05e89131075017e4ca81ff0ab5015e0188033006e0a7c13286af0ce200c4389872d00661c344ca85630a3a040c0b280b9024a156c2a9803700fe1cc2028c55b0a86158c284855f0aa20904135825d04da1b54383869901aa00e40c18057070100de01887130e5a00cc38686710d5e040c269800f087e0a64374836d04721ce41a4871f00a21c241de80370a82067a028c72d08e604c425089f10df500ce018803301d60a24028828b0e61014635786710e261cb424285e50aba14fc14386e907860db41ac81fd018e1cac38f81c1090604644d781dd045a051444e82e70f2500ce19a8698806300cc37d828f00621ba2019c16b0d5e1cb41498731051e00cc141870c8067040c23b8016806305ac1b686af0ce205bc34c80db0e5a0a4c39883590e5602442eb871e802f19c44f486e880230044134803105ba0b940288017053600cc170821700d6086400882730222047427d840104c6083406e805f0c0d01ae135801080a30144019801707a2072c144803080a300c414d811d0022005c27d840105ba0144134826304e600f417282e1042e26dc10c820d00bf203c062817b02e608ac1918699079a1cbc389806b012e0b0c42240519236005a019c3d9002d00c600b83d90022098c00881bb002e13ec018803d05c2004413982dd05ca003c01981950326044c113822a8067041c11382d5036e00ba018c3d7002f13dc01982dd00220ef4134826b04c6096400b88d106360f7409984e108820b84045845b000e0cac1a1803d04a60c541d681e50cea08bc247401789ee0044134821905ca085c14d8007007a0df41d68751017e05ca008c03d00220a4400882e505c201441eb821702aa0f4416e803109ee00cc061805f002d030e01884f7006627f402883d700220b94170821905ba13dc0198273136e100406e80e30189017e14481ca80a3004427b8033001e0b7414d83dd0f36085c16982e505c2014416c8253077501460af80e080230b8416e805107ae004407c893b00be24c417681a10da1017e1eb8190802301441eb803109ee00cc17082dd05ca176402f899f0776071c00880b70f4a038a02fc4f7006601441eb82e105ba272414f89ad044e0eea028c03109ee0b8402882d906fa1d442ec811f03de036418a83510775014627b803304fe12f425780e9000d00c6028805f09ee00cc007827306520b9410b82e10186177c2e3814b028600c41dc822c8187014419484f705ca0b74170821707e6030c139821900a60d1c0868227020d0436194811d025e050c0b381fb03f20884119810d0daa08ac0bd832302e5043640781c7077605340e783cd012e208c19182c280a313dc019805080bf13dc019841100a30b9416e82fb01360b6417085d90ea2071c1dd80e30cce014435f829b03e60bbc1a6805f0ce5038e1af824301c6236c46c818f119d038e1af803d03a60b74486891103a606cc006890a81b7056c155405785fa174a02ac2ed059101364c08852808f100c01e403f8362007c334803f035214ac126845080331e6c00140078066003c16e815f00ae0bec17a82f300aa0c9c04684bd095e12dc3cd82e105ca006406d80e3007a011c0268007042e1764134810d0455011e16e8337033a0a6c0cb826b0456011c00385d9021b05cc19186d481b7003c0af801901c61e9c17a814302be036a07dc1530451017618b805c81df02c4007833302e9009618e8024809b01340d04017802e0432076c42303e1039e2f289e10c8d03460a880a0818f017c0ef40c59142204c453889f1156071c1c3852711a6291205dc1a10bb102ce15b898903ed021e1a8842a806f135401b808680bb136c02e40a5924610f4484409b83d206842ec86bc81270df405f83ac80f3024c0dc403d807a011c0df821b041e252c03c891e807b011c01e8117124900f645e80b311ba213400e80470346029418387bb071e06e4295852d09ca13a44a3892d007a026c09e40b38432252a04dc7770462295c293841b0832118c50683e1033101e620f803c808f02cc04d88bd128e23741c48177078e213449680290576007405283070f761bac09c813d0a5614cc2968161017603b427284f909d2138c07d8079008e010c0de40b3928e029442680b311ba0f1c00f8217124a24b4055894b06120cac19683330662085411d814e8157119c3bb403d909a251c46e86eb0a5a13a429984f90a5613941c4801f02ee0f1c05283070f7624b401e81390576294c52b85270b4203ec22f846307ca0e941d581c28137026c45e8947014a02cc46e80ab124a03144a5830906560cb41998331042a08ec11280d0818b0e240da884c8157026c10b88bc8137213405580ef01da029418387bb128e23740638415125a00f43758139021e14ac272823114ae283403e858f0b26039c0d68021013502ae052884d003a031c20a80c50156) (q (ReplayFast.packedGroup 6 0x9c03780a105c600bc01380b1002609c41068219042e088401a802a802f075400b80ae806b009c0088691029a0eec0e781cd083e09f40964013814201c4013820d014200ac01a845d005e00442ec869102c605340e7817d083e0b7c17183bb090e10d42d38013053e26b41134013804e0974171806d02fe00440b180e509aa011411a80950106004c1c88089030205641ba403588de009a017c0a1005e00ac17183ba805f00ac0178035052a009c0b8801101a21a84376834d0dd100d626c898f02e211f42ec813f027500be0b88027002203440508071016d00ae05080270d3e00d4015813f05be0b8c1fa86d5017e1a7410b88be80571b7c0508071016200dc33c84850082223427d86db014201640138241005607040174037898600da020c02700220104050807109f61b6c01382410142016402181c1016219e4015c4850d9a1af4015809f0b2d010e0508071008600de0b88027002200da021c485014201640138241016219e4366869f0b2e158c28e815702521b2c08081050db2120c143822c804f06fc05080c109ee009c020c171098600de06886bc806b02c4341402789ee030426186bd004e028c01e84fb018213dc39286db01620504026830f022a00d43a3842f0d0602140788403118100d6058824a8067006436d403186de1d4a016c95312aa121c4a7402385b6237a003c56b1489000600084f7000d0066000840e802b11dc069400d89ee0004003803c80030b7427d803d000e0034008801500ba001c1f882e5080200440df80c10dba000406280970cb2196c474865e801b0f5c003c00d000e00440df80c105b1001e24b8006801b09943cd82dd05e609940f4800d002b084c10e8018801b0b740e8813305c200344db82e50cce0f743cd800f002a0bdc16b808f019a055200ac3bd062a094c105822f0cea0cd40b5828902ba07944e5826f005900360e882e102661e6c16e800d044e27b40bc400d85ba074433382e105ca0054108879b041600341798750801b0b94170831b02661e6c16e801105e608bc33a8331066a08fc04982b302d2231c09a800d119100560e8866709ee0b840088031002a001c16c8751062a0df41a88168802b00c400c82e105ca005416e801104ca017401a8033016e1ba437a84330046259c0d888ee806700cc103403585c2004436e872f079205a2019c4670485008e17080b71166259c4b088ef12c60e240118000806300440df401580220b8413282e505ba005401889591232256c4ae818f10c100c60088579016d005600c84f705ba004400781e300a601741d982e1002200540778227124d005600a850700c20cda00cc0110032087a016c4770e1d006601680110eb6099407b8019088100b613982e5002206fc06084f705c20b741eb822b01f2044420683cd0f8200d408d402b8d7a0f0c36f4025870a15c41274023805204f412a824701d6029c4ba4021852e141a005c04b0549000642b802305c20004411832310a100061728023101e002c1c781890a5615a400082e105ba00c40128043004220b44158829104a0cec02a402180860af41c781890a661444295856902ee0044010803310c21d64433887110ea0bb4056896f00f203b416584e3005604842308465075200b40e44033819e213a012c86d104e0094435403185ca008c005800105c20b7442580111092010c183880f071e062429885a70a6614442958569006221843ac882d10e2008417682cb05920dcc1d483ab067e10dc2ac846108ca06aa018c823101e0e3c0c485330b32048c10f80b506720d4a005c02300020b7441a883f008620f4170883b10420c8c16e8835106e00441c3883108ce20cc1c9800b145e0e82005c39305da002c040402380020b8416e8011004620c441e8833106e20d441f883b08ce0e1c1c9804305da0e842d484e50ad20b04164832506720cec24c88388047000417082dd0022008c018885910c6218442d885d0726010c17682cf0a5613942b482c105920c9419c833b0932217a018c00105c20b7442b8023071e062429585310ad2169c018886910ce2194233804313b20dbc1b882cd0eaa0d2c21a403180460e3c0c4852b0ad21394055886f10f621cc02182ed05960b241b7833906760b0443b83250931000616e82e50022206c40f8811102a20641c7881d08ce205c17680010155006e0048064802f260c0c54003802e0a6c001401780060474019870d0e5a00c438984d30ce205943988477115a158c2ae85090afa16e419a8699002e04dc08581090e5600dc1ab805700a210c413c836909160ef41a980410b3625e404e8501003601a202bc01104d6010426b86d480a307ac0888561058e0ba438f4037915a15742dc847709a6016401b8739013210c438f80390daa158413581ea806f09e403986e8802f00cc38687310062000c23b87130ce222b42ad855304f6070439682970dd2005c1e186fb03fa00da020c0c900ed00de2ed871e80071abc019870d00621c4c3968671132a156c2a980370e6228444e681c10ac6147423b855d0b7215f4269816508ba000c1a4835b0fba1234362887f0b7e0ce4028805b077e289450d80410b860bac16885690149000e01887130ce200cc38686af0e5a26542ad8553006e1cc44e681c1053e09940e885630a3a284423b855d0b7215f40b2800f00d6000c02b805f0862) (ReplayFast.packedGroup 5 0x20bc03288128033006402e404b80320142024c0190e59000e00c800280830064378403f8032016a01dc019016500c600c8052804b0064025402180321c5a00fc0190df9005e16d893c800b238400388a712aa0014008801d0012230400b80650091005e03a893c800f0b8c16f8005002200740b68007002e23844aa893d129e214c10b801f118225ac19181d10fea013c0208111023a19ac102894d016a248200bc01905c600f40028011003a100c00b885710a2085c41183230e59005e00c803d000a004400e8403000e0b8c16f816d0e5a005c01280211262085c19188b8804b24ec10b83231175008620183a5148a06141e24017928205341008936800f006417182df007a0014008801d005a100c01d80310e5a0e4c00b899d000e250200bc4870866043c46f4005807e011c4948005001a0072002c95510a606bc2998511003e0e3c1de8025114e0b7c171893d005a253c00b802112d6244446081d100820c8c0788004804b255401e83bd10a606bc29984ff0a22016414e84810012009449e804985b6253a023c019018206fc36d803d00030004201801c807f00f4470800100c2007201dc857090e2142018c937090e24c2012c95511820c8c0314009804a002400e80310076215c4aa8067007900ee10d8019018206fc36d801d007a061c026403180320074455821b038e229c0df80470db5009601e801d140a100c0124009807e00f400e838b046e062c29684e90a5e16d416d800908060dac1b383bb0061002601f82db007a00741c58237031614cc27f84f90862214c4a788a7005a0a743a2897d00ae0474004831d129a085c28380c1007500fe01e801d004a100c17f4025842e017a010c01d007a002c01088510776253c0d3893a80170744005402180320074243803d071610c4012804d0e5a017c37883e701fa0082012c01f031625ac296893d09d206cc2018024803b215449a801d11c6254c1628642803b007410b80190d220b7c01e88e312a624ac0df804903a200fc48181a100950126005801d91c61a4402489531186215400e82cf0a5614cc296803d09ca13e42748a471269002e095800a80bb06fc02e4065890e0c8c02b40618806017e0df80c1006500fe1c4803e805300a451f4057871a25cc0ed89b080270114009805680bb0304025405180a202ec36a402b91820c4401e401382ca00aa001c0130005002e009800a80b7004c04d4057802608f2007c00f0afd015600780ca80a7004c0f2405180261d42025c01305b1011600988908087004c3c4404180260f2a01bc0130ca900d60098660805f004c331402b8026194a013c0130cc9003e00780138e4a))) (q (q (ReplayFast.packedGroup 4 0x1a8c00b86e10bca15742dc86fb002a009a011c2990e01007e017801f00330a5c00c401f802e1b840118701003e134c47c85630a3a059437d86a306a20cd434680bf0d8a009e14386f68047005c14c86e080430a3c00cc0170dc100260028047001a23840038008801f005c07d829704a1002e013800f0d9a002c01c83350d25002e00b86e3001e008400183350d260a6438d8019017e0d44022800b0a26146c36282870e15008600b86e3052e1a9a00cc3310e29003e01e80210062006401182410452037c104800f02860234047805501fd008e0188a03004e006438c86cd073a1be41f18023031a0fec19985470e2a173c222828c804717643664019804e1b34125869300720014423400b81ae02fc0794007807a001c005807305be0b8c1728219018206fc02f80190d3e012c0ec85370d39005e006801703a2002a00bc005007a0074030873280170044006801d000a00f416f805f061e013420188e112660e34014802b001600fa008c1bf000b086401e8011003a001c0028853102620bc1ae884910ae00241118016800b004410b8163000e00f4002888b114e227c0e3800103c1001600e803d012e001445a88e111ca236400082b90092236c1918022800b00f400e80670009005e02782db10950016002802d0902005a027c82310a2) (ReplayFast.packedGroup 3 0x44002801d0182005c0a3853309fe13e40198007101e005c01e8001009a229c04b801b0389000e00f80150006005c0cd40158032005400b86c1003f0a3c0014015800600541478017006d005600b86bd0d06010c001803d004a1b5405f8021002a008c03d801e8047040c14286ca80430a142ed86cb0382021a00fc0330daa1a0c0218003054e0f8c32385190a8607d40f680d501ae063436382570dad000e341800b0032007c36f869f00061b7407a86d480070064341801f0dbe002c34f80170d7a0a1c365810301ce000a00fc017052e1af200cc01705321af200ac01500421be200ac0170dc2008c00f86ff0032)) (q (ReplayFast.packedGroup 2 0x3e00280348017001435e4009800a1bca003c689000b0a3c0048007000a099c060800280130cd4003c0090482001c06081bf0005001e0048515001e004c120800b050e0a6401d855d0b7203040034009800a0022000c00111c10036000882e8013000446b40078dba03e436a86df054602a2000c00d0012) (ReplayFast.packedGroup 1 0x11002e001400680010006001c136800b073a0022003c011002e030400540038022005c00180070072003a002c0050081)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14558 : (runProg 6 (evenMask 217) (s14558,get4 s14558 0) p14558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h48 h82 h88 h90 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u106 := (R u102 (R u100 (R u98 Z1749 98) 100) 102)
  have u114 := (R u102 (R u100 (R u98 Z1750 98) 100) 102)
  have u66 := (R u102 (R u100 (R u98 Z1751 98) 100) 102)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u98 Z1846 98) 100) 108)
  have u116 := (R u108 (R u100 (R u98 Z1858 98) 100) 108)
  have u68 := (R u108 (R u100 (R u98 Z1859 98) 100) 108)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s14558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6652 u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1247,Z2859,Z4042⟩,⟨⟨(R u15 Z317 15),(R Z6884 u82 82),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1499,(R u127 Z3164 127),(R Z4930 u106 106)⟩,⟨⟨Z618,(R (R (R Z7317 u24 24) u88 88) u116 116),Z618,Z618⟩,(R (R (R Z2052 u36 36) u38 38) u48 48),Z3380,(R (R Z5505 u48 48) u112 112)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2538 113),Z3690,Z6120⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6731 u68 68) u82 82),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1341,(R u49 Z2927 49),Z4262⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R (R Z6951 u24 24) u88 88),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,(R u63 (R u15 Z1563 15) 63),(R u63 Z3237 63),(R (R Z5084 u48 48) u112 112)⟩,⟨⟨Z682,(R (R (R Z7498 u24 24) u88 88) u116 116),Z682,Z682⟩,Z2146,Z3460,(R (R Z5828 u48 48) u112 112)⟩,⟨Z969,(R Z2671 u36 36),Z3765,Z6235⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1394,(R (R Z3012 u106 106) u114 114),(R (R (R Z4657 u48 48) u106 106) u112 112)⟩,⟨⟨(R Z480 u26 26),(R (R (R Z7092 u24 24) u88 88) u116 116),(R Z480 u26 26),(R Z480 u26 26)⟩,(R Z1786 u36 36),(R u127 Z3259 127),Z5207⟩,⟨⟨(R u79 Z743 79),(R (R Z7545 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2321,Z3531,Z5922⟩,⟨Z1023,Z2764,Z3832,(R (R (R Z6376 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨Z264,(R Z6825 u68 68),Z264,Z264⟩,Z1429,Z3075,(R (R Z4795 u48 48) u112 112)⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u102 (R u98 Z1967 98) 102),(R Z3316 u112 112),(R (R Z5323 u48 48) u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z7793 u99 99),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u63 (R u15 Z2420 15) 63),Z3617,(R Z6036 u82 82)⟩,⟨(R u94 Z1110 94),(R u63 Z2814 63),Z3881,Z6480⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z6696,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u90 Z1265 90),(R Z2884 u24 24),Z4122⟩,⟨⟨(R u79 Z334 79),(R Z6902 u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u94 (R u90 Z1532 90) 94),(R Z3199 u30 30),(R (R Z4948 u48 48) u112 112)⟩,⟨⟨(R u15 Z632 15),(R (R Z7399 u24 24) u88 88),(R u15 Z632 15),(R u15 Z632 15)⟩,Z2084,Z3397,(R (R Z5648 u48 48) u112 112)⟩,⟨(R Z888 u26 26),(R u49 Z2545 49),Z3697,Z6148⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6741 u68 68) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1355,(R u113 Z2952 113),(R (R Z4298 u48 48) u112 112)⟩,⟨⟨(R u1 Z411 1),(R (R Z6957 u24 24) u88 88),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u127 (R u79 Z1589 79) 127),(R u63 Z3247 63),(R Z5165 u106 106)⟩,⟨⟨(R Z695 u30 30),(R (R (R Z7509 u24 24) u88 88) u116 116),(R Z695 u30 30),(R Z695 u30 30)⟩,(R Z2212 u44 44),Z3467,(R (R (R Z5839 u48 48) u106 106) u112 112)⟩,⟨Z974,(R u49 Z2712 49),Z3793,Z6299⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z6797 u24 24) u68 68) u88 88) u99 99),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1402,(R u63 Z3037 63),(R (R Z4694 u48 48) u112 112)⟩,⟨⟨(R Z485 u26 26),Z7148,(R Z485 u26 26),(R Z485 u26 26)⟩,(R Z1893 u38 38),(R u63 Z3265 63),Z5245⟩,⟨⟨(R u79 Z747 79),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2348,Z3542,(R (R Z5964 u68 68) u82 82)⟩,⟨Z1070,(R Z2776 u38 38),Z3848,(R (R Z6388 u24 24) u88 88)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R Z6853 u68 68) u99 99) u116 116),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u90 Z1434 90),(R Z3096 u44 44),Z4877⟩,⟨⟨(R u79 Z557 79),(R Z7236 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R u102 Z1974 102) u104 104),Z3320,(R (R (R Z5399 u48 48) u106 106) u112 112)⟩,⟨(R u79 Z786 79),(R u127 (R u79 Z2447 79) 127),Z3642,(R (R Z6047 u24 24) u88 88)⟩,⟨Z1129,(R u63 Z2824 63),Z3907,(R Z6580 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6714 u68 68) u82 82),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u94 (R u90 Z1320 90) 94),(R (R Z2909 u88 88) u104 104),Z4190⟩,⟨⟨(R u79 Z346 79),(R (R Z6932 u24 24) u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u94 (R u90 Z1538 90) 94),Z3208,Z4989⟩,⟨⟨(R u79 Z648 79),(R (R (R Z7408 u24 24) u88 88) u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2125,Z3418,(R (R Z5728 u48 48) u112 112)⟩,⟨Z941,Z2594,Z3722,(R Z6188 u82 82)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6752 u68 68) u82 82),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1366,Z2965,Z4470⟩,⟨⟨(R u65 Z440 65),Z7026,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1627 u24 24) u30 30),(R u127 Z3251 127),(R Z5175 u106 106)⟩,⟨⟨(R u15 Z726 15),(R (R (R Z7535 u24 24) u88 88) u99 99),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u108 (R u100 Z2276 100) 108),Z3493,(R (R (R Z5849 u48 48) u106 106) u112 112)⟩,⟨Z985,(R u113 Z2731 113),Z3800,(R (R Z6354 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1412,(R u127 Z3056 127),(R Z4761 u106 106)⟩,⟨⟨(R (R Z507 u66 66) u106 106),(R Z7190 u82 82),(R (R Z507 u66 66) u106 106),(R (R Z507 u66 66) u106 106)⟩,(R u102 Z1899 102),(R u63 Z3271 63),(R (R Z5288 u48 48) u112 112)⟩,⟨⟨(R u79 Z752 79),(R (R Z7562 u24 24) u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2367,Z3575,(R Z5999 u68 68)⟩,⟨Z1076,(R u102 Z2782 102),Z3861,(R (R Z6394 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z6865 u68 68) u104 104),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1445,(R Z3119 u116 116),(R (R (R Z4885 u48 48) u106 106) u112 112)⟩,⟨⟨Z579,(R (R Z7293 u24 24) u88 88),Z579,Z579⟩,Z2002,Z3326,(R (R Z5412 u48 48) u112 112)⟩,⟨(R u79 Z792 79),(R u49 Z2515 49),Z3661,Z6072⟩,⟨Z1168,(R u127 Z2840 127),Z3982,(R Z6604 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z6723 u68 68),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u94 (R u90 Z1327 90) 94),(R u49 Z2914 49),Z4230⟩,⟨⟨(R Z374 u24 24),Z6945,(R Z374 u24 24),(R Z374 u24 24)⟩,(R u94 (R u90 Z1544 90) 94),(R u94 Z3223 94),(R (R (R Z5038 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z660 79),Z7430,(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z2134 u97 97) u106 106),Z3451,(R (R Z5748 u48 48) u112 112)⟩,⟨Z964,(R u113 Z2633 113),Z3747,(R Z6212 u82 82)⟩⟩,⟨⟨⟨Z158,(R (R Z6758 u68 68) u82 82),Z158,Z158⟩,Z1389,(R Z2990 u26 26),(R (R Z4538 u48 48) u112 112)⟩,⟨⟨Z459,(R (R (R Z7086 u24 24) u88 88) u99 99),Z459,Z459⟩,(R Z1657 u88 88),(R u127 Z3255 127),(R (R Z5189 u48 48) u112 112)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2295,Z3505,(R (R Z5869 u48 48) u112 112)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R u113 Z2745 113),Z3823,(R (R Z6372 u24 24) u88 88)⟩⟩,⟨⟨⟨Z247,(R (R Z6820 u68 68) u99 99),Z247,Z247⟩,(R u90 Z1422 90),(R u127 Z3063 127),Z4776⟩,⟨⟨(R u15 Z531 15),(R (R (R (R Z7206 u24 24) u82 82) u88 88) u99 99),(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1923 u97 97),(R u127 Z3294 127),(R (R Z5303 u48 48) u112 112)⟩,⟨⟨(R u79 Z757 79),(R Z7656 u99 99),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2384,Z3613,(R Z6013 u68 68)⟩,⟨Z1095,(R u102 Z2795 102),Z3874,Z6428⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z6873 u68 68),(R u15 Z302 15),(R u15 Z302 15)⟩,(R Z1470 u30 30),(R u63 Z3139 63),(R (R Z4917 u48 48) u112 112)⟩,⟨⟨(R u108 Z595 108),(R (R Z7308 u24 24) u88 88),(R u108 Z595 108),(R u108 Z595 108)⟩,(R (R Z2028 u99 99) u104 104),Z3357,(R (R Z5460 u48 48) u112 112)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2531 113),Z3670,Z6096⟩,⟨(R Z1179 u88 88),(R u127 Z2849 127),Z4006,Z6628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6660,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1248,Z2871,Z4046⟩,⟨⟨(R u15 Z320 15),(R (R Z6887 u24 24) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u94 (R u90 Z1527 90) 94),(R u127 Z3166 127),(R (R Z4933 u48 48) u112 112)⟩,⟨⟨(R u15 Z621 15),(R (R Z7318 u24 24) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z2053 u36 36) u38 38),Z3392,(R (R Z5604 u48 48) u112 112)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R u113 (R Z2540 u97 97) 113) u114 114),Z3691,(R Z6136 u99 99)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1343,(R u49 Z2929 49),Z4270⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z6952 u24 24) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,(R u63 (R u15 Z1569 15) 63),(R u63 Z3238 63),(R (R Z5098 u48 48) u112 112)⟩,⟨⟨Z689,(R (R Z7504 u24 24) u88 88),Z689,Z689⟩,Z2155,Z3462,Z5829⟩,⟨Z970,Z2700,Z3771,(R (R Z6238 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1399,Z3018,(R (R (R Z4658 u48 48) u106 106) u112 112)⟩,⟨⟨(R Z482 u26 26),(R (R Z7093 u24 24) u88 88),(R Z482 u26 26),(R Z482 u26 26)⟩,(R Z1788 u36 36),(R u127 Z3260 127),Z5219⟩,⟨⟨(R u79 Z744 79),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2342,Z3536,(R Z5955 u68 68)⟩,⟨Z1025,Z2768,Z3842,(R (R Z6378 u24 24) u88 88)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z6826 u68 68) u116 116),(R Z269 u38 38),(R Z269 u38 38)⟩,(R u90 Z1431 90),Z3082,(R (R Z4809 u48 48) u112 112)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u102 (R u98 Z1968 98) 102),Z3317,(R (R Z5369 u48 48) u112 112)⟩,⟨⟨(R u15 Z764 15),Z7814,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u63 (R u15 Z2421 15) 63),Z3618,Z6042⟩,⟨(R u94 Z1111 94),(R u63 Z2815 63),Z3885,(R Z6571 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6700,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1287,(R (R Z2906 u104 104) u116 116),Z4126⟩,⟨⟨(R u79 Z335 79),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u94 (R u90 Z1533 90) 94),(R Z3200 u30 30),Z4950⟩,⟨⟨(R u15 Z634 15),(R (R (R Z7402 u24 24) u88 88) u99 99),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2095,Z3399,(R (R Z5659 u48 48) u112 112)⟩,⟨(R Z889 u26 26),(R u49 Z2546 49),Z3701,Z6156⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6742 u68 68),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1356,(R u113 Z2955 113),Z4310⟩,⟨⟨(R u1 Z414 1),(R (R Z6958 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3248 127),(R (R Z5168 u48 48) u112 112)⟩,⟨⟨(R u94 Z714 94),(R (R Z7510 u24 24) u88 88),(R u94 Z714 94),(R u94 Z714 94)⟩,(R u108 Z2218 108),Z3488,(R (R (R Z5843 u48 48) u106 106) u112 112)⟩,⟨Z979,(R u49 Z2717 49),Z3794,Z6303⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1403,(R u127 Z3045 127),(R (R Z4710 u48 48) u112 112)⟩,⟨⟨(R u90 Z488 90),(R Z7173 u82 82),(R u90 Z488 90),(R u90 Z488 90)⟩,(R Z1894 u38 38),(R u63 Z3266 63),(R (R Z5254 u48 48) u112 112)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2354,Z3553,(R (R (R Z5974 u24 24) u68 68) u88 88)⟩,⟨Z1071,(R Z2777 u38 38),Z3849,(R (R (R Z6390 u24 24) u88 88) u116 116)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R Z6857 u68 68),(R Z273 u38 38),(R Z273 u38 38)⟩,(R u90 Z1435 90),(R u108 Z3100 108),Z4878⟩,⟨⟨Z565,(R (R Z7287 u82 82) u116 116),Z565,Z565⟩,Z1977,Z3323,Z5405⟩,⟨(R u79 Z787 79),(R u49 Z2510 49),Z3644,(R (R Z6048 u24 24) u88 88)⟩,⟨(R Z1153 u24 24),(R u63 Z2826 63),(R (R Z3959 u48 48) u112 112),(R Z6588 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 (R u90 Z1321 90) 94),(R (R (R Z2910 u88 88) u104 104) u116 116),Z4202⟩,⟨⟨Z349,Z6933,Z349,Z349⟩,(R u94 (R u90 Z1539 90) 94),(R u94 Z3212 94),(R (R Z5008 u48 48) u112 112)⟩,⟨⟨(R u79 Z657 79),(R (R Z7409 u24 24) u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z2130 u97 97) u106 106),Z3433,(R (R (R Z5734 u48 48) u106 106) u112 112)⟩,⟨Z949,(R u49 Z2597 49),Z3724,(R (R Z6199 u82 82) u99 99)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z6755 u68 68) u82 82) u99 99),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1369,Z2977,(R (R Z4498 u48 48) u112 112)⟩,⟨⟨(R u65 Z441 65),Z7033,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1628 u24 24) u30 30),(R u127 Z3252 127),(R (R Z5183 u48 48) u112 112)⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z7536 u24 24) u88 88) u99 99) u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u108 (R u100 Z2277 100) 108),Z3495,(R (R Z5857 u48 48) u112 112)⟩,⟨Z986,(R u113 Z2733 113),Z3810,(R (R Z6356 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1413,(R u127 Z3057 127),(R (R Z4764 u48 48) u112 112)⟩,⟨⟨Z512,(R Z7194 u82 82),Z512,Z512⟩,(R u102 Z1905 102),(R u63 Z3273 63),Z5289⟩,⟨⟨(R u79 Z753 79),(R (R (R Z7564 u24 24) u88 88) u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R Z2370 u38 38) u48 48),Z3589,(R Z6000 u68 68)⟩,⟨Z1082,(R u102 Z2787 102),Z3866,(R (R Z6395 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R Z6866 u68 68) u104 104) u116 116),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1464,Z3124,(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R Z587 u44 44),Z7294,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z2024 u99 99) u104 104),Z3327,(R (R Z5413 u48 48) u112 112)⟩,⟨(R Z810 u112 112),(R u49 Z2518 49),Z3663,(R Z6075 u104 104)⟩,⟨Z1171,(R u127 Z2841 127),Z3986,Z6608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6724 u68 68) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z1330 90),(R u49 Z2917 49),Z4234⟩,⟨⟨(R Z377 u24 24),(R (R Z6946 u24 24) u88 88),(R Z377 u24 24),(R Z377 u24 24)⟩,(R u94 (R u90 Z1545 90) 94),Z3224,(R (R Z5051 u48 48) u112 112)⟩,⟨⟨Z669,Z7432,Z669,Z669⟩,(R Z2135 u97 97),Z3452,(R (R Z5749 u48 48) u112 112)⟩,⟨Z965,(R u113 Z2635 113),Z3749,(R Z6220 u82 82)⟩⟩,⟨⟨⟨Z162,(R (R Z6760 u68 68) u82 82),Z162,Z162⟩,Z1390,(R u90 Z2995 90),Z4630⟩,⟨⟨Z463,(R (R Z7087 u24 24) u88 88),Z463,Z463⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3256 127),Z5197⟩,⟨⟨(R u15 Z738 15),(R (R Z7542 u24 24) u88 88),(R u15 Z738 15),(R u15 Z738 15)⟩,Z2300,Z3525,(R (R Z5870 u48 48) u112 112)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z2750,Z3826,(R (R (R Z6373 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨Z258,(R Z6821 u68 68),Z258,Z258⟩,(R u90 Z1423 90),Z3068,(R Z4777 u106 106)⟩,⟨⟨(R u79 Z539 79),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u102 (R u98 Z1955 98) 102),(R u127 Z3295 127),(R (R Z5307 u48 48) u112 112)⟩,⟨⟨(R u15 Z759 15),Z7663,(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R Z2397 u106 106) u112 112),Z3614,(R Z6016 u68 68)⟩,⟨(R (R Z1097 u24 24) u30 30),(R u102 Z2799 102),Z3875,Z6448⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6878 u68 68) u116 116),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1471 u30 30),(R u63 Z3140 63),Z4921⟩,⟨⟨(R u108 Z604 108),(R (R (R Z7311 u24 24) u88 88) u99 99),(R u108 Z604 108),(R u108 Z604 108)⟩,(R Z2029 u99 99),Z3359,(R (R (R Z5490 u48 48) u106 106) u112 112)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2533 113),Z3684,Z6100⟩,⟨(R Z1180 u88 88),(R u127 Z2850 127),Z4026,(R Z6632 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6668,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1259 u26 26),(R Z2881 u24 24),Z4054⟩,⟨⟨(R u79 Z328 79),Z6895,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u94 Z1528 94),Z3177,Z4935⟩,⟨⟨(R u15 Z622 15),(R (R Z7319 u24 24) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R (R Z2056 u36 36) u38 38) u48 48),Z3393,Z5606⟩,⟨(R Z886 u26 26),(R u49 Z2542 49),Z3694,Z6140⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6739 u68 68) u99 99),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1344,(R u49 Z2932 49),Z4282⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R (R Z6955 u24 24) u88 88),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,(R u63 (R u15 Z1572 15) 63),(R u63 Z3241 63),(R Z5141 u106 106)⟩,⟨⟨(R Z692 u30 30),(R (R (R Z7505 u24 24) u88 88) u104 104),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2189,Z3464,(R (R Z5833 u48 48) u112 112)⟩,⟨Z972,(R u49 Z2706 49),Z3773,(R (R Z6294 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1400,(R u63 Z3024 63),(R (R (R Z4659 u48 48) u106 106) u112 112)⟩,⟨⟨(R Z483 u26 26),(R (R Z7094 u24 24) u88 88),(R Z483 u26 26),(R Z483 u26 26)⟩,(R Z1789 u36 36),(R u127 Z3261 127),Z5236⟩,⟨⟨(R u79 Z745 79),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2343,Z3538,(R Z5956 u68 68)⟩,⟨Z1046,(R Z2774 u38 38),Z3843,(R (R Z6380 u24 24) u88 88)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z6848 u68 68) u99 99),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u90 Z1432 90),Z3084,(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u102 (R u98 Z1969 98) 102),Z3318,Z5371⟩,⟨⟨(R u15 Z766 15),(R Z7849 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u127 (R u79 Z2443 79) 127),Z3619,Z6044⟩,⟨(R u94 Z1122 94),(R u63 Z2820 63),Z3886,(R Z6572 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6712,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u94 (R u90 Z1315 90) 94),(R (R Z2907 u88 88) u116 116),Z4158⟩,⟨⟨(R u79 Z341 79),(R Z6905 u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u94 Z1536 94),(R Z3201 u30 30),(R (R Z4962 u48 48) u112 112)⟩,⟨⟨(R u79 Z645 79),(R (R Z7403 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2108,Z3412,(R (R (R Z5689 u48 48) u106 106) u112 112)⟩,⟨Z917,(R u49 Z2548 49),Z3718,(R (R (R Z6178 u24 24) u82 82) u88 88)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6744 u68 68),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1361,(R u113 Z2958 113),(R (R Z4354 u48 48) u112 112)⟩,⟨⟨(R u1 Z415 1),Z6980,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z3249 127),(R Z5173 u106 106)⟩,⟨⟨(R u94 Z716 94),(R (R (R (R Z7532 u24 24) u88 88) u99 99) u104 104),(R u94 Z716 94),(R u94 Z716 94)⟩,(R u108 Z2219 108),Z3489,(R (R (R Z5847 u48 48) u106 106) u112 112)⟩,⟨Z980,(R u49 Z2719 49),Z3795,Z6344⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1404,(R u127 Z3049 127),(R (R Z4718 u48 48) u112 112)⟩,⟨⟨(R u90 Z491 90),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u90 Z491 90),(R u90 Z491 90)⟩,(R Z1896 u38 38),(R u63 Z3268 63),(R (R Z5264 u48 48) u112 112)⟩,⟨⟨(R u79 Z750 79),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2355,Z3560,(R (R (R Z5976 u24 24) u68 68) u88 88)⟩,⟨Z1072,(R Z2778 u38 38),Z3854,(R (R (R Z6391 u24 24) u88 88) u116 116)⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z6859 u68 68),(R u102 Z277 102),(R u102 Z277 102)⟩,(R u90 Z1436 90),(R u108 Z3109 108),(R (R Z4879 u48 48) u112 112)⟩,⟨⟨Z567,(R Z7288 u82 82),Z567,Z567⟩,Z1978,Z3324,(R (R Z5408 u48 48) u112 112)⟩,⟨(R u79 Z789 79),(R u49 Z2511 49),Z3645,(R Z6067 u99 99)⟩,⟨(R Z1154 u24 24),(R u127 Z2834 127),Z3974,(R Z6596 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6719 u68 68),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u90 Z1324 90),(R (R (R Z2911 u88 88) u104 104) u116 116),Z4206⟩,⟨⟨Z353,Z6934,Z353,Z353⟩,(R u94 Z1541 94),(R u94 Z3218 94),Z5010⟩,⟨⟨(R u79 Z658 79),(R (R Z7410 u24 24) u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z2131 u97 97) u106 106),Z3434,(R (R Z5739 u48 48) u112 112)⟩,⟨Z950,(R u49 Z2598 49),Z3735,(R Z6204 u82 82)⟩⟩,⟨⟨⟨Z146,(R (R Z6756 u68 68) u82 82),Z146,Z146⟩,Z1376,(R Z2987 u26 26),Z4522⟩,⟨⟨(R u65 Z452 65),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1629 u30 30),(R u127 Z3253 127),(R (R Z5187 u48 48) u112 112)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z7537 u24 24) u88 88) u99 99),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u108 (R u100 Z2288 100) 108),Z3496,(R (R Z5863 u48 48) u112 112)⟩,⟨Z990,(R u113 Z2739 113),Z3813,(R (R (R Z6366 u24 24) u88 88) u99 99)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1414,(R u127 Z3061 127),Z4768⟩,⟨⟨(R u15 Z518 15),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u102 Z1906 102),(R u127 Z3291 127),(R (R (R Z5294 u48 48) u106 106) u112 112)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z7565 u24 24) u88 88) u116 116),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u102 Z2382 102),Z3591,(R (R Z6004 u68 68) u104 104)⟩,⟨Z1083,(R u102 Z2789 102),Z3868,(R (R Z6396 u24 24) u88 88)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6870 u68 68),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1465,(R u63 Z3127 63),(R (R Z4899 u48 48) u112 112)⟩,⟨⟨(R Z588 u44 44),Z7295,(R Z588 u44 44),(R Z588 u44 44)⟩,(R (R Z2025 u99 99) u104 104),Z3351,(R (R Z5414 u48 48) u112 112)⟩,⟨Z811,(R u49 Z2524 49),Z3665,(R Z6076 u104 104)⟩,⟨(R Z1176 u88 88),(R u127 Z2846 127),Z3998,Z6616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6728 u68 68) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u94 (R u90 Z1333 90) 94),(R u49 Z2920 49),(R (R Z4238 u48 48) u112 112)⟩,⟨⟨(R Z378 u24 24),(R (R Z6947 u24 24) u88 88),(R Z378 u24 24),(R Z378 u24 24)⟩,(R u94 Z1546 94),(R u63 Z3232 63),(R (R Z5052 u48 48) u112 112)⟩,⟨⟨Z671,Z7485,Z671,Z671⟩,Z2142,Z3456,(R Z5818 u106 106)⟩,⟨Z966,Z2665,Z3756,(R Z6228 u82 82)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1392,(R u90 Z2998 90),(R (R Z4634 u48 48) u112 112)⟩,⟨⟨Z470,(R (R (R Z7088 u24 24) u88 88) u104 104),Z470,Z470⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3257 127),(R (R Z5204 u48 48) u112 112)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z7543 u24 24) u88 88) u116 116),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2312,Z3527,(R (R Z5871 u48 48) u112 112)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z2753,Z3829,(R (R (R Z6374 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨Z259,(R (R Z6822 u68 68) u104 104),Z259,Z259⟩,(R u90 Z1424 90),Z3071,(R (R Z4780 u48 48) u112 112)⟩,⟨⟨(R u79 Z543 79),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u102 (R u98 Z1956 98) 102),(R u127 Z3297 127),(R (R Z5308 u48 48) u112 112)⟩,⟨⟨(R u15 Z760 15),(R Z7682 u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2401,Z3615,(R Z6024 u68 68)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z2801 u114 114),Z3879,(R Z6468 u104 104)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z6879 u68 68),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u94 Z1481 94),(R u127 Z3153 127),Z4924⟩,⟨⟨(R u108 Z607 108),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u108 Z607 108),(R u108 Z607 108)⟩,Z2040,Z3376,(R (R Z5503 u48 48) u112 112)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2534 113),Z3686,(R (R Z6114 u24 24) u88 88)⟩,⟨Z1181,(R u127 Z2852 127),Z4030,(R Z6640 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6672,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u90 Z1262 90),(R Z2883 u24 24),(R (R Z4106 u48 48) u112 112)⟩,⟨⟨(R u79 Z331 79),Z6897,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u94 (R u90 Z1531 90) 94),Z3194,Z4941⟩,⟨⟨(R u15 Z630 15),(R (R Z7398 u24 24) u88 88),(R u15 Z630 15),(R u15 Z630 15)⟩,Z2083,Z3395,(R (R (R Z5634 u48 48) u106 106) u112 112)⟩,⟨Z887,(R u49 Z2543 49),Z3696,(R Z6144 u104 104)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6740 u68 68),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1349,(R u113 Z2946 113),Z4294⟩,⟨⟨Z406,(R (R (R Z6956 u24 24) u88 88) u116 116),Z406,Z406⟩,(R u63 (R u15 Z1573 15) 63),(R u63 Z3244 63),(R (R Z5144 u48 48) u112 112)⟩,⟨⟨(R Z694 u30 30),(R (R Z7508 u24 24) u88 88),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2203,Z3465,(R (R Z5834 u48 48) u112 112)⟩,⟨Z973,(R u49 Z2707 49),Z3774,(R (R Z6296 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1401,(R u63 Z3025 63),(R (R Z4678 u48 48) u112 112)⟩,⟨⟨(R Z484 u26 26),(R Z7141 u99 99),(R Z484 u26 26),(R Z484 u26 26)⟩,Z1871,(R u127 Z3263 127),(R (R Z5243 u48 48) u112 112)⟩,⟨⟨(R u79 Z746 79),(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2345,Z3539,(R Z5960 u68 68)⟩,⟨Z1064,Z2775,Z3847,(R (R Z6386 u24 24) u88 88)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z6852 u68 68) u99 99),(R Z271 u38 38),(R Z271 u38 38)⟩,(R u90 Z1433 90),Z3086,(R Z4876 u106 106)⟩,⟨⟨(R u79 Z556 79),(R Z7234 u82 82),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u102 Z1970 102),Z3319,(R (R Z5393 u48 48) u112 112)⟩,⟨⟨(R u79 Z785 79),(R Z7850 u116 116),(R u79 Z785 79),(R u79 Z785 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3620,(R (R Z6046 u24 24) u88 88)⟩,⟨(R (R Z1125 u82 82) u88 88),(R u63 Z2821 63),Z3895,(R (R Z6576 u99 99) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6713 u68 68),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u90 Z1317 90),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z4174 u48 48) u112 112)⟩,⟨⟨(R u79 Z344 79),Z6917,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u94 (R u90 Z1537 90) 94),(R Z3203 u30 30),Z4980⟩,⟨⟨(R u79 Z646 79),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2121,Z3417,(R (R Z5698 u48 48) u112 112)⟩,⟨Z922,(R u49 Z2550 49),Z3721,(R (R (R Z6180 u24 24) u82 82) u88 88)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1364,Z2961,(R (R Z4454 u48 48) u112 112)⟩,⟨⟨(R u1 Z426 1),Z7023,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z3250 127),(R (R (R Z5174 u48 48) u106 106) u112 112)⟩,⟨⟨Z719,(R (R (R Z7533 u24 24) u88 88) u99 99),Z719,Z719⟩,(R Z2241 u99 99),Z3491,(R (R (R Z5848 u48 48) u106 106) u112 112)⟩,⟨Z984,(R u113 Z2727 113),Z3799,(R (R Z6350 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1411,(R u127 Z3051 127),(R (R Z4747 u48 48) u112 112)⟩,⟨⟨(R u90 Z497 90),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u90 Z497 90),(R u90 Z497 90)⟩,Z1897,(R u63 Z3269 63),Z5266⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7561 u24 24) u88 88) u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2358,Z3572,(R (R Z5995 u68 68) u99 99)⟩,⟨Z1074,(R Z2779 u38 38),Z3860,(R (R (R Z6392 u24 24) u88 88) u116 116)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z6860 u68 68) u116 116),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1439,(R u108 Z3113 108),Z4880⟩,⟨⟨Z576,(R Z7289 u82 82),Z576,Z576⟩,Z2001,Z3325,Z5409⟩,⟨(R u79 Z790 79),(R u49 Z2514 49),Z3649,(R Z6068 u99 99)⟩,⟨Z1167,(R u127 Z2837 127),Z3978,(R Z6600 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6722 u68 68) u99 99),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u94 (R u90 Z1326 90) 94),Z2912,Z4210⟩,⟨⟨Z366,Z6944,Z366,Z366⟩,(R u94 (R u90 Z1543 90) 94),(R u94 Z3221 94),(R (R Z5032 u48 48) u112 112)⟩,⟨⟨(R u79 Z659 79),Z7411,(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z2133 u97 97) u106 106),Z3437,(R (R Z5747 u48 48) u112 112)⟩,⟨Z952,(R u49 Z2610 49),Z3739,(R (R Z6208 u82 82) u104 104)⟩⟩,⟨⟨⟨Z152,(R (R (R Z6757 u68 68) u82 82) u104 104),Z152,Z152⟩,Z1388,(R Z2989 u26 26),Z4534⟩,⟨⟨Z455,(R (R Z7068 u24 24) u88 88),Z455,Z455⟩,(R (R Z1630 u24 24) u30 30),(R u127 Z3254 127),(R (R Z5188 u48 48) u112 112)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z7538 u24 24) u88 88) u99 99),(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R u108 (R Z2291 u106 106) 108) u112 112),Z3498,(R (R Z5865 u48 48) u112 112)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R u113 Z2744 113),Z3817,(R (R (R Z6368 u24 24) u88 88) u99 99)⟩⟩,⟨⟨⟨Z244,(R (R (R Z6805 u24 24) u68 68) u88 88),Z244,Z244⟩,(R u90 Z1421 90),(R u127 Z3062 127),Z4771⟩,⟨⟨(R u15 Z519 15),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1913,(R u127 Z3292 127),(R (R Z5299 u48 48) u112 112)⟩,⟨⟨(R u79 Z755 79),(R (R Z7566 u24 24) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u102 Z2383 102),Z3595,(R Z6008 u68 68)⟩,⟨Z1086,(R u102 Z2793 102),Z3873,(R (R Z6398 u24 24) u88 88)⟩⟩,⟨⟨⟨Z300,(R (R Z6871 u68 68) u116 116),Z300,Z300⟩,(R Z1469 u30 30),(R u63 Z3128 63),(R (R Z4900 u48 48) u112 112)⟩,⟨⟨(R Z590 u44 44),Z7305,(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z2027 u104 104),Z3352,(R (R Z5450 u48 48) u112 112)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u113 Z2530 113),Z3668,Z6088⟩,⟨(R Z1177 u88 88),(R u127 Z2847 127),Z4002,Z6624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6730 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 (R Z1338 u82 82) 90),(R u49 Z2921 49),Z4250⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z6950 u24 24) u88 88) u99 99),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,(R u94 Z1550 94),(R u63 Z3234 63),(R (R Z5069 u48 48) u112 112)⟩,⟨⟨Z676,(R (R (R Z7494 u24 24) u88 88) u104 104),Z676,Z676⟩,Z2143,Z3458,(R (R (R Z5819 u48 48) u106 106) u112 112)⟩,⟨Z967,(R Z2670 u36 36),Z3763,(R Z6232 u82 82)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6763 u68 68) u82 82),(R Z165 u36 36),(R Z165 u36 36)⟩,Z1393,(R u90 Z3004 90),Z4646⟩,⟨⟨Z472,(R (R Z7091 u24 24) u88 88),Z472,Z472⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3258 127),Z5206⟩,⟨⟨(R u79 Z742 79),(R (R Z7544 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2318,Z3528,Z5872⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z2755,Z3830,(R (R (R Z6375 u24 24) u88 88) u104 104)⟩⟩,⟨⟨⟨Z261,(R Z6823 u68 68),Z261,Z261⟩,Z1428,Z3073,Z4783⟩,⟨⟨(R u79 Z544 79),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u102 (R u98 Z1957 98) 102),(R u127 Z3299 127),(R (R Z5309 u48 48) u112 112)⟩,⟨⟨(R u15 Z761 15),(R Z7792 u99 99),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u63 (R u15 Z2417 15) 63),Z3616,(R Z6028 u68 68)⟩,⟨(R (R Z1100 u24 24) u30 30),Z2806,Z3880,Z6472⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z6880 u68 68),(R u15 Z314 15),(R u15 Z314 15)⟩,(R u94 Z1482 94),(R u127 Z3162 127),Z4926⟩,⟨⟨(R Z612 u68 68),(R (R Z7316 u24 24) u88 88),(R Z612 u68 68),(R Z612 u68 68)⟩,(R (R (R Z2051 u36 36) u38 38) u48 48),Z3378,(R (R Z5504 u48 48) u112 112)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2536 113),Z3689,(R (R Z6116 u24 24) u88 88)⟩,⟨Z1235,Z2855,(R (R Z4034 u48 48) u112 112),(R Z6648 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14558 ok14558)
