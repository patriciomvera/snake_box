import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s35517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 8560235107285029503032) (lf 57349)) (node (lf 1269903) (lf 83570400280600) (lf 1269903) (lf 1269903)) (node (lf 130306155323589) (lf 81370236551188) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712114419) (lf 909804096448970764) (lf 16712114419) (lf 16712114419))) (node (node (lf 1188963496839159814) (lf 100066497421366) (lf 945864779305205830) (lf 1188963496839159814)) (node (lf 1466419) (lf 112163609083932) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 936857580520210502) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846250171) (lf 8560172037099036901396) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 100066497396790) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475160) (lf 927841584031465526) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990819) (lf 6789149491433807593480) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8707755006783841157158) (lf 3285391) (lf 3285391))) (node (node (lf 828746454143238280) (lf 837753097467133968) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13490495621) (lf 1117005970976735310) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 74772965425160) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 8560136024794692288562) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204363) (lf 3211625) (lf 882808887232200764) (lf 1204363)) (node (lf 1400995) (lf 1116976278525181976) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 1044928579018416170) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130791) (lf 6789149498030877360148) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033385995) (lf 13691543568) (lf 1044949469739319376) (lf 5033385995)) (node (lf 8929061901273685835922) (lf 1116978477548830748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486510616) (lf 114355585351760) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 139105067245757) (lf 1044916484390486036) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86321931657363) (lf 1116994973108994106) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150620029098) (lf 102262098100282) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443613413) (lf 801715506368626696) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 1098969576328888358) (lf 3457297) (lf 3457297))) (node (node (lf 12550627475) (lf 1134992876326060048) (lf 12550627475) (lf 12550627475)) (node (lf 118210990497927) (lf 9150566958536455831630) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 7674512144379207122956) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 1044932977064869938) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 936852082760745020) (lf 9463472261)) (node (lf 15637880999) (lf 8043708241229526974488) (lf 15637880999) (lf 15637880999)) (node (lf 14027432137) (lf 882806688410271800) (lf 14027432137) (lf 14027432137)) (node (lf 113643749955258445950812216) (lf 6789203541226405904404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1206980094371930122) (lf 89620399128600) (lf 1099005860212703324) (lf 1206980094371930122)) (node (lf 65424633258023) (lf 117653516058670) (lf 65424633258023) (lf 65424633258023)) (node (lf 191321265094684) (lf 127550328922204) (lf 191321265094684) (lf 191321265094684)) (node (lf 974959) (lf 8707664934791293583398) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 119860190535770) (lf 5838921751) (lf 5838921751)) (node (lf 12685107357) (lf 119860458373184) (lf 12685107357) (lf 12685107357)) (node (lf 16040911015) (lf 7231970428395444469768) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 7674692304856976687146) (lf 3359007) (lf 3359007))) (node (node (lf 85835946946058649289785356) (lf 7516717072) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128106595131529) (lf 1044909887320743944) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946257) (lf 6789203536828359393292) (lf 62129856946257) (lf 62129856946257)) (node (lf 3244363) (lf 8707709980683172020280) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 7674755369545411149892) (lf 9597689991)) (node (lf 1053944578863022218) (lf 1134992876326207516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361377491) (lf 103360469073980) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410180968632) (lf 828743701471100948) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 113259295359110) (lf 100066497314862) (lf 113259295359110) (lf 113259295359110)) (node (lf 1515577) (lf 136353133035566) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 630578720796672008) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 846767995316830246) (lf 8658067577) (lf 8658067577))) (node (node (lf 48930482233353) (lf 1117005968225271886) (lf 48930482233353) (lf 48930482233353)) (node (lf 581699) (lf 981897981886939214) (lf 581699) (lf 581699)) (node (lf 15638257865) (lf 8560172030501967134728) (lf 15638257865) (lf 15638257865)) (node (lf 3195179) (lf 1098971775352111146) (lf 3195179) (lf 3195179))) (node (node (lf 270363) (lf 136347495825424) (lf 270363) (lf 270363)) (node (lf 113813212455051) (lf 1044912086343999500) (lf 113813212455051) (lf 113813212455051)) (node (lf 111830139851395719213236274) (lf 8707691942095406694412) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3162451) (lf 9002902921859335503928) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 1062950674377670712) (lf 155655)) (node (lf 855771900466610318) (lf 900819991233216536) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1062963875027697860) (lf 1098959680724262932) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980549861) (lf 9002947933666353479692) (lf 16980549861) (lf 16980549861))) (node (node (lf 13490004103) (lf 113260637044803) (lf 8707908146763358076998) (lf 13490004103)) (node (lf 7718002739) (lf 109961632677916) (lf 7718002739) (lf 7718002739)) (node (lf 103367511432038939215052822) (lf 1044943972181205062) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 9002902902068126203924) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 963870386754863158) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 112163609296950) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 7674593206973476683784) (lf 7852597349) (lf 7852597349)) (node (lf 3383707) (lf 7748569350945473429542) (lf 3383707) (lf 3383707))) (node (node (lf 1946378259) (lf 927825091356721168) (lf 1946378259) (lf 1946378259)) (node (lf 8412634141899923931268) (lf 1117010369023246422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772246187) (lf 1044909887320719368) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 7674728338052042227762) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 891816086218522684) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 963880281621315608) (lf 30239724199943) (lf 30239724199943)) (node (lf 1071971074416656582) (lf 846774592856358962) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577880247) (lf 7674593213570546450452) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476770955) (lf 10939662352) (lf 9003056057440805912656) (lf 11476770955)) (node (lf 417813) (lf 1116992771199516718) (lf 417813) (lf 417813)) (node (lf 67626072694859) (lf 1098992666073096272) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975724) (lf 9003074038853966594068) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537345173) (lf 13691543616) (lf 10537345173) (lf 10537345173)) (node (lf 1548349) (lf 109963645943866) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 9002812823478508863496) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 6936777505910978658346) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 13690585104) (lf 14698373275) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 9298140915524447191126) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676941) (lf 9002677717688710758412) (lf 15906676941) (lf 15906676941)) (node (lf 3227973) (lf 1098976173398655026) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3178869) (lf 945859281747066940) (lf 13221601413)) (node (lf 1908873) (lf 9150566928849641881624) (lf 1908873) (lf 1908873)) (node (lf 63228026183699) (lf 101160975851576) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905775554793) (lf 7674647256766074994708) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13758472331) (lf 819744752848519196) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407757334) (lf 138546787123246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1099005860212703327) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 7453313359374526644262) (lf 2105595) (lf 2105595))) (node (node (lf 14429659287) (lf 138551888207996) (lf 14429659287) (lf 14429659287)) (node (lf 532543) (lf 963883575726948416) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 7748479262460251439112) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 7305793452179133595690) (lf 3522847) (lf 3522847))) (node (node (lf 103914386186389) (lf 117661166649360) (lf 103914386186389) (lf 103914386186389)) (node (lf 1044945627757707400) (lf 765688908842614796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13577380161132323242064) (lf 801717705391882252) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3359055) (lf 7748515317645549535288) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 3473789) (lf 8560226106682844512324) (lf 11208351879)) (node (lf 12684976269) (lf 837755296893321244) (lf 12684976269) (lf 12684976269)) (node (lf 14161584277) (lf 1098981670956818492) (lf 14161584277) (lf 14161584277)) (node (lf 8389615707) (lf 7231970434992514236436) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035172900632860393480) (lf 13422321710) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 1117005965339246638) (lf 35737953558553) (lf 35737953558553)) (node (lf 13060808272824844976194) (lf 6124985639985762959368) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658034753) (lf 9002857875967457067046) (lf 8658034753) (lf 8658034753))) (node (node (lf 84628054252196339615170568) (lf 117658683834454) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630403) (lf 981902379933450326) (lf 1630403) (lf 1630403)) (node (lf 16712016073) (lf 9002902895471056437256) (lf 16712016073) (lf 16712016073)) (node (lf 3359023) (lf 7305739413381651562546) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 702645109048705048) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 765693306889125908) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662515) (lf 846753701934104588) (lf 16443662515) (lf 16443662515)) (node (lf 3342675) (lf 909828285973217336) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1098979471933538360) (lf 1106053)) (node (lf 4362346525) (lf 819738702581776408) (lf 4362346525) (lf 4362346525)) (node (lf 1062963875027648652) (lf 1044926379995160614) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147479) (lf 1062926485121859596) (lf 8121147479) (lf 8121147479))) (node (node (lf 900803497552822404) (lf 89620398407696) (lf 1098989367538155594) (lf 900803497552822404)) (node (lf 63225878437907) (lf 963882480913006620) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116066455) (lf 945866978798223434) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329235005) (lf 936830092528189460) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 1135007172595253302) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 963882482657837110) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 7305676339897124077576) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 8707800042780114944038) (lf 3293449) (lf 3293449))) (node (node (lf 3959644179) (lf 1116976278524854288) (lf 3959644179) (lf 3959644179)) (node (lf 12027664488512300269574) (lf 136353133035632) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68727060930661) (lf 9003056017858387312648) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522875) (lf 9002902918560800620594) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73733) (lf 3260781) (lf 7674755365147364638780) (lf 73733)) (node (lf 1324114369164140550) (lf 1135017067461705752) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1071970524325265550) (lf 936846585403932722) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2039929) (lf 8707610881700160389140) (lf 2039929) (lf 2039929))) (node (node (lf 11476885643) (lf 819744752580083736) (lf 8707908153360427843666) (lf 11476885643)) (node (lf 466965) (lf 927843783054671918) (lf 466965) (lf 466965)) (node (lf 104576584825608357357895706) (lf 1062964968028889170) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204256956) (lf 6789203551122010554406) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1237015) (lf 117658683621440) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 113263120072768) (lf 4094124061) (lf 4094124061)) (node (lf 7986798663) (lf 7453313342881852227592) (lf 7986798663) (lf 7986798663)) (node (lf 3490073) (lf 6936804527508742930474) (lf 3490073) (lf 3490073))) (node (node (lf 51129237069837) (lf 138546786975760) (lf 51129237069837) (lf 51129237069837)) (node (lf 114912455614661) (lf 828737104602660872) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584211023) (lf 7305658327697637818380) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 7231970454783723536440) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1006706695) (lf 3309943) (lf 1062952873400926268) (lf 1006706695)) (node (lf 32438747488267) (lf 837755296490569756) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470512453668770955282) (lf 101161445851192) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956283577) (lf 9002812830075578630164) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1171471) (lf 112161126055964) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 119860189937710) (lf 135802102669479) (lf 135802102669479)) (node (lf 2097360) (lf 6567671468958578475016) (lf 2097360) (lf 2097360)) (node (lf 2056439) (lf 8560118003799113007142) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 119860458971226) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 136347495825472) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 8707709954294892953608) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260709) (lf 9002893906963499352106) (lf 3260709) (lf 3260709))) (node (node (lf 103914654638221) (lf 117661435084816) (lf 103914654638221) (lf 103914654638221)) (node (lf 50033081278475) (lf 882782499154460684) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255348851) (lf 7231952416195958210572) (lf 8255348851) (lf 8255348851)) (node (lf 3490127) (lf 8707746009480191049784) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 107758314258500) (lf 13356032135)) (node (lf 1941693) (lf 9150422815860589019164) (lf 1941693) (lf 1941693)) (node (lf 14094467220) (lf 945863680263340100) (lf 14094467220) (lf 14094467220)) (node (lf 8255135803) (lf 7748479269057321205780) (lf 8255135803) (lf 8255135803))) (node (node (lf 10035389081661512712200) (lf 117658683621422) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 8120705081) (lf 1135024762163740718) (lf 8120705081) (lf 8120705081)) (node (lf 1876163) (lf 6936642379230459625480) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 7748515307749944885286) (lf 2105593) (lf 2105593))) (node (node (lf 101715094462613) (lf 1117012565295038554) (lf 101715094462613) (lf 101715094462613)) (node (lf 178127595151426) (lf 1117012567778066522) (lf 178127595151426) (lf 178127595151426)) (node (lf 7315742795) (lf 7748569334452799012872) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 828760194145517618) (lf 3506479) (lf 3506479))) (node (node (lf 778263) (lf 9150287705672744402968) (lf 778263) (lf 778263)) (node (lf 8634058123378647646346) (lf 846758100181942292) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224480056519836713138) (lf 882782498684698636) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539287) (lf 7748569360841078079544) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597573) (lf 3260771) (lf 7305793462074738245692) (lf 1597573)) (node (lf 10805813401) (lf 112160387104792) (lf 10805813401) (lf 10805813401)) (node (lf 100949364644900102929432590) (lf 882798991828877354) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986798647) (lf 9003056020057410568204) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885787659) (lf 100066497314832) (lf 114355384025168) (lf 2885787659)) (node (lf 837769598262853778) (lf 1135019266753396764) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135254360244374) (lf 1044946171204460618) (lf 135254360244374) (lf 135254360244374)) (node (lf 114852675792889672121417788) (lf 81370035191828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946361877) (lf 927843788759089210) (lf 1946361877) (lf 1946361877)) (node (lf 138001394393267) (lf 1116992771199991862) (lf 138001394393267) (lf 138001394393267)) (node (lf 827461) (lf 6789203534629336137736) (lf 827461) (lf 827461)) (node (lf 3244301) (lf 1044926379995103270) (lf 3244301) (lf 3244301))) (node (node (lf 10537361555) (lf 109961631989776) (lf 10537361555) (lf 10537361555)) (node (lf 118211393167559) (lf 963883577471844430) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441600868458) (lf 6789068428839538032652) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408193) (lf 8560226096787239862322) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 8560199080687033729084) (lf 4630618117)) (node (lf 1515687) (lf 112160387498008) (lf 1515687) (lf 1515687)) (node (lf 184723389923344) (lf 1098983324385181746) (lf 184723389923344) (lf 184723389923344)) (node (lf 66528305946681) (lf 7231889370199221420052) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1155085) (lf 112161126023192) (lf 1062977062656868440) (lf 1155085)) (node (lf 958485) (lf 1135009369000722478) (lf 958485) (lf 958485)) (node (lf 137453652033690) (lf 127550328922200) (lf 137453652033690) (lf 137453652033690)) (node (lf 1056863) (lf 7453286337776762372134) (lf 1056863) (lf 1056863))) (node (node (lf 5838675991) (lf 138549404860480) (lf 5838675991) (lf 5838675991)) (node (lf 8389140541) (lf 136352864600128) (lf 8389140541) (lf 8389140541)) (node (lf 16577798375) (lf 828737104401334280) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 8560118005998136262698) (lf 3391773) (lf 3391773))) (node (node (lf 33537050976269) (lf 1135007169977434128) (lf 33537050976269) (lf 33537050976269)) (node (lf 114912455614601) (lf 936823495659749384) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943823) (lf 8707610877302113878028) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 7748479288848530505784) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 1098981670956793916) (lf 4764852231)) (node (lf 12550758539) (lf 927827290380156956) (lf 12550758539) (lf 12550758539)) (node (lf 14430134419) (lf 882810542942093372) (lf 14430134419) (lf 14430134419)) (node (lf 9445854497302812360888) (lf 7453313349478921994260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5301739535) (lf 981874339434151964) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 113263388508206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 7305541231908302716936) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 7305757421183091310630) (lf 2023615) (lf 2023615))) (node (node (lf 48929945346057) (lf 138552156643452) (lf 48929945346057) (lf 48929945346057)) (node (lf 96718788228421268288241696) (lf 13691846768) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621361844068098150) (lf 7674728314962298044424) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3211559) (lf 8707773023381373927466) (lf 3211559) (lf 3211559))) (node (node (lf 846764701413228692) (lf 138552156323856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12175328519691862294538) (lf 945832893937762316) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 7748461250260765179916) (lf 7986896947) (lf 7986896947)) (node (lf 3244369) (lf 891813887195267128) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13745036271621) (lf 3506559) (lf 8707908145663846449220) (lf 13745036271621)) (node (lf 25841409253391) (lf 963856087936139292) (lf 25841409253391) (lf 25841409253391)) (node (lf 16376168596) (lf 1062957277017636932) (lf 16376168596) (lf 16376168596)) (node (lf 16980598971) (lf 8707709960891962720276) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 136350381572142) (lf 5570207763) (lf 5570207763)) (node (lf 12416639129) (lf 138546787516462) (lf 12416639129) (lf 12416639129)) (node (lf 1892515) (lf 8559955857719852957704) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 8707745999584586399782) (lf 3219847) (lf 3219847))) (node (node (lf 101715094446217) (lf 1135043456478969976) (lf 101715094446217) (lf 101715094446217)) (node (lf 1459221259480481796) (lf 1135043458961997944) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 9002947931467330224136) (lf 16040960235) (lf 16040960235)) (node (lf 3473717) (lf 7231970451485188653106) (lf 3473717) (lf 3473717))) (node (node (lf 1319063) (lf 112160386957336) (lf 1319063) (lf 1319063)) (node (lf 114912724082829) (lf 909808494965243924) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121131109) (lf 891789697939456012) (lf 8121131109) (lf 8121131109)) (node (lf 3277145) (lf 8707800052675719594040) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 8707809059874974351416) (lf 90117)) (node (lf 1564827) (lf 1116976278525034520) (lf 1564827) (lf 1564827)) (node (lf 114912724033677) (lf 1044916484390510612) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549875) (lf 936825694213242892) (lf 16980549875) (lf 16980549875))) (node (node (lf 1188963496839159812) (lf 10939293760) (lf 108857825886278) (lf 1188963496839159812)) (node (lf 3959873587) (lf 927851484870721564) (lf 3959873587) (lf 3959873587)) (node (lf 65426781003799) (lf 945864779774967878) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846119099) (lf 8707745989688981749780) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 109963377926198) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 100063074844726) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 6936723444023752441864) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 9002902911963730853926) (lf 3293443) (lf 3293443))) (node (node (lf 828750302635278472) (lf 83567178874896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15369609413) (lf 1135020369486250062) (lf 15369609413) (lf 15369609413)) (node (lf 16040943787) (lf 1044909887320686600) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 8707709977384637136946) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3228009) (lf 8560172059089269456956) (lf 1335435)) (node (lf 1466531) (lf 1134990677303099416) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 1062942977796333610) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130775) (lf 6936723450620822208532) (lf 16712130775) (lf 16712130775))) (node (node (lf 5033517067) (lf 113260637044752) (lf 1062963868517236816) (lf 5033517067)) (node (lf 466995) (lf 100059853537326) (lf 466995) (lf 466995)) (node (lf 189124053770264) (lf 114355585384528) (lf 189124053770264) (lf 189124053770264)) (node (lf 141304224719085) (lf 1098959680724238356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268876947) (lf 1135009371618508858) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150620029082) (lf 1116994970222854202) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15906676933) (lf 801715506637062152) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 9003056034351061729318) (lf 3490065) (lf 3490065))) (node (node (lf 14698111123) (lf 102258474074128) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 9298140911126400680014) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726093) (lf 7748299120674179547148) (lf 15906726093) (lf 15906726093)) (node (lf 3547567) (lf 1062947375842787378) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 8560226102284798001212) (lf 10000343173)) (node (lf 15637733513) (lf 9150512885654113337368) (lf 15637733513) (lf 15637733513)) (node (lf 114912791199944) (lf 891813887665029176) (lf 114912791199944) (lf 114912791199944)) (node (lf 113643491687329514818043960) (lf 6936777493816350752788) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1206980094170578948) (lf 1116982327987077144) (lf 9003074085033454960744) (lf 1206980094170578948)) (node (lf 65424633159703) (lf 119852807749678) (lf 65424633159703) (lf 65424633159703)) (node (lf 1567320846287716380) (lf 129749620613212) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 974943) (lf 9002812839971183280166) (lf 974943) (lf 974943))) (node (node (lf 10268893331) (lf 13423108208) (lf 10268893331) (lf 10268893331)) (node (lf 16980091067) (lf 13691125824) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 7305757404690416893960) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 8560136020396645777450) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280084) (lf 136347495432208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128107132035209) (lf 1062924286098661384) (lf 128107132035209) (lf 128107132035209)) (node (lf 70926084186217) (lf 6936777489418304241676) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260747) (lf 9002857885863061717048) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 8707773037675025088580) (lf 10134560903)) (node (lf 1548459) (lf 819740898383806492) (lf 1548459) (lf 1548459)) (node (lf 120410953375891) (lf 103360469106748) (lf 120410953375891) (lf 120410953375891)) (node (lf 2056315) (lf 8560117993903508357140) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 102265520603182) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543159) (lf 138552156323886) (lf 4362543159) (lf 4362543159)) (node (lf 942183) (lf 8559919828922833928200) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 846767995585265702) (lf 8658067569) (lf 8658067569))) (node (node (lf 48932092846089) (lf 1135020366734786638) (lf 48932092846089) (lf 48932092846089)) (node (lf 614467) (lf 113263120351310) (lf 614467) (lf 614467)) (node (lf 136904835899593) (lf 8707745983091911983112) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244331) (lf 9003056036550084984874) (lf 3244331) (lf 3244331))) (node (node (lf 270359) (lf 138546787516432) (lf 270359) (lf 270359)) (node (lf 129207314784459) (lf 1062926485121916940) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 9002839847275296391180) (lf 16577896691) (lf 16577896691)) (node (lf 3195219) (lf 7674755362948341383224) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 548871) (lf 3293533) (lf 1098979471933505592) (lf 548871)) (node (lf 1318945) (lf 918834389742698520) (lf 1318945) (lf 1318945)) (node (lf 8707800064226900869260) (lf 882796792805621798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135043461982863588) (lf 945832893468000268) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268778629) (lf 119857706909763) (lf 9003074066341757288518) (lf 10268778629)) (node (lf 7717937171) (lf 1117002669220626460) (lf 7717937171) (lf 7717937171)) (node (lf 135804116164807) (lf 1062958370959122502) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732019293) (lf 8560199058696801173524) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013756563) (lf 981884785264377910) (lf 12013756563) (lf 12013756563)) (node (lf 67623924883483) (lf 109963377508406) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047258181) (lf 6789167505832317108232) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 936839987864404006) (lf 3178761) (lf 3178761))) (node (node (lf 1946378251) (lf 963853888912556048) (lf 1946378251) (lf 1946378251)) (node (lf 1630279) (lf 1135024767532761174) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 1062924286098636808) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440955) (lf 882803389405626418) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3178861) (lf 891816086486958140) (lf 1089541)) (node (lf 56628540203047) (lf 981894680130830360) (lf 56628540203047) (lf 56628540203047)) (node (lf 936862535504150670) (lf 882810542271004722) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577781975) (lf 7748380189865518874644) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624254603) (lf 136350381572112) (lf 9003074071839315427408) (lf 13624254603)) (node (lf 958515) (lf 102258876825646) (lf 958515) (lf 958515)) (node (lf 50033349713947) (lf 115455096979538) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975676) (lf 6936741474914936373286) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268876933) (lf 13690757184) (lf 10268876933) (lf 10268876933)) (node (lf 4362575931) (lf 1135017069743407162) (lf 4362575931) (lf 4362575931)) (node (lf 7449944167) (lf 6936804508817045258248) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 801734198066298922) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 117653515911184) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 129755190755423) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484301) (lf 6567788564747913576460) (lf 16980484301) (lf 16980484301)) (node (lf 3260741) (lf 8707908135768241799218) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 8560235109484052758588) (lf 13221666949)) (node (lf 15637880969) (lf 1116976278525575192) (lf 15637880969) (lf 15637880969)) (node (lf 12470512453668972421186) (lf 105015709204536) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775554745) (lf 801722103438393364) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537246853) (lf 837759151358033948) (lf 10537246853) (lf 10537246853)) (node (lf 101717107957927) (lf 13691846702) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 1099008059235991647) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 7674674288259443916838) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 138551887888451) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 981897974504865856) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 846751502642413576) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 7674728333653995716650) (lf 3178789) (lf 3178789))) (node (node (lf 103914386186381) (lf 13422690320) (lf 103914386186381) (lf 103914386186381)) (node (lf 1044949476249747592) (lf 828739303625916428) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13577380161132323209296) (lf 8560090967907697573900) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3408207) (lf 882806687940509752) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 8707800059272789360708) (lf 13355835527)) (node (lf 15906349227) (lf 900822190524940316) (lf 15906349227) (lf 15906349227)) (node (lf 16443400341) (lf 891820484734795844) (lf 16443400341) (lf 16443400341)) (node (lf 8389615675) (lf 7305757411287486660628) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035389073414974177288) (lf 13691543598) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023607) (lf 1135020364117164078) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 6272559592575707807752) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 7305793449980110340134) (lf 8657969217) (lf 8657969217))) (node (node (lf 84628054252200188107210760) (lf 1117010366271782998) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1663171) (lf 117661166862422) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425608) (lf 909801897425715208) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408175) (lf 7453313365971596410930) (lf 3408175) (lf 3408175))) (node (node (lf 221199) (lf 900805697581842456) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 801722103908155412) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 8560136003903971360780) (lf 16577880243) (lf 16577880243)) (node (lf 3359063) (lf 8560199078488010473528) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 8707908139066776682552) (lf 1138821)) (node (lf 2214797329) (lf 9150404799263056248856) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 1062940778773078054) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 1098955282677694476) (lf 8121147447) (lf 8121147447))) (node (node (lf 1138699) (lf 83567380201488) (lf 9003056054142271029322) (lf 1138699)) (node (lf 102816619585683) (lf 981896879422521372) (lf 102816619585683) (lf 102816619585683)) (node (lf 135254360342726) (lf 111056580591679) (lf 135254360342726) (lf 135254360342726)) (node (lf 68726792364093) (lf 8560226080294565445652) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944596496403) (lf 102265520652346) (lf 15944596496403) (lf 15944596496403)) (node (lf 94905178124557991190806554) (lf 1117004869988712502) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 893029) (lf 7453250292487068925960) (lf 893029) (lf 893029)) (node (lf 3326217) (lf 9002947947960004640806) (lf 3326217) (lf 3326217))) (node (node (lf 6107127827) (lf 1134990677302771728) (lf 6107127827) (lf 6107127827)) (node (lf 12027736546106338197510) (lf 138552156323952) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 9003074032256896827400) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 8560199075189475590194) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 7748542341442337062972) (lf 4630585349)) (node (lf 12282290311) (lf 927853683625541656) (lf 12282290311) (lf 12282290311)) (node (lf 1712209) (lf 97862910967858) (lf 1712209) (lf 1712209)) (node (lf 66528440295513) (lf 9002758786880050085908) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13624369291) (lf 837759151089598488) (lf 9003074072938827055186) (lf 13624369291)) (node (lf 958521) (lf 981886979388424238) (lf 958521) (lf 958521)) (node (lf 120410684874907) (lf 1098993765584724050) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 6936777503711955402790) (lf 1056891) (lf 1056891))) (node (node (lf 1677910035) (lf 119857706909760) (lf 1677910035) (lf 1677910035)) (node (lf 8389107771) (lf 117661166649408) (lf 8389107771) (lf 8389107771)) (node (lf 7986798631) (lf 7674674271766769500168) (lf 7986798631) (lf 7986798631)) (node (lf 3522841) (lf 7231952432688632627242) (lf 3522841) (lf 3522841))) (node (node (lf 18143888187405) (lf 100059853537296) (lf 18143888187405) (lf 18143888187405)) (node (lf 128106595147973) (lf 882780300131205128) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584210991) (lf 7674593209172499939340) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 7305757431078695960632) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 1098981670956761148) (lf 2617319431)) (node (lf 58827831894059) (lf 85766202310684) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222074355730) (lf 1044936275599810616) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641238713) (lf 6936804515414115024916) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1140973579) (lf 112160655564828) (lf 1140973579) (lf 1140973579)) (node (lf 100617327796375) (lf 13422690350) (lf 100617327796375) (lf 100617327796375)) (node (lf 1704096) (lf 6789032397843495747592) (lf 1704096) (lf 1704096)) (node (lf 2056431) (lf 8707691956389057855526) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 13691543664) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 113263389507662) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 9002857859474782650376) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 7453376411968333201450) (lf 3309861) (lf 3309861))) (node (node (lf 103914386137229) (lf 119860458373136) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328519692063694914) (lf 891789698409218060) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679251) (lf 7305739392490930634764) (lf 7852679251) (lf 7852679251)) (node (lf 3539279) (lf 9002893914660080746552) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 1044942872669519940) (lf 7305658333200028598407)) (node (lf 1941645) (lf 9297996768450533867548) (lf 1941645) (lf 1941645)) (node (lf 16376283284) (lf 107758515585092) (lf 16376283284) (lf 16376283284)) (node (lf 16980599027) (lf 846758099712180244) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 119857706909742) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 119854284357678) (lf 8120639513) (lf 8120639513)) (node (lf 1876131) (lf 7231790284410349322248) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 882796792335859750) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462601) (lf 1135026963804553306) (lf 101715094462601) (lf 101715094462601)) (node (lf 178125514752004) (lf 1135026966287581274) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742763) (lf 936823495189987336) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 8560118010396182773810) (lf 3522863) (lf 3522863))) (node (node (lf 778255) (lf 819738698689396760) (lf 778255) (lf 778255)) (node (lf 8634058124478159274122) (lf 882810540257738772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 8560172032700990390284) (lf 2007157) (lf 2007157)) (node (lf 3178841) (lf 936849883469054008) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 7674728343549600366652) (lf 1138823)) (node (lf 1319069) (lf 927825091357048856) (lf 1319069) (lf 1319069)) (node (lf 114912858300615) (lf 936842187357421610) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986667575) (lf 9003074034455920082956) (lf 7986667575) (lf 7986667575))) (node (node (lf 5033271307) (lf 102265520603152) (lf 1044949469739286608) (lf 5033271307)) (node (lf 1089973376620322978) (lf 7896134290838605381660) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882073) (lf 1062960569982378058) (lf 66526426882073) (lf 66526426882073)) (node (lf 114852565098911132447113276) (lf 1044916484390453268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677893637) (lf 963872585778118714) (lf 1677893637) (lf 1677893637)) (node (lf 102816351084699) (lf 109963645550650) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 6936777487219280986120) (lf 15906709733) (lf 15906709733)) (node (lf 3293453) (lf 1062940778773020710) (lf 3293453) (lf 3293453))) (node (node (lf 10537361547) (lf 112160655245328) (lf 10537361547) (lf 10537361547)) (node (lf 127007486189767) (lf 9150548944137946316878) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441399517284) (lf 6936642381429482881036) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440961) (lf 9002947954557074407474) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 3408241) (lf 8707773033276978577468) (lf 172037)) (node (lf 1368201) (lf 1117004867975446552) (lf 1368201) (lf 1368201)) (node (lf 114912858317001) (lf 1098976173398679602) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926621024345) (lf 7453250299084138692628) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 15944059559947) (lf 112160387129368) (lf 1099005860212703320) (lf 15944059559947)) (node (lf 11363716799950966112276) (lf 13422297134) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 137453651968154) (lf 129749620555839) (lf 137453651968154) (lf 137453651968154)) (node (lf 1007735) (lf 7674647266661679644710) (lf 1007735) (lf 1007735))) (node (node (lf 3691175955) (lf 13691846819) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311901) (lf 138551887888448) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 8560117987306438590472) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 8707691958588081111082) (lf 3473693) (lf 3473693))) (node (node (lf 51129237020685) (lf 1135009369000722448) (lf 51129237020685) (lf 51129237020685)) (node (lf 128106595147913) (lf 945830694914506760) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 9002758782482003574796) (lf 16040911055) (lf 16040911055)) (node (lf 3342663) (lf 846777890921480248) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 3539321) (lf 8707908141265799938108) (lf 2617434119)) (node (lf 15772115115) (lf 963856087935991836) (lf 15772115115) (lf 15772115115)) (node (lf 16309248211) (lf 882808887433527356) (lf 16309248211) (lf 16309248211)) (node (lf 1153058410315284664) (lf 7674674278363839266836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301985295) (lf 89620667564060) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 117661435084846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 7674476113383164837896) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 7453331373773036159014) (lf 1958079) (lf 1958079))) (node (node (lf 31337759285257) (lf 963883580894396494) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601568) (lf 136353133691000) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621361844068098148) (lf 7748515291257270468616) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3309863) (lf 936842186887659562) (lf 3309863) (lf 3309863))) (node (node (lf 846764701413228684) (lf 1135020364117164048) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 99740291233317385788735498) (lf 76971720040460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332435) (lf 828739303156154380) (lf 8255332435) (lf 8255332435)) (node (lf 3260753) (lf 891813887463702584) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 9003056050843736145988) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 85769423683612) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 1062957271447494724) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 9002857866071852417044) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570256915) (lf 136347495456814) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 1135043453861691438) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 8707529810309797806088) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 9002893904764476096550) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349897) (lf 702645106632753168) (lf 101715631349897) (lf 101715631349897)) (node (lf 13758963909) (lf 963883583645859918) (lf 13758963909) (lf 13758963909)) (node (lf 16846266603) (lf 945830694444744712) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 7453331380370105925682) (lf 3359031) (lf 3359031))) (node (node (lf 1319055) (lf 927825091356901400) (lf 1319055) (lf 1319055)) (node (lf 130305886871749) (lf 936830092729516052) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389566565) (lf 891789698207891468) (lf 8389566565) (lf 8389566565)) (node (lf 3293529) (lf 9002947957855609290808) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 101161244491832) (lf 155653)) (node (lf 1237135) (lf 1134990677302951960) (lf 1237135) (lf 1237135)) (node (lf 130306155323533) (lf 1062930883168428052) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980582645) (lf 936825694481678348) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268778631) (lf 13423108163) (lf 1044943972181147718) (lf 10268778631)) (node (lf 3691405331) (lf 963880281889751068) (lf 3691405331) (lf 3691405331)) (node (lf 103366625961301253300994070) (lf 108858027212870) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298289549712696230074) (lf 9002893894868871446548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 112162401181750) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1116992771199598646) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 909818390100131878) (lf 3318163) (lf 3318163))) (node (node (lf 828750302635262088) (lf 109961363521552) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 13758931077) (lf 981902380201885782) (lf 13758931077) (lf 13758931077)) (node (lf 16846250187) (lf 1062924286098604040) (lf 16846250187) (lf 16846250187)) (node (lf 3277113) (lf 9002857882564526833714) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3260777) (lf 9002893916859104002108) (lf 1335443)) (node (lf 19596607492) (lf 112163609051160) (lf 19596607492) (lf 19596607492)) (node (lf 131405532717255) (lf 1098971775352168490) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130743) (lf 7231871355800711905300) (lf 16712130743) (lf 16712130743))) (node (node (lf 9597722763) (lf 117658683621392) (lf 1098992666073071696) (lf 9597722763)) (node (lf 3825623061) (lf 112162400288814) (lf 3825623061) (lf 3825623061)) (node (lf 1794139) (lf 1044949469739343952) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 8707908119275567382548) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537312403) (lf 13423108160) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150619963546) (lf 1135009369000771642) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443547845) (lf 8560090965708674318344) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 9003074048749571244070) (lf 3522833) (lf 3522833))) (node (node (lf 12550627467) (lf 4295344144) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 981902374027870294) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104127590605) (lf 666609716570521612) (lf 139104127590605) (lf 139104127590605)) (node (lf 3178821) (lf 1098976173398622258) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 8707800054874742849596) (lf 13221568645)) (node (lf 1515657) (lf 8043744270026546003992) (lf 1515657) (lf 1515657)) (node (lf 1728595) (lf 936849882932043832) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 7231925398996240449556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1206980094371930116) (lf 1134996726496591896) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 93694038668630720082395158) (lf 7516717102) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1567320846287716380) (lf 134148203995228) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 909407) (lf 6936804525309719674918) (lf 909407) (lf 909407))) (node (node (lf 10268893319) (lf 13422690371) (lf 10268893319) (lf 10268893319)) (node (lf 16980091037) (lf 136353133035584) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 7453331357280361742344) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 8707709972986590625834) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736280076) (lf 138546787123216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1044949476249747652) (lf 1098953083654496264) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129722695761) (lf 7231925394598193938444) (lf 62129722695761) (lf 62129722695761)) (node (lf 3293515) (lf 7453367412465659838520) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 936856480538820676) (lf 11208302727)) (node (lf 1400973) (lf 918834390011133980) (lf 1400973) (lf 1400973)) (node (lf 8929206034056095482002) (lf 1044938474623066172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615731) (lf 8707691946493453205524) (lf 8389615731) (lf 8389615731))) (node (node (lf 18143082815497) (lf 10939269166) (lf 18143082815497) (lf 18143082815497)) (node (lf 3825655833) (lf 963883575726948398) (lf 3825655833) (lf 3825655833)) (node (lf 843843) (lf 8707493781512778776584) (lf 843843) (lf 843843)) (node (lf 8658067521) (lf 8560136018197622521894) (lf 8658067521) (lf 8658067521))) (node (node (lf 84626873552489231146975240) (lf 981902377450422358) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 680003) (lf 1117005970708299854) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 9002893888271801679880) (lf 16712016101) (lf 16712016101)) (node (lf 3309867) (lf 6936804531906789441586) (lf 3309867) (lf 3309867))) (node (node (lf 270351) (lf 1135043453861691408) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 1098955282677751820) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846332147) (lf 7674692288364302270476) (lf 16846332147) (lf 16846332147)) (node (lf 3227987) (lf 7748542339243313807416) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 155659) (lf 3342685) (lf 1044936275599786040) (lf 155659)) (node (lf 2214830105) (lf 7600878297068635340824) (lf 2214830105) (lf 2214830105)) (node (lf 1062963875027697804) (lf 909818390569893926) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 76971988680716) (lf 2023543) (lf 2023543))) (node (node (lf 13490004101) (lf 10939662403) (lf 936859779073704010) (lf 13490004101)) (node (lf 32439284424723) (lf 1135017067730141212) (lf 32439284424723) (lf 32439284424723)) (node (lf 118211661586583) (lf 1098987168514957382) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366109) (lf 9002920916466635718676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161436819) (lf 100066497790006) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 1117002670965456950) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 860261) (lf 6936741458422261956616) (lf 860261) (lf 860261)) (node (lf 3211529) (lf 936839988132839462) (lf 3211529) (lf 3211529))) (node (node (lf 3959660571) (lf 981868287690473488) (lf 3959660571) (lf 3959660571)) (node (lf 56630687948871) (lf 119860458553434) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 1098953083654471688) (lf 1941613) (lf 1941613)) (node (lf 3473723) (lf 8560172053591711318066) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3195245) (lf 8560181066288524214332) (lf 872488965)) (node (lf 1324087980348203014) (lf 109961364242456) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1071971074416656526) (lf 882803389875388466) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577781943) (lf 747678907909849108) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476787339) (lf 138549404860432) (lf 115454895652946) (lf 11476787339)) (node (lf 7852154901) (lf 109963645501486) (lf 7852154901) (lf 7852154901)) (node (lf 67626072694811) (lf 115455097012306) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606910140) (lf 7231889380094826070054) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10537312389) (lf 13691805760) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026781) (lf 1135019268766662714) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 7231952413996934955016) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 8560090984400371990570) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 119852807602192) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 630578720997998600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930598604) (lf 6789149493632830849036) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293509) (lf 9003056040948131495986) (lf 3293509) (lf 3293509)))) (node (node (node (lf 882786900221427845) (lf 3342709) (lf 103360267747388) (lf 882786900221427845)) (node (lf 127555698213000) (lf 1134990677303492632) (lf 127555698213000) (lf 127555698213000)) (node (lf 12470404365078690807826) (lf 101161445818424) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775456441) (lf 8560090972305744085012) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13758603405) (lf 89620667170844) (lf 13758603405) (lf 13758603405)) (node (lf 101717107957911) (lf 113263120072750) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 5460866824533992112136) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 828753596807315494) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 113263389204558) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 1117005965339246656) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 846751502910849032) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 7748515309948968140842) (lf 3195173) (lf 3195173))) (node (node (lf 88521223348365) (lf 136352864600080) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476249731208) (lf 846753702135431180) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1990771) (lf 9002812825677532119052) (lf 1990771) (lf 1990771)) (node (lf 3440975) (lf 882806688208945208) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 9002947964452679057476) (lf 11208417415)) (node (lf 15906201741) (lf 918836589034422300) (lf 15906201741) (lf 15906201741)) (node (lf 16443285653) (lf 909834883244310596) (lf 16443285653) (lf 16443285653)) (node (lf 8255332443) (lf 7453331363877431509012) (lf 8255332443) (lf 8255332443))) (node (node (lf 10035389081661512728588) (lf 13690757166) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524279136281) (lf 981902372551442478) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 6567707497755597504520) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 7453367402570055188518) (lf 17249050873) (lf 17249050873))) (node (node (lf 84628054252200188107194376) (lf 1135024764781297750) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1728707) (lf 1135024767264325718) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 8560199052099731406856) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 7674674294856513683506) (lf 3440943) (lf 3440943))) (node (node (lf 778267) (lf 918820096091324440) (lf 778267) (lf 778267)) (node (lf 8043708269824413548682) (lf 828743701672427540) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315699) (lf 9002857861673805905932) (lf 16846315699) (lf 16846315699)) (node (lf 3424599) (lf 8707773031077955321912) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 9003056044246666379320) (lf 1204357)) (node (lf 4362346521) (lf 837753097870065688) (lf 4362346521) (lf 4362346521)) (node (lf 44535523139655) (lf 1098969576328912934) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896983) (lf 1044912086343974924) (lf 7986896983) (lf 7986896983))) (node (node (lf 1006739467) (lf 89620666875920) (lf 9003074068540780544074) (lf 1006739467)) (node (lf 133603213631667) (lf 112160655933468) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211594469526) (lf 111057050468426) (lf 118211594469526) (lf 118211594469526)) (node (lf 114852675792889672658419772) (lf 9002947938064399990804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677893651) (lf 109963646361658) (lf 1677893651) (lf 1677893651)) (node (lf 103916399648939) (lf 8043708257722201391158) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852564549) (lf 765686709349597192) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 945847187119161382) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 85764994203664) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504384708614) (lf 1135043459230433400) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314408036) (lf 6124985642184786214924) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 9002920932959310135346) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 909830484728037436) (lf 1409392645)) (node (lf 15503646887) (lf 963882480644571160) (lf 15503646887) (lf 15503646887)) (node (lf 62127843434513) (lf 1062947375842844722) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306077785) (lf 6789167512429386874900) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13624500363) (lf 89620398735384) (lf 127550328897624) (lf 13624500363)) (node (lf 499733) (lf 102262098051118) (lf 499733) (lf 499733)) (node (lf 137453652033738) (lf 6174736447) (lf 137453652033738) (lf 137453652033738)) (node (lf 1056887) (lf 7231925408891845099558) (lf 1056887) (lf 1056887))) (node (node (lf 1677910023) (lf 10939662400) (lf 1677910023) (lf 1677910023)) (node (lf 68723570860061) (lf 119860189937728) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 7748461248061741924360) (lf 6912794663) (lf 6912794663)) (node (lf 3244315) (lf 7453313361573549899818) (lf 3244315) (lf 3244315))) (node (node (lf 33537319477269) (lf 112162400288784) (lf 33537319477269) (lf 33537319477269)) (node (lf 110514274869385) (lf 891787499385962504) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960527) (lf 7748380185467472363532) (lf 7449960527) (lf 7449960527)) (node (lf 3227975) (lf 7453331383668640809016) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 1044938474623041596) (lf 4764803079)) (node (lf 1342130966160039946) (lf 109961632137244) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14698602707) (lf 1062950674377728056) (lf 14698602707) (lf 14698602707)) (node (lf 141303956185273) (lf 7231952420594004721684) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1140973575) (lf 927831143905607708) (lf 1140973575) (lf 1140973575)) (node (lf 135801968418983) (lf 136352864600110) (lf 135801968418983) (lf 135801968418983)) (node (lf 2097312) (lf 6936606350433440595976) (lf 2097312) (lf 2097312)) (node (lf 2056383) (lf 9002839861568947552294) (lf 2056383) (lf 2056383))) (node (node (lf 1253401) (lf 13691125827) (lf 1253401) (lf 1253401)) (node (lf 11806208975238779568160) (lf 117661436018774) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621357445551800420) (lf 7305793433487435923464) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326245) (lf 7748542331546732412970) (lf 3326245) (lf 3326245))) (node (node (lf 6936696433977169445004) (lf 13691125776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175256455500754599946) (lf 909804096918732812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679219) (lf 7453313345080875483148) (lf 7852679219) (lf 7852679219)) (node (lf 3178833) (lf 7453376419664914595896) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1098986069003272260) (lf 1122313)) (node (lf 15906349197) (lf 109961632284700) (lf 15906349197) (lf 15906349197)) (node (lf 134154513055892) (lf 107758515617860) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599019) (lf 846758099980615700) (lf 16980599019) (lf 16980599019))) (node (node (lf 1543675923) (lf 10939662382) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023577) (lf 1117012562409111598) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 7674512142180183867400) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 882796792604295206) (lf 3187075) (lf 3187075))) (node (node (lf 88520954912905) (lf 136350381572208) (lf 88520954912905) (lf 88520954912905)) (node (lf 1459221259480481796) (lf 136352864600176) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266859) (lf 936823495458422792) (lf 8255266859) (lf 8255266859)) (node (lf 3375413) (lf 8707691962986127622194) (lf 3375413) (lf 3375413))) (node (node (lf 86441664369572614215221262) (lf 83567179055128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 114912724082885) (lf 882786897200971796) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867123) (lf 9002893890470824935436) (lf 68727597867123) (lf 68727597867123)) (node (lf 3211609) (lf 936849883737489464) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 7748515319844572790844) (lf 1204359)) (node (lf 1319065) (lf 981868287690801176) (lf 1319065) (lf 1319065)) (node (lf 131405666967755) (lf 93464394457130) (lf 131405666967755) (lf 131405666967755)) (node (lf 113038991888536552793096246) (lf 6272640663966070390804) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5033287691) (lf 10939269136) (lf 1062963868517204048) (lf 5033287691)) (node (lf 1089971177395601554) (lf 8043708243428550230044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 189124053770326) (lf 1098989367538212938) (lf 189124053770326) (lf 189124053770326)) (node (lf 114852675792886373586534460) (lf 1062930883168370708) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946329093) (lf 981886984287633466) (lf 1946329093) (lf 1946329093)) (node (lf 138001260109995) (lf 112162668806202) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 7231925392399170682888) (lf 16443580645) (lf 16443580645)) (node (lf 3326221) (lf 1098969576328855590) (lf 3326221) (lf 3326221))) (node (node (lf 12550643867) (lf 85769423388688) (lf 12550643867) (lf 12550643867)) (node (lf 113812943986823) (lf 9298122896727891165262) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639378441600868452) (lf 7231790286609372577804) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3473729) (lf 8560235103986494619698) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 7748569363040101335100) (lf 4630683653)) (node (lf 1908903) (lf 1135019266484961304) (lf 1908903) (lf 1908903)) (node (lf 14027448525) (lf 860290895269298232) (lf 14027448525) (lf 14027448525)) (node (lf 66527500640313) (lf 8560054943508725055508) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944059559941) (lf 112163273506840) (lf 1099008059235991640) (lf 15944059559941)) (node (lf 1499191) (lf 13690732590) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 129749620613208) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 801731999043043366) (lf 1007727) (lf 1007727))) (node (node (lf 3691175943) (lf 113263120769102) (lf 3691175943) (lf 3691175943)) (node (lf 8389107741) (lf 113263388508224) (lf 8389107741) (lf 8389107741)) (node (lf 15638257831) (lf 8707691939896383438856) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 9002839863767970807850) (lf 3490077) (lf 3490077))) (node (node (lf 51131384569877) (lf 13422297104) (lf 51131384569877) (lf 51131384569877)) (node (lf 128107132035269) (lf 74773166751752) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407344877774) (lf 7453250294686092181516) (lf 131407344877774) (lf 131407344877774)) (node (lf 3162443) (lf 846777891189915704) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 9003056046445689634876) (lf 4764917767)) (node (lf 15771984011) (lf 85769423536156) (lf 15771984011) (lf 15771984011)) (node (lf 14698569875) (lf 909830485197799484) (lf 14698569875) (lf 14698569875)) (node (lf 1121531563521933496) (lf 7748461254658811691028) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892706443) (lf 1116982328255512604) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 119860458373166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 7748263089678137262088) (lf 942181) (lf 942181)) (node (lf 1153058960071049406) (lf 7674692302657953431590) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 48929945329673) (lf 981897979403911246) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705568800) (lf 138552156946556) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835915977) (lf 882780299661443080) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326247) (lf 8560226092389193351210) (lf 3326247) (lf 3326247))) (node (node (lf 846763051944411276) (lf 1135024762163740688) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 120410416455883) (lf 76972190007308) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255332403) (lf 828739303424589836) (lf 8255332403) (lf 8255332403)) (node (lf 3293521) (lf 8560181064089500958776) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1188959098322862084) (lf 10939293712) (lf 9003074065242245660740) (lf 1188959098322862084)) (node (lf 11142328850567594852366) (lf 1116978477548437532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 1098986074036666436) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 7674728321559367811092) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 138549404860462) (lf 5570453523) (lf 5570453523)) (node (lf 136901614297241) (lf 109963377115190) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925283) (lf 9002677715489687502856) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 7453376409769309945894) (lf 3252619) (lf 3252619))) (node (node (lf 720660063086346376) (lf 83565970915344) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125907840344261) (lf 981897982155374670) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 8560235080896750436360) (lf 15906726091) (lf 15906726091)) (node (lf 3408183) (lf 846774592386596914) (lf 3408183) (lf 3408183))) (node (node (lf 1564833) (lf 963853888912736280) (lf 1564833) (lf 1564833)) (node (lf 112713566560397) (lf 945837291984273428) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724936103172250681444) (lf 8560181039900245147660) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3359067) (lf 945857082723811384) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3244381) (lf 1044936275599753272) (lf 90119)) (node (lf 1564823) (lf 819738699360550936) (lf 1564823) (lf 1564823)) (node (lf 130305886822541) (lf 1098983322371915796) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712114405) (lf 8560226075896518934540) (lf 16712114405) (lf 16712114405))) (node (node (lf 110511187370119) (lf 13691543619) (lf 1062958370959065158) (lf 110511187370119)) (node (lf 7717969971) (lf 981894680399265820) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038939215151126) (lf 108858027245638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 8560181044298291658772) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 927841589735833654) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1135007169977516086) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 7305658325498614562824) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 9002920926362240368678) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 112160386777104) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 117661435297878) (lf 15369543813) (lf 15369543813)) (node (lf 16846250155) (lf 1098953083654438920) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 7305793456577180106802) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3309929) (lf 7453376421863937851452) (lf 1597587)) (node (lf 1368103) (lf 927851484602286104) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 860290894866645042) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 7305658332095684329492) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403029131) (lf 119857706909712) (lf 8707908152260916215888) (lf 10403029131)) (node (lf 499763) (lf 100063074762798) (lf 499763) (lf 499763)) (node (lf 51133398278219) (lf 1062963868517261392) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 9003056024455457079316) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86321931657349) (lf 13422321728) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227823600260169882) (lf 112163609329722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008067021611204) (lf 8707664918298619166728) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3391763) (lf 6789203553321033809962) (lf 3391763) (lf 3391763))) (node (node (lf 14698111115) (lf 13422149648) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 9150566962934502342742) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484325) (lf 8559955859918876213260) (lf 16980484325) (lf 16980484325)) (node (lf 3195205) (lf 1044932977064902706) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 9002947960054632546364) (lf 10000375941)) (node (lf 1908921) (lf 963853890657894424) (lf 1908921) (lf 1908921)) (node (lf 63228026216531) (lf 936849883938816056) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955257345633878072) (lf 7305712375291212873748) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537246859) (lf 89620667023388) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407855638) (lf 136347495432238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 191323345494044) (lf 1062977062656868447) (lf 191323345494044) (lf 191323345494044)) (node (lf 115457138689183988937637950) (lf 7231952430489609371686) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282175639) (lf 136352864952440) (lf 12282175639) (lf 12282175639)) (node (lf 138551150198940) (lf 138552156323904) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 7674692286165279014920) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 9002857878166480322602) (lf 3490079) (lf 3490079))) (node (node (lf 86322065875085) (lf 13691846672) (lf 86322065875085) (lf 86322065875085)) (node (lf 936859236700815496) (lf 666609717040283660) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13577380161132323242088) (lf 7674647252368028483596) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342667) (lf 7674728341350577111096) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 936856480807256132) (lf 13355786375)) (node (lf 1941675) (lf 9297978754052024352796) (lf 1941675) (lf 1941675)) (node (lf 16443400389) (lf 1062952873400983612) (lf 16443400389) (lf 16443400389)) (node (lf 8389615723) (lf 9002839851673342902292) (lf 8389615723) (lf 8389615723))) (node (node (lf 44531361882121) (lf 13423108142) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639543) (lf 981897974504865838) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 9002641686692668473352) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 8707709970787567370278) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252200188107210772) (lf 981902379597906006) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1614019) (lf 1135020369217814606) (lf 1614019) (lf 1614019)) (node (lf 15638241481) (lf 8707754990291166740488) (lf 15638241481) (lf 15638241481)) (node (lf 3326251) (lf 7231952437086679138354) (lf 3326251) (lf 3326251))) (node (node (lf 778273) (lf 702645107840745496) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 747678908379611156) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662547) (lf 846753701665669132) (lf 16443662547) (lf 16443662547)) (node (lf 3277139) (lf 909828285704781880) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 9518817189505810874372) (lf 3318163) (lf 1062950674377703480) (lf 9518817189505810874372)) (node (lf 2214830097) (lf 7896026202248525037592) (lf 2214830097) (lf 2214830097)) (node (lf 1062962225558880396) (lf 936839988334166054) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147507) (lf 1044912086343942156) (lf 8121147507) (lf 8121147507))) (node (node (lf 13490135177) (lf 136350381572163) (lf 1044946171204403274) (lf 13490135177)) (node (lf 63225878470707) (lf 927853683893977116) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164759) (lf 936859779543466058) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366077) (lf 936830092259754004) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7748434236364146507923) (lf 1116992774085738550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 1135017069474971702) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 7231889363602151653384) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 8560226090190170095654) (lf 3227913) (lf 3227913))) (node (node (lf 6107144219) (lf 83570400100368) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504854511682) (lf 1117012568046501978) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930667) (lf 8707908112678497615880) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506491) (lf 9002893911361545863218) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 9002902924058358759484) (lf 1409359877)) (node (lf 1324114368627269638) (lf 1117002668952191000) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1071971074416623758) (lf 891810589130145842) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577650871) (lf 8560036929110215540756) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624270987) (lf 89620398587928) (lf 1044950569250914386) (lf 13624270987)) (node (lf 499769) (lf 112162668757038) (lf 499769) (lf 499769)) (node (lf 104576584825608357357961242) (lf 1044950569250971730) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703804) (lf 9002776811174164250662) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 702645114753925252) (lf 113260637044800) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723839311931) (lf 13691846720) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 7305739390291907379208) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 9002812842170206535722) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 136347495284752) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 666607518017028104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 7231871351402665394188) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 9003074055346641010738) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1044938474623008828) (lf 1105927)) (node (lf 1400875) (lf 9298275989428408090648) (lf 1400875) (lf 1400875)) (node (lf 12470512451469747699730) (lf 101161244287032) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303956283625) (lf 8707664924895688933396) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 918820095354028164) (lf 109962102800412) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669491) (lf 117661166649390) (lf 135802102669491) (lf 135802102669491)) (node (lf 17248690337) (lf 6124949611188743929864) (lf 17248690337) (lf 17248690337)) (node (lf 2105535) (lf 828753597075750950) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 117661435715670) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 981902372551442496) (lf 516143) (lf 516143)) (node (lf 66528037642341) (lf 8560136001704948105224) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 8560172049193664806954) (lf 3227941) (lf 3227941))) (node (node (lf 103914654638229) (lf 138551887888400) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 6936804511016068513804) (lf 7986913395) (lf 7986913395)) (node (lf 3457359) (lf 8560172056890246201400) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 8560235113882099269700) (lf 13355901063)) (node (lf 1548429) (lf 837755300114546716) (lf 1548429) (lf 1548429)) (node (lf 16376283332) (lf 936856481008582724) (lf 16376283332) (lf 16376283332)) (node (lf 8255332411) (lf 7674692292762348781588) (lf 8255332411) (lf 8255332411))) (node (node (lf 10035389081661512728584) (lf 113260637044782) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 4362543129) (lf 117655261069358) (lf 4362543129) (lf 4362543129)) (node (lf 1990885) (lf 6789068426640514777096) (lf 1990885) (lf 1990885)) (node (lf 2105597) (lf 7674728331454972461094) (lf 2105597) (lf 2105597))) (node (node (lf 84122774184073) (lf 119857707090010) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 119860190117978) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 9002920909869565952008) (lf 8255283307) (lf 8255283307)) (node (lf 3457327) (lf 828760193877082162) (lf 3457327) (lf 3457327))) (node (node (lf 188431) (lf 702645112269930520) (lf 188431) (lf 188431)) (node (lf 8634004080183119200394) (lf 860290892853379092) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16309182643) (lf 7674728317161321299980) (lf 16309182643) (lf 16309182643)) (node (lf 3490135) (lf 9002920936257845018680) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 9003074058645175894072) (lf 1335429)) (node (lf 4362346513) (lf 109961363849240) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929465358) (lf 882810541734133802) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896951) (lf 8707908114877520871436) (lf 7986896951) (lf 7986896951))) (node (node (lf 1812045835) (lf 10939121680) (lf 945870276863344720) (lf 1812045835)) (node (lf 133603213598867) (lf 1117004868243882012) (lf 133603213598867) (lf 133603213598867)) (node (lf 135254360342678) (lf 111057050501194) (lf 135254360342678) (lf 135254360342678)) (node (lf 114852675792889672658288700) (lf 8560235087493820203028) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946329107) (lf 112162669617210) (lf 1946329107) (lf 1946329107)) (node (lf 103916399648923) (lf 9150512902146787754038) (lf 103916399648923) (lf 103916399648923)) (node (lf 958565) (lf 9002776794681489833992) (lf 958565) (lf 958565)) (node (lf 3195149) (lf 91265639841830) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957988797898440714) (lf 85766202163216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98531217821735768159698950) (lf 8043744299713359953998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639371844329750628) (lf 6567707499954620760076) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3375425) (lf 936846584934170674) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106501) (lf 3285391) (lf 909830484996472892) (lf 106501)) (node (lf 1035927981061849222) (lf 981896879154085912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 184725470322766) (lf 1098976173398417458) (lf 184725470322766) (lf 184725470322766)) (node (lf 66528306077753) (lf 6936741465019331723284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7453250302387237781643) (lf 109962102767640) (lf 134148203970648) (lf 7453250302387237781643)) (node (lf 958525) (lf 1116994970222805038) (lf 958525) (lf 958525)) (node (lf 120410617757850) (lf 6376095832) (lf 120410617757850) (lf 120410617757850)) (node (lf 1056879) (lf 7305712385186817523750) (lf 1056879) (lf 1056879))) (node (node (lf 3691192343) (lf 136350381572160) (lf 3691192343) (lf 3691192343)) (node (lf 4362575901) (lf 13422690368) (lf 4362575901) (lf 4362575901)) (node (lf 16040927463) (lf 828737104132898824) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 828755795830571050) (lf 3375389) (lf 3375389))) (node (node (lf 51129505521677) (lf 1116992771199516688) (lf 51129505521677) (lf 51129505521677)) (node (lf 128107132035271) (lf 909801897895477256) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449731119) (lf 747674509863337996) (lf 7449731119) (lf 7449731119)) (node (lf 3260743) (lf 7674692312553558081592) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 1062952873400959036) (lf 2617368583)) (node (lf 1342130966965346314) (lf 112160655392796) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16309215443) (lf 1098979471933562936) (lf 16309215443) (lf 16309215443)) (node (lf 1153058410315284712) (lf 7305739396888977145876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3154255887) (lf 963859940924637212) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 138551887888430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17181573280) (lf 7231754255613330292744) (lf 17181573280) (lf 17181573280)) (node (lf 2023663) (lf 7231970444888118886438) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 136353133387896) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601592) (lf 119860459274330) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621361843598311524) (lf 7453367386077380771848) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162407) (lf 909820589123387434) (lf 3162407) (lf 3162407))) (node (node (lf 720662262378037388) (lf 136353133035536) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175328513094792527882) (lf 936825694683004940) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986896979) (lf 7674674273965792755724) (lf 7986896979) (lf 7986896979)) (node (lf 3211601) (lf 7674737348549831868472) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13745036271623) (lf 3473791) (lf 1044942872669552708) (lf 13745036271623)) (node (lf 129754989936780) (lf 112160655540252) (lf 129754989936780) (lf 129754989936780)) (node (lf 134154513055892) (lf 1044942872669577284) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599003) (lf 8560136008302017871892) (lf 16980599003) (lf 16980599003))) (node (node (lf 1812111379) (lf 7516741678) (lf 1812111379) (lf 1812111379)) (node (lf 11511308769138242404376) (lf 136347495825454) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1990887) (lf 666607517815701512) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 8560172046994641551398) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349909) (lf 138549404860528) (lf 101715631349909) (lf 101715631349909)) (node (lf 1459221259480481796) (lf 138551887888496) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 8707800026287440527368) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 9002839868166017318962) (lf 3424565) (lf 3424565))) (node (node (lf 1319067) (lf 109961363701784) (lf 1319067) (lf 1319067)) (node (lf 130306155323595) (lf 891794096455729172) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389599349) (lf 7674737324360576057356) (lf 8389599349) (lf 8389599349)) (node (lf 3227993) (lf 8560226100085774745656) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 882808886963765308) (lf 1335431)) (node (lf 1368227) (lf 83570400428056) (lf 1368227) (lf 1368227)) (node (lf 114912858300559) (lf 93464864456746) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130803) (lf 6567788569145960087572) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885902347) (lf 13423108112) (lf 1098992666073038928) (lf 2885902347)) (node (lf 1089973376418857106) (lf 8043744272225569259548) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 189121973370904) (lf 945870277333106768) (lf 189121973370904) (lf 189121973370904)) (node (lf 139105067245805) (lf 1098959680724205588) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182728842672787832836) (lf 102265521045562) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010609527555859234970) (lf 963872580610555962) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241477) (lf 7453286321284087955464) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 1062940778773053478) (lf 3375377) (lf 3375377))) (node (node (lf 14698127515) (lf 1116978477548142608) (lf 14698127515) (lf 14698127515)) (node (lf 127008023060679) (lf 981897975981359182) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639757) (lf 7305577262904345001996) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506497) (lf 9002956961756329164850) (lf 3506497) (lf 3506497)))) (node (node (node (lf 565253) (lf 3457393) (lf 936852082492309564) (lf 565253)) (node (lf 12416508041) (lf 7896134288639582126104) (lf 12416508041) (lf 12416508041)) (node (lf 14027448521) (lf 846777891391242296) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445950943288) (lf 9002776801278559600660) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1206973497100812292) (lf 981874339165716504) (lf 1062977062656868444) (lf 1206973497100812292)) (node (lf 30239992635415) (lf 113254932676654) (lf 30239992635415) (lf 30239992635415)) (node (lf 191323345494106) (lf 134148203995224) (lf 191323345494106) (lf 191323345494106)) (node (lf 1007711) (lf 8560090982201348735014) (lf 1007711) (lf 1007711))) (node (node (lf 5838659591) (lf 113263120072771) (lf 5838659591) (lf 5838659591)) (node (lf 11658900736126696767516) (lf 117661435084864) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16040911047) (lf 9002839845076273135624) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 7305757423382114566186) (lf 3522845) (lf 3522845))) (node (node (lf 51131384569869) (lf 13690732560) (lf 51131384569869) (lf 51131384569869)) (node (lf 114912455598217) (lf 74773166784520) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856946281) (lf 765688908372852748) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195211) (lf 8560136028093227171896) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 9003074060844199149628) (lf 4765048839)) (node (lf 129205167022219) (lf 1116978477548290076) (lf 129205167022219) (lf 129205167022219)) (node (lf 16309182611) (lf 936852082962071612) (lf 16309182611) (lf 16309182611)) (node (lf 1153058410315186360) (lf 828743701202665492) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13892706439) (lf 1134996726765027356) (lf 13892706439) (lf 13892706439)) (node (lf 9076653868811560468630) (lf 13691125806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827459) (lf 630578720528236552) (lf 827459) (lf 827459)) (node (lf 2105473) (lf 7748479278952925855782) (lf 2105473) (lf 2105473))) (node (node (lf 48932092846101) (lf 113260637323342) (lf 48932092846101) (lf 48932092846101)) (node (lf 565315) (lf 963883583377424462) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 882780299929878536) (lf 16712016103) (lf 16712016103)) (node (lf 3162411) (lf 1044928579018358826) (lf 3162411) (lf 3162411))) (node (node (lf 846764701413179532) (lf 1135026961187029008) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 129206509478091) (lf 76972190040076) (lf 129206509478091) (lf 129206509478091)) (node (lf 7718199347) (lf 8560117989505461846028) (lf 7718199347) (lf 7718199347)) (node (lf 3342673) (lf 8707755016679445807160) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188963496369373188) (lf 10939293742) (lf 909835982286176326) (lf 1188963496369373188)) (node (lf 11142328850567594819598) (lf 1134992876326354972) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587159) (lf 1098986069003329604) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846250203) (lf 882786896731209748) (lf 16846250203) (lf 16846250203))) (node (node (lf 82814444134824463330082835) (lf 837769597188259894) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622809) (lf 112162400370742) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 6567788562548890320904) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 891803991590617126) (lf 3260675) (lf 3260675))) (node (node (lf 828750302635278484) (lf 819738698689216528) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15369576645) (lf 113263388786766) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 9002956938666584981512) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 846774592655032370) (lf 3424567) (lf 3424567))) (node (node (lf 1269911) (lf 981868287690653720) (lf 1269911) (lf 1269911)) (node (lf 130305886871693) (lf 81370236518420) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104933028083) (lf 8707754992490189996044) (lf 139104933028083) (lf 139104933028083)) (node (lf 3391835) (lf 945857082992246840) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p35517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140c2ff85ac830306040fc8184a27b043423242c7869a0b1a89bc6610f4d44d60198374a26702ac1f65131833e066c1f6512d8f2e1da643887688e73219439c511f8292060a886c5cb221a1f22626c6750ce6140a625c5810b79255605583ee905f19dc3564821831e12c23f5c0ab07e11ec633d845b09711d5e3388195061d1c36025838883bf17bc086829c83bb07740fb81de8e1313a48b1859a8dfb14d402f83948df3089437ac07d0e9a198642f870c86ef0ddc803851b0a3e14748048fcb201644f48ac8dda8cbb010406743778eae34dc01883771fce14148ab8523201208943a786fd105e44548ab8523201244dc898900a890b1984365865c86ef0ddc89b900b0a0a13c4276848506be0d847e58fd90a46402438483ef08363fcc2e28954890b0ddc3ab8d37226e402c28284f109da12147e5852320121c241f782250e961bd43d886f9228a3fca37cc5c50a0a1d343a786f90dfa208441785550e5b13842cb470987ea40147f9868d0b8a08942cc8705a29a1d3a242c37709e213b489a87ad0e0a1d4c24283f106de44dc2a5852707fe449c6ed4485890a0f7489b91350f4e1be4386836f0a96149c3ab8d370a960ffc1fb8ddb1fe60f34073807d09e213ac02780552259121689b83770eae34dc89a87a50dea1ec41b7854b09e213b427583ef228a0f342378479088a12cc22a811116aa1214027805522a912162a5836f0eae34dc89a87a50dea1ec48a283cd08261e9c37c870d21fa121409c807e890b1d5c69b84f109d6312c6268fd9090a0eb421387eb00de1c24104872d0416059c03f43778eae34dc28280ab1bb600b488f8fcb06be0ddc3ab8d370156376c01685052291447e3ab8d370156376c01680b51e6e44dc80585050a4640242b982250e9e1bf441791328ebf00b407380be8eaf44dc80584f309e213bc2758c4b2296006c010809322ba138c27385d30baa3ff47b791691f96447c7f380b501563cdc6ed803722861d2c37a87570ebe095c11d83031d9a0a8415e823100be3f641da83ad091a122c16e511fa29645a488f8fcaa2b30adc8ac516ba2121e928b4c36f22af44dc2a591570a4d459e1398ddaa2bb457480491578a0a148c7e583710f5a1c143a9915704490dc61af8370a2cb1a3c2cd515d8b1a452c89b854b0a4e447c8ae516390562174409515d9fce45748b0c23b1d9945768a580ab1bb600dc05a8f370ae644dc04980212016141427984ef0a5e08943a586f50eae1d7c409825709d20c0c0058231057a0a841558f6ea29744dc805914b22b9457e2b88596a2bb13cc27882b90556397c7b78043020a00a21bcc35f06f1456e2b98596a2ab0eb47ec514ba29600dc6ed915522b309bc7dd51578a4600fc7e55155a26e454e15b900aa297452c8a15151a1d220aa8a7c3750b361ea48a6c84f105d452e00e804f00ce3f648a78fcb0a4640243a586f510261d5c0328ecd0a5a0d8489b900b0a0a13cc2778231057a453479b8573229613a28a7c7530e0a1eb41b09134a29b44dc80582b704c63eea8a5c5d5053a3dba89bc5251f9600fc2829137044945263d68705228f1d4c11251458826106c7ec852d00aa0e4a89bc7530e0a1eb42928fcb007e44da8a1c505044944f62c680372016141427984ef06be0dbc293913d05723dbc72f82b7020a0a7c7dd8303062a3cdc04c85732283095c3af86f5227f1e941bc513d8a3a44ee155900aa27318bc0a982daa24b029c892513786be44d628283788f7b1ef442e87a4a267166c898c68d200944be1248d36a25b0eac7ec511f8126447c72f8523201215c41b185252016141423490051ffa1a34253911521e20f6288fc525223d44ae2098442a2531ef442e874aa24f00e428c8224a24b006c00980a50122448e0ba816f041144863178153092d1ca641b8728a23f0ae4805511d8c92193c36e511b80920e2288cc73110222162889c677097116761b591128b33167426d8598a22f445c0bb812ea22f44141048171025d44562b8859aa227162405a83eea2231a0419051058206040410450c98aae44143ab46b1838e0734063820902024322357c6af0d921ac2864c21f019e00a40e390c8a1b743840c150c9839a43223aec22321b51c1e383875c8f73203c3dc50efa1de1d7a887c6c70b9621bc886c8711071442e42e87bca2131bd43d851078f62441642e881ea20721743af51018d1a166a87fc7b30f7d43d62b990f4a1f3052410447e7903e212487c47018e021f9a87ec52d072543ee37c8820a1f3155c27185fca1d7147c87547b38df21eca87bc7c1109e1f9287ac82b0b3543ce1eb87c50ec943c63de90ef90ba20aa876c6e30b951d6642f8758a1d70d9c1de840307111f1638287c48ec31d6442f8760a1d321743ab4763909e1d8a873c52f0aad1c864208720a1cb05340a88028a1c7053c0a58028a1c305140a18028a1bf067c25c50dd81ae03ba1adc34906b52c16082829c9427284c58282f305ce281a582ca13160a0b945104a1385e20b8c1778a12a1b704142f4829ca1b307e40ff81daa1af066c0cf83f0a1ab07ec10081daa1a70adc80850cf843e13dc14a8236a19b433c86682b305463e12868c6cf0d92096419250cf855e433a866d0cd219f0adc1538f76a19b3d941558fc2a19701a4864c06d0411431e17c814703010dce1af8372a18b00c401d80371999) (ReplayFast.packedGroup 6 0x48064238798824f049c0908028a3ff43ec38b51fd825206028e2c19f238947ee21984d0a3f343ec41651f7879e105a8eec6eb23b947d63aa87aea3e70d648f8d14f02d547be87182dca3db036c20c47258e4a03b28f5c189038547a60a382daa36316c48d851e781ae478a8f2c047019d478e1ad91b301d9478633e81a1052e0c9a8efc5b323bb46ec8edd1590b911d0e39c87428e7f1cfc43651d9828e0b728ebc13902d54756372835aa3a7086c26b51d1833e12ea8e7c3dd08aa12d28e6c5b1082d472e2a383aca3930dec8c751c7831e12f433484b0a38b0f7425d51c38e0a166a8e0c2190252075a8dfc3dd237b06a434184baa37708448dcc6eb06b546de1bd8410a36b03bc8d9c7230f3d46c606c8416a31f09c41378410a30b20fc2e551598f4221128a7c7310f3d44fe3e4871ea26b16dc13f51018e021eaa87ec669095d43ce00680c2a1bb08140c147458a8a1d1243dc029024605fa43cc06100c6082243bc00f0e8121d60fa88188e4b1c94422487387321262438c0d901dd21be0a9862f2242115c16f810d053d219608685ef053d218e34b850f0d311ac602386b090bf145489f485d86d6463a0c2c5210309215e1af914e8df300c437c47e78a121f9a428c50f2201213e05190f290970d3c8c2484186924562410c35f226920462648820901f0d8487e435d86920d7213ec34f04f90f6e1b183da9007085c86e438f86c20e3a1cac36107290b261a682c884ff0d3c13f43d786c60f5a162c34d05890c361a5830c86b30d241ac435786920d5a1aac34906a91e8e01e8372889f0d94227439186c20e421c9c36107250e5e1b0839688970d94225445386ca114a226c365089912c626484b0882f133420b47278f461c9a3d0c7a30f411e463d187908f071e8c3c147738f461dca399c7a30e651c963d1872483eb20440fa473d90221cf23e8c8110fa11e5640888028e472044391473190221cc23aac7950ea91c763ca871c8e271e54389400f901e003a405c80f10151fee40787fa8fbb203c3ee471b901e1c6a41fc841107d1f3e42087ce8edf21043b745e190ae17823bbc8570eed1fb642b87ec81ff219407f484790ca218a3ffc8650ffd1e264328788902b21c440a470390e21c0a3fec8710ff91f2643887c88f0f21c43c3477b90e21dea41bc8371095202641b88088ff320dc3fc4793906e1e4a3c2c8370f09065e4278196900f213c40347d9909e1f623e0c84f0f811c6642787188feb217c3fa47d790be1f5a3a3c85d0e8d1bce42e86f28fc321743f046c790ee1b1a40ec87b0d8d206e43986c6903321e4363481790ea1b1a40ac86f0d8d1876428861c8bc3211c2f044e9903213a2409c81709d11d2640a84e88e8f204c2744745903a13a23a0c81b09d107d63a381f48e6b1d140fa47278e9207d2381c74103e9065e39a819681ff1c9c07f400f8e06003a37fc6ff001d1bee37d800e8def1bdc00746f38de6003a189c34b06250c3e1a5830e86230d2c18844af899212ba243c4cb090d122626584888833133420c43d586c60f521ecc36307b10f4e1b183d288a30d94228519986a246628b6c57722d944c61b59130a2670dac899513d8bde44f23f5c36b0fd546be10d84d48eaf0d2c3ab495586d6255237ec3610df91c361b3870ca2370d9c88d511186a244421c4c36707110fce1b583f287db0dac1f643eb86d60faa582c22316090b661a982d885bb0d4c16e42df86a60b7a193c351064d0c861a88320863f0d4418f4237843e08da14cc22305310a76111829c88cb0db423243ad86d20eb216bc35305ad0b6e1a982da8543088c150429b84460a6a14fc223053d09861108260875f0da41d743ab86d20eaa1d3c369074d0ea61b483a887df0dac1f743f186d60fc286bc36b21ad467e1b4919e83bf088c0ef513986a644e2875c04921d546b628e860a8e5f215c39747438e8607d28d5c03d06f146a627b860a8fdf20443f7477f90ae1dfa8d3c19d03a9469610e8182a347069c88951a180ca01c41e4519f80e2151c1d7519d844619e433982a0a1a30694868519b84220cb40c681c28e7f1e8c39f51998cf20c828cbc353028e0b5a42ac85710a933de8cb8cf7037a06fc6664cf799ee06e4670519799e233540dd8d4ca32b1b2c36886a8a327066c06381d4a32318ac1cf8498a31f0f241e6841b075d463610e918b8dde1352191c3510645462610e84d48ecf15cc04c84e904aa20742a2c7950ecd15062a285410db91c262b98708a30f14b402a855700fe209c388c80f0e21461606b827e8bb314cc2ec82c109d208c4383881c864b0d44192518386a219e41925181833a076a8bfc6e10bee1a5a8bcd17922f9418e2b9857720c545f604c825688430f341e48421075d45ee8bd816302ba36628bdcddb02b636928bcd1030e2945de36886c90cbd45d63718696a2e7052424b50f386c615dc879916c86eb00e41ba517183ee07fc0be516f86a217942f48320a2db028c12b51698bce11c28a0c5110ae60d7c04c803922811eb640787aca2cb07dc0ff81828e57203c39551638a421a9c305468589da13bc342515d8b660d3c06b827c9077218c432883aa2b31b941ac46b1819a031c35880690051455e1af83758a220dd28aac50f22c9452e881874aa28b313437686dc8cab058c0ae8e548c9b193432a86dca287145c289907c830b)) (q (ReplayFast.packedGroup 6 0x15f41f753d98b120fc29ebc50726ea4f569078224a7a7039c06253d1a2564efa9e7c09b017d4f361b280fb012e1bca9e5c571279317142cb53c7862a0a7a9e2c68d097d4efe04d93bea78714b49e0c05507254efe2b883d6a6df14b49b753bd8a5e4a129ddc52d0aad4ee63ac86f69a2f0aa415a8d291aa60a7c18183152296345a9dbc2cb0539452e2b98225229645f29dac0b3016a0c929d9c4ed09d6106c1d593b180360fba9d7c0370062335a9d6c259034a0c7a9d5c519259d4ea628c803f04494e9e3ac874c97df0aa45f753a58dd20d649d1d3990c814e868ea87030f2d49061089240a73f03f42ef8450a73b4cc440c539b82ba01fa9ccc7a110b54e5e374864110b61e841ae53958dd20d729c9c3b70ad531f6874822e97e70a045f985190a2e31f29c8c4f709de15aa990c04126414e3e265844ea71b146c2b5538b86a20d4c97b53898ae6166c19a916ca70f0d441a99272a70b005400e8090a707005401080ce97e74b3c140835106a649cc63e82b917e54c961ff9324a70315cc428537f8136129c1ec537d8e0a165a9b7c05526dd4dee2e2857126f3165c9bbd34910694dd629693738b8a15529b8c63d0aad4dbe20a8392a6db00c4112536b8a5a15528fcc5070a5a17142aa91f90b2d4da687f83d6a6cf1d9438d92f4a6cb0c1460b536395fa0bb459c513780660de489b807c8e831ee43a05361a2121e941bc47458aee1d148b6535f89ea16b29aed0fb0aa5446609c929d2232059a9adc57d12a94d6602a807ea6af13ec30552ef82aa4bba9aac05502b601fa9a9c29b053213dc9a8c01d046d31f61a8835318fa4bdc615534f813202fa9a6d0fb0aa94d2e27a8236a6931d5411253478b1202d413045d58baa495e92b8556a68b483c2aa53438ae61d1a9a0c57707ad4cfe51d9339a6722c4a99ec4f507dd4cee2538a92a6730ba41768b448d9f1b3c99bc1fd09a94cd61ca84e3089d4cce38087b6a663133406d81f4a65f1ecc37b532d92fe0bac4c1532b80fe4ca6330874d04494c9e2a38071046d4c962be87eaa647147c1de870ca643024498fc01b019d4c763a587530e9e442c38d914d07ae02fc21a8596a63748fc0e1531982c601fa98bc09b0ea61c6c061531588361672989c52d071d4c4603383aca61f028c2bb83d8a61b026c061530b821a17bc15053098afa16b2983c3c1260b01141c45303a29a166a980d2f1017d4bfe2038388a5fb1a1c2d652fb96a20bb458152f98ee6207297bc5e905354bd604c80c2a5e715cc8be52f18e321d3a977c63106014bb629692eb80aa0e521b9c03f06e54ba62ef80fd089d4b9e36786d90cbd4b9641b8750a5c7030c34392e1835a0d1a96fc5b30b914aa624d92a8a5bb0ce442052db869619ac40a52d986660ce458d52d7865e050430d828305c60b1c42092d58ef61e5a969c6eb23c7085c8f152d18f422072967c03f22920dc290ac5ed24294b3672d82b91ff54b2e292911aa5931354963c6cb09314b160fd842ca587152c92f83c8a58315fc2d6521781b6485a95fc14902f94af60d4868309714aee37686050cb54ae6378865aa56f1bc48d75243843a490a95ad1b306b94ace0c6866b061d460e1a19182a5631bbc2d583430d594abe31682dea55b1bc426a52ab8c36050416452a982721844243481b8f12206a39dc83f0e754a9e1768137254b184c16452a3a546404c31c90c2a54718d431e9016a54341546f581bb1ced4a7e0de81bf1b494a763088640a53711542494b11826e04e45885299842a0ce437282ef06b14a5e1a8819d04114a560ce8324a52727345ba843516c948d68679234a4d705049355291a4e643323b5c2e3136d0c4e8ae876b06254a3e10b915d0dd61da43cb835ca45f205491747818282186c0fa8781058d4a36091812b005148ce91980eca517115424b52898e5e059293ed27d03460a62943c5210c154a160298230a4fb077c93e829aa507014c43b5281823208340e1527f8cd21a6293ec5ed097149ee0218090a4f303341a09180a4ef1104269475785061d5a93ac283061d49be0a0926ea4e7041414c527182a61262937c4cb0696186c141926d858e1e0c40e526b8c360b1a43dc87b0306060409590e090f7021404590e110f549a60489267803a04ba932c7270fa5498e0a0861b10e9498639e81c2a4bf01d4077513fa27e03ba92ec6c90d9a12ec100842ca4b71cfc0e2476b8f121daa92cc14910e5495e87d87488f8b106420b852d0f8a0f6292ac191061d47ae08b91eaa4a7086c26951f1a3e20d72928c04310f200a2927c72f0f360d72926c3dd09a613440fb86c9097511fe3ca818f0cd207d423f84aea4970e742155249828e05fa923c46d0d5d49160cf81daa4871bbc26b523b84b248ea920c35b038a48fe39e879e8963213c258523d8dde13428fad1f506f148ee1498028a40b063490252398332066c0145205866a481291bc13702d548d6169829ca4671c8439a52318ffe1f2a917c8390b9148b610c812902fd48ae36582dca453066409281d8a44f11b4207522587161062911c24f04ed488636586d10d59487e2cd921d8e3a20d290dc26104ed486631386dca42f16dc20b52158bd61b72909c5b704f948462ab920fa1f61d323e2c7c50e8148363408324a3ab0cec8ea520b81ae03b2904c679240f1bbc35652058cd60c42901c35b0d32) (q (ReplayFast.packedGroup 6 0x702538c337065629c2537c337065629baaa5c3370672298236dc6db0da61b34a9e55498b020fbaaa3c0a7014a0822aa2c01100260382aa1c10b062e0a62aa0c06b075554fe141926aaa7b150411b553b88e211e42f3860aaa730db41b3846eaa6f18dc85b55358442088c49986fb122554ce0c781f48e7f19a425e818f0e7d54c60fc82daaa5f1fbc3cf552d897a2d02a5ec1370c2652f2a95c7d10f3d54a600f83aaaa4f084419b8358aa4b13dc27d85bc8e7f070c39f917eaa47182c8665521888a1fb495453a385ea4a642fb93a2aa3f115c24b551d8c224b6aa8dc1ff2225546624984670791545e1bd8478aa2b011c0975513843e088c16c46f580621bd4a2955118732540aa34c5bb28d1543ea848502aa1b116c86f514f842a046419b914eaa17115c0a8c497092605441d5550986da0da4249550784460db42f78502aa0b15a432f405180a201f2323c45722e5190e32386b50c85540e22b8492aa03115c89054ff81c20822a7ec669031e1a5c39f81c2a3e704e48f9430d8cd60c32a7dc77f058d5016a0280c2a9f3184c96d481b8992206aa7bc021003a0382a7ac15305bd53ce36686d70cad206e1a6881a82cf04640b354f180ce10aaa77d4b127dd34961558d24a9db07dc25c54eb85ea0ba458c54e988821342a73c44123a553960ff82dea9c704dca4346f78cc21bdaa70c6110911537e3bf82c8a9bb1a4c34790108d131a2440a45d18ba21d1aa6dc535072d5366018945300aa1bd2a6bc15305b931f663e874aa9ab17743a353ef8a6a4fbaa69c1f9093153460fc84d69d7b38b41548ebc9f433a6c1548fa0a97f042ca5f54cf84220cec42054cd8ffe1e62a65c037228e4d3a060c037228e030267fc2a919fd532608c8164a7db4fb467e82a91a5105b60b68cf8a25344a41ec54c7807608920b6c2a91a4905a60b681e302d153165128b2f05ea2d6aa61c2e71365530650f82f316a147ce10a91f2a54f219416f4731808a024237dc1a9064d03de3748215254d02862fb86e101b21334109864110b2214c39887d103ea4b6c40a816702d6105c07b80a10cd2046408d8077032f065c37d54bf862e0a7aa5ec72f0efe2154a438167055a1902a5dc70b00f952e637085f70c8152de309813710e952d608c9118a96719a440a47618ec208baa58c75b0f721bf2a51c49b23ad4b5600994a2a54f4a9c96a8358a95f44241ca54ad887e135aa55c16703d20702336c66d07b152a6882812ea26f18dc85e40c580a644da060c0c5000603021ddc3bb00ce4f92a53c855107952963bd949ca947006c04854a182120a72a4fc0670755527642986408333066408746b1843e1ac242fc35f10bd4ca601893288e8b0d8c3a25119893644623c0c4cb0f01215e2888856a8ef085ca3b547d806e4f5aa22c099284d4f4e2879444a6e7141c9b953c9805a4f4a91ac507279101b60369234a3bf1bac8ef51e7842e479a29bc53728f9526e01b8224a357142c8d5549980720de29bac50726e94f2e28393caa6630d3c998520b842e482aa3cc14f28f14fce0a393f2a75f00fc9d752b3866a4aca958c6792561475610891d4a48b086c9225497843a447a1bac35f06e9493621e924ca92b5254a4b8923065a237aa4bc32f0676232aa4ac91312720cd44665493833a0c9aa48c50b1041523e2b98254a91b14541bc52718c5e49c2a45c5370a721b72983c51f260d522628f911aa90f184c163548588aa437aa41c06f075152060ff81f903ad51fe2c083f2a8fb15e428d8502a8f701ac104547984660b72a3bc355225a212aa3ad4751f5a0ae4726547585560aa47535329a65201eaa39d215053d51c610a8166a8df084410b821512f551b640387e4a8d70a0c15d54698b72140aa33c0d9086a16c420c54658d9a1b4c35454638dda195aa30c37b16d1517e23e92e8a8bb179c232545b8bd2182a9f4c4a727d24dfaa2cca8f06f62a0aa2bc00106f151563dc8752a6ab00bc9aa545380624f72a28c03126934d24414544f811e060aa26c03100a64caaa25c2cb05354bfe291804925fd51262839342a88f0a74193514f82ce453c1ac54458d1a17f2a21c2dd24e551062b991f8a87f0084097543d80a61be2a1dc573287300dc286937727914d262869348a68b4d141125437820a04baa1ac415284550ce2978053045d50c62858378a85f00dc9ee5265a4ca105aa16c34103b54526285803922920de2a15c5e92853041414f5427837e030a8a4c0370a1a4522a12c0410121508e02f853507251bfe38086fea8431bec3e093be80b30164379541f8f7a455aa0ec571094e0f4aa0dc3bf2609506605a858907e5505e2f4829ea82b480434a52cf8a264b3aa09c2df0601484e06d9212a8230b7414d540f893e50363fa87a6a8171c6438754098dd616c410b8435280f50041ae54058e321bea40dc67110361d5aa01c6eb06ad50068c2879ca7ff480434b53fd906e209289ec36d22794fee2be83eaa7f3019c1d453f78dde46ba9fac68303520c92901c6e50cd2480a8e5c07123954fce17c82dca7e3111423953ef80be08ba3c4c789061d4fb615582b919d94fae3a58224a7d3139c228464d8b5a13d42bd85790c9a4e329f3c5130449451e38d9146a63b026c2b8931ca7cb14ec1d553e381f206ec25392f508a21f8438a53e1a666112a9efc63509394f762868224a7b7) (ReplayFast.packedGroup 6 0x148c97f838917ca0fec6628c9d0376026c26083d52c5b442c4024453a75631fcb1d8cc92c5a327422987d5099a10e4b1e963f2c87332c073964184e62f92b1fd3ab18fe32fcb168c9d099a13242b883d30f861c0422988050fe6012c2658469093e33146598155098211340d680f3025d58ee9d58c7f2c5a327422987f30faa1d2c26684cb197e127421b854f0b8a332c139949b17c9114e26684c90996442c3f083d307aa139c006845308d232cab18c107005158be88492ecac5b58c466593ab18fe10cc234962d257a58bc2e28cc90a3e58e41bd963aac7b09245e2563b899a132426584d109a61b2c36686f103f207ec2b584970a7610bc5cb5639899a13242658b7d170a1c3426983992c6f07e424a562fa75631fc234962d257a13245c693ab18fe11a4b1692bd09920dec5b7562da75631fc2348cb32c62332cb1783fd17ca58b42668439086e039c2e29629178958b63ea87e12c5958be9d58c7f1996012cb1783890a3e3324b1ac5c516b158be9d58c7f08d2332cb1a87e32c5d58d69d58c7f099a132c3d987d7086e1714664930707662f14646963380aa0e42b18ccc5275631fc1b384c90996148c2be83fb08d232cc97e844b273e173461d82230a0658c495e962eac63132426583eb170a0e8c3158492ac5f58b465952fd89921f9440392fd097d58b626484cb089a112c9cf80f30b9a0a7c61d562ba2121e944105627899a589ab14c2491991589e1b995ff0871589605580ceac4709cc665562180a601fab0fd103013e095c0c886f2ac3b148c2008388ac3718f42ad56198ae20f62b0bc02d00f958563dd96138eaa514ab08d0e92509583e37891888b2b1a3c2878594a7b302d49ec560780e2581a962d2c509a5583610e84d2ac171b34217560983f610ba865d0cb046d4cee0dd933aac0f151c1d55605a42a0a6ab01c523071101ee08a807aac0308341078986abff1f643d455fd8bca178c36e55fb8cf20c9a89ac0db226957e6310861f0a05536e2d094daabef16c421a85c8abdb085caf646458c22126c32255f585fa4762af9c6230cad57c631195ef873221cc102842eabdb4ad407754e18272126ca70456387320f2a2aec55d0ac557ae1f38430abd3092424245638ac63132af3c6ed0d5144ee89d8f6e8107188c24c40818106000404055e58de210fc26855e38a861b72aecd48b0ad54b6696c95d8abc345c40eb55df8b6216cc56655dd842e56e2a2ec47928ba11c2ae9c0cd043604a40eb94812ba645c2aedc21706b54bc69f392f125e9576659d832b16554be6266834f0b6e4be413f55d7a56a03b2aeac53b0ad554a627c9528aba709140bf55d182520762ae7c43525a557361a2877d8b561aba0f1c1e303c21df2ac0c79b0f2e1dfc3c39581058d572e11c82deab931814a314771a426485c3e88770ab8f087437884d6a3b71bac8ed8356ab8b07fc10280b6ab87148c20085ac80db042403649978426265aa8fc6272a3d538e17694e2aa07189ca8151ed8b6e47b2ac8c0332919543633d950c8c8f189c32354d78c5e535a68bc0371a2d4b0e2e292c288ff132423f5265899a4992326c51b0c991086ac88420ab8307fc25c55bf900e1ea2adec6e7223156ee10895b7ab6e567a79ac5710ae63cd2adcd1b92b6f4564acd534181464d02adad1a327b556ce02f8876ab63143486153298a1a144c28c90789897014c99441ab804a088c8cc81aa941b0bac5064425884a312aad7ce7f02b63f2aad6c05500a636c2ad5c03b19e556a628b94caa43f15cc04c921f017d500637594012375569e1768b00ab4b085417a959eaaaf1b5c29f81512aad568e10a821113d5568628694caab3f1bac1ae559d85d60bd4505559b8dd61722accc83f0b8d565e0ae8e52ab2b1bac2e39593a2b246e2ac8c36906ce0f22ac7c10d08e95636334818f097a12baa56c21d2959562e290945aab131ddca35550f8c8e543aac3c1ff040a02dc87055858b0210741f5477d8efa521a3c1c34b0c260b9c141881d0f061e44ac1d4872b0307a4187557f86662c72050c2f30936184409c80a0a51301d4944514f80be08c23c4c49b229d1df63c4877caafb07e426a4a7f86620ccc53f473f867a1cfaa96d52d168d4b762fb86e1042e0bc496e93992539265e10a820d132d55ee7fb86351ff555e67f9909f0c6e426aabbc5790b5955d672982a91ec9536e2d38502a9a70bcc50b54c3a986270c1798982a9870bbc178899095530b8c554476b8ed6530c4e1476b85e21daa996d4d309ad26de02f94da936726dc99682f505da26ca4dbc9c313220ba44db54ab841a0464a5555118dae5444a345573820e11baab8c865285611c2ab7c39d00e54c7e008931eaadb07e416e4e8f9ae63a3c7f953e7806e4f9aab5c325053d2c8e1988b22aad30cc458d4fa79d420aa47d3556784b202daab2c6e906b1558e09b82c4aac30cbc535555f8a7e0eba590d0e9277929ee2f4829c94df29bc590833114f53696016802f1b4953ae50882eb143d4beea7592fa9dff01540298efeaabb2cdc5ba82f51459556e89e8472aa3b132ca8e5075a0ea0aac7c555598b060982747c15b1d1d555e29f83a6aaab007c00d80110466438c039554d82325532539c32b066e0ce453955538a5e3bfa8a7c139229d55461788b0caa9f1ba43758b748843108429f83c8aa9b084419b9527247e)))) (q (q (ReplayFast.packedGroup 6 0x140c33d87b1096a040c05980288fbb58e44aa84b5096e1b440ff84968e5b114c3f496590fe64424989863506ce152c1be843308d21cb43ee8bd28e5b0d9c024911b07965444992845d08b61154b1c839d28d21cb40145639899a132c5cd96138de21342992c4cd09924c9426886cd0de24b145d05511899a132497e839908aa257297ec4cd0996256caf2896a8fd30d9c2a5837d08a610cc5ee8bbd22360f2c3f484690fb91fa6655965b2c261fa221cd11722aa10e41b3837d260a0ed497e9510ac1344243f093132cb6320aa88c37d099a1324265843308e658e44a88b7d170a5444b0484d2ac731334265845b08aa253c5bd84d328d2582297ec37d260a0ed4229843308d25994b1c966b25fa596c6418cab2a834c4c38996588873445c8aa837d08a61334219954108d25994b1c966b25fa596c5dd8cab01ce596421c87d98fb21fdab35c57b0afa12d2b32ccb7195a5964b30d6432cb5550688b91552a820d9c1be84330fbb133426484cb08e61f74b30894f16f62e14268839b08b64974b31c57d0a05598626684c9073258b622a8b7c8fbb132426587dcaa83152c1be84c9099610cc1e5870d0fba11ca8aaccbd08a6132c31a849d222e1fcc3f0965b196211a4b325117ace6445c22991278a1259aa88bc4530a12598264cc67718431bbc355480d87b6099c5e447d58072589c3de837887b7133426480a30aee0f6a2cacc912c761f0cb318cac8a0b58ecb1693c4884f598c65b437da24e1414229880d084e1f542ca837c96ff012406745958b8a59bca29874f0e9a453487d855509c209bc2ca8c6286fb449c229880d1842203422991270faa1714213843306fa2dfa61ac6f12be50df626684c906fa0ff45b18b6f24ba13425bfc80d08a618d489387d50b8a147c26684cb08662d645c38b7f172253ccaf84c21884e1f542198c212626442440f9374984301245de8c851757019c1da8827ac1a02423edc7f910491f5629184ef0a0a32f431a96590ff2209415c8c0505560acc2ab8c3518aa14bc58282cb1825154626484c0884f148c28284270aa217145f181ad1986526c2648753101613022a8c427035a148c28284cd099210dc3ed88090aa213046614427884e148c5f184c909960dfc1c187d50fc2596c5ec87dd96aa11545ab47d58b8a13343ea8436884f148c2828551099a0acc62a84270faa10e407382451785109e29182b318aa0adc6338bab09de13ac884910b2626589c6458c9b05720aac6028c3500960414a5f911706fe109caa04551899a171421b87d70fba20b441385970b3213842fb8550901b449c291851f08a6331c64c8be107062034660946d195e11a41bf8c0303762a02406ccc7198206b401b84c90d1a1314406871d25ea0adc610826318c93266893851f0a46331c282845322aa0ff46608c990d1a58ecb3ad10b105644528aad1270a3e148c663850508a645540d68cc109921a342628809106209942cd85731841455689380490a3e148c6638453099a13240678093015632642b883db221620ac8aa826f18c959b615b8c5aacb3132c9ef5127a24e114c63a967518ee59e45e8851b18f61334b2c966d087159660739658acf3449c2298c752cea31dc28d8c7b0d1a14141328c190ae6166c419880b278959de2b991c2aceb449cb39c45318ea1324265966f18f631cc31a849d0fee201c25f86912ce309c462d566f899a171421b966d8fb6598e40493c4a24f114c28291272cc659aea06966d06e157feaff966aacdb1e9c3eb8cbd2cd713342e2843690bf4c4c884885eacd309cc5ee56638a0a5986a068c61856e09c463056478f6a44243e087a507aa000c1bc540d899618d41b8940d0939589e26684c92c8d449e22991272cc2146cb139662accf099461156638a0a20845e1965d807e455ab13c7ab1012589c5e193c5177d589e3d588090a0a589c9e2965d01ce0adc5ef826f18c5589e2648cc32c4e12fc073869117c609bc63356618a0a2f0466088212cba1eac073880917c24f141398cc6a24f114c893858d0492149a893c505007e597c1b987a50f5e442c3aa91092cc2146c6589663224e599615c8c04a24f13cc27884cd0992010c083802901260f5464d80ab224e2f8ab31c4cd0996013c0338391191559866608cb906e61eac40487f90992132c24e85f7097d597e1bc91012cb5597626684392bff57fc1b8562580825892b2dc5d30992132c225565984922ecaa36c4c90996174c9e2946d08954f1626493c4acaf02ac01456558ba6132426593e70e961f8422556538992132c2e991572202112ab28d1090721593e380963cac9b132c0ae849f2c7a590e3f087f298af4cccb1e47138ff21eda229c71318ae114c1588c088e5b0294055842c8e271c4c396563b899a13242b883d28fbf057424f472d848e33243968bc5099a10dc21c85c52c851c4e389823918291c4e3ef871308a630243968bc5005e014c03f815d197d1cb6b27964d0faa44243ee88270fae20b49d58c7f008a114c6049313191a0ed4b1d8ccb0b8a141c2aa8045076a58ec66585070e594c4e26684cb26255936b26964f84963322b26c4cd086e4eac63f804508a6302426585c5199658ec1da8c8d0a5a0e3c3dd87550a1a531ab25c26f18d159263fc849eac8f026c1ea5645a1ee58f2b1fc751044958f626484cb01f21132b1dc4cd0992) (ReplayFast.packedGroup 6 0x894295874b09c2440c12a477b8a1a514c90793ba8a5731f411241e385ce0a0c309866b0dc217dc3bd877510a62184a35863f0d2a141c0f1878b061e07b43c185bf0a5600ec9a241e38bee19ac370828305ce1dec43086950c26214c31f877528d60444ac081e310821c7c3bf94e3290e07bc09881f10f0616fc50f821d2c1a05f4219807501de27025a4c21d02fd078e173828303c51dee3bd87872b052a6eac4878a8b8f1a5435e85c6947f067c10d81d892b7035c91944638c0e180428144538a760e9a1bec37d0866118c22986bf89a607dc233925a88c7118c229c4cd08a613242198b4b06fa17cc35f81e70d72583492984d114822a7437886ef17422e7c5d28ba288c710cc231964703ee087451f925a88c710cc269843303ee496c265843324a6114c2668a9b08c60df44ad851d0866114c266925315060f141e680670a4213cc27884d10d922a3c25d91270821256e219925308a61334265895b09a649840fc821d147e2a6c8c88a82947f1154219923d08a60df42f986bf099a079c35c84cb16922e7451f833b2c720bd45a78b9892b710cc1be895b0bca179ca7684d292b710cc22984cd09964984944845512b54a2621984cb099a114c930836d09a607dc628850308aa12ec1f18b7aa4c3134c0fb925b89721b2426841a788aa570494541a3834e068a893c0412cad318610c817c985f56fc2604ba98d0652125d3c455096d291692d869692cf1a8cb04445392ce49348fd86ef0996114c5228b87167e2e2c1be85f30d7e079c35c84cb086658349298a3515222e9617a833b169f4984a0a9564948b114c4b3924d23f61bc42658b8888a7259c22991fa92cf47ec2648433174e259c52284332c1a57fa522d60d080e28ac17a8b3492cf13242658ba916d22e9c26584c917522e945a7926106fa10cc4b385250a42147462a82450799259e26584c912ca259c8fd8a450d9a10cc9929277224e31849624ba9a3f60df426481ed0d7210cc2038b35175230bc5ab526186fa17cc36181e70d721714a304c2f8a421494929960d08222a1c51580b92a992ea621991fb080e13244a086cb2a1229143668ba9258a134c1ef81fb185e140a5d4d1fb099210cc2038b56974f47ec5d484c909961bc45d34ba9a3f6132421986f1080e2dc2522d1fb0dde1bc4b2f843324c2583426584c9174e2d3c5d4837d0be61b0c35c8a452bfe598c944854b0c7e216c3d09298a513132c2648ba903ce07c4219932524a60dec54f9299079a0464944879aacc7132c2648b68a4c347ec1be85e70d9610cc930565f86fa179c8fd86c9097207dcb23c43309a5582629085ac87cb314428183e5097557fe26484cb169e0bd452255ef87ba1022a9cc1a90d060c8aa88c86d0f420d6a439c62310e551861ae925da73218fa617c5bb074610ba5cdd0f72c4d0dae1b585212cc50df621984d106fa30bc229c4330d96455494544078d9a1b2caf7437d985e1334265837d23f61bc45cd924d17110df6219840708a61b1426681ed03ce1ae4265837d169248f4b069253173a28fc54d82f517320cec1ac879f16be2decaca873d06f61a340e1811108f10df6a308c2f06fa132c219924d2a721344269925d03ee07ec1f287b1085e253c281839b16a95186219940d8d9a13420d1c1a300511186230862702a1445e37891fa985f132c2649117185e4c94a30846ea64b132c2648b84a22f10cc617911724c3125c8aac1f909a5445e2199154985f13242658433222e30bc91e8ba8985f10cc26584c9222e2d3c20384530d8a079c5d29253153e0cec617868d2b2930be26591170992114c21984d10de22e9c2038cb7198218e46175117a22e10cc9928399099a1324930923d1745498626691170866114c203932507321324269821d1482494c54e8b4b0d8a07b40f3833b16fa53a41bd86f108f22e845cf811105ea5594aca879f0d1a4982992c4cd09924bf426b92770d961b3424c8205085e2df297ec1f90932455636584d0a24f133426484cb03f207ec8c88b97073616ec217511786fa10cc893911709a2134c36586cd03f20db426684c909962da45b0894108ae126421683a318c1449e21981fb09a5445e2648b5698c30f7c2814c518cf619fc2814c2f848e3142406c51529311fa699983908fb31454b2f44398eaa4f9a203c453080e171426684cb08725994a368cab0c6a10dc3ec849c8873101c2e2843908a618d428496590ff220942ad443988722ffc15c84528873114c203843908d231ca21cc5092bfd101e22984070872449c63d472d899a1324b23443984e6114c630840708a61424a06965917a231d43fb88070aa206fcb3844078872114c264872d0fd2101c1fd8bdd196e3254b1387c30e022024260965b037632ac2348bfe8fd332f4396c4390e5a114cb2c87f30fee442c3f088072cb632c43ee8be307fa326c1ed96668fbb13246618469098206ec602472d88a6132420383fb2cb21fcc3fb910b0fc2201cb2d872d2c4e325c64884c108d206ec5fc472d901a2f5221cd11722aa10e4b3484530e5a0df498283b5008a0d9c26684c9086618d4b2c87f322125824989846917a62fdc1568c2f044604342f787dd2c5a58e23eed469085210bc05580df00511cb61b3837d08a610cc3f486352cb21fcc3f0965b0e5a11cc5ec960900961c34992966b0fba0e741cc839b25fa)) (q (ReplayFast.packedGroup 6 0x231c10887610f3e1e5c3ce873d0f0e20fc25788f32d7a238c1a392b3112e04441569532895f239410887610f32211c3cf87950e7a1e6c3bf8eab0676087c0c784bd0cd221fc8bf923f038612bc47c88af055a1114878966711c249ac47848ef897a5ab244bc8e506760844375818d2336070425e80b911d623cc63c924d0b1a23bcafb88969d57239410f82ef05e20b8c45788f921e22382473c21b11d649dc473422d845a3aaa7a2c86d0f424752755c8fd0be62394280822309e6087c30583390de24adc46382110ec21e5c3cc8787108e21fc47996bd11c61354959828303f259cc470487f897a5aaa420c2fb2d511d8647283390446087c420929905c20b8c457919711c10956111822106820272116d46b01a61a9426a40eb85fe15a412640d384aa23d444b88c711d62394afd86eb2bb61e7c391873d044608848cc88e3031a0844343887f0b5631e405c81c1023222bc75592d301d6034c06a8031045a1d82755c433248508b601782230442034c06a822d05523ca2116c573045a20ac146c513173909561a288eb0b56033463c422d8446087c110910321d21bcc12a8eab1e520a341164761843e088477387611e8957ee472822304420ca48cc832b11c551ae111822103ee57ec47181f90be6239447a86eb043e087410d88af118e0cb4ae7879b0eee0464177946b11c253d416b82fb11e21e2447c56d184460aac7205365a6ca0b1aa99c2232a655af60d496bcad9f1ba4af6469d8436075a34dc69d0d661a6a859c46d08d242cab66c0190c0a1b442ae9462ad9716c4a0356c99ee63ddc31a8f6ead8f02ac8f256c58a5e14342ab53ff8dca4ffc1ab56c386722a62b60c263064d56ce29a95b2ad7f379482081bb1cdd5af611182210d060c9ab5dc211041e22724a7c025002e24b44a7891712b24b5c48256b9a8de0d52a03c6eb280d5ade2d996b6aa0b1bc4a8256b7844e09fa9d0c349031e4e82b53c62505b9199e33386650e915a5636886aa89ff133427f46f78dee01faa7dc2152b3d4e7613981dc89ff16dc9ce44f18d9613521b6c6870c150d9ea7d878a803300641b6836708de13fc27896a6a90f16c4a43401980324adc9fb9694a4830cec92056b583fe05fab21d643089d5ace17f8bcead631b94af656af8dd6172a91fc33b250248fc94c531ba636576a23fc34908fe1e7c8ea56ad8422063c0e156ab8cd21b9434b56a98c4a0b623dec7bd277d02760ce831e80b3027402c56a7a31a583c30556a5a56e182a838d3ab20e14de6018851326f15a8e11b824cad431444410569f8da21b2432d569da7563f2a8a7c535229d5a6e05c80ecad3310ccb0655f5abea54cab4bc5712b651d0e09b834d0e864a02b4ac4ff09e20d9c1b6860b08dd009e373929c8033009c1b3801906da04bc23852318d9212d2408d1cd24622042b49c14909295a460ff81f903b15a3ea0b88650216444a924c2fd24915a3610c9296ad173fec1579046ad13106c9ed51a78682469aaa2c4232a89559e0d29566ac630fd4b1845798af215ec36e568785660abc82956858b52168c281535789da4d5a086c10d224159f637891d294232844172967caccb0534b325683815a02bc2c556818dae1b3432f43e981ba0fa289bd137217159fe3658496acfb0b8c50f4b25867a2c92b3dc6c90649284650882ef160559e60e99514ace7189416f436986d20e7ca808502acdf179c1b543e987d210b2b34c8652271599e0a496658c46125aa7ac62f29e94d9e9b392f2acc7096c3408326a6e314bc9b8565f82c64d6298cc05326314f869f092ecacaf151c11c9139046d592620d9606ac8f59243db5639894a4f62b18d3b308360e240088013267a0eaa3f4c05508fa1fa422655ff88264f0aafac2ab056e0ae47215533aa660aa415a8f84aa6739ec1538e50882f03641088349099a567ca04879f2a66105aa27c21d028e0be4a2750f18c4a57d220bc79d107e1e7c3e887230dd6085cafb85b101b2141c20b80ed0ae202ec2cd90f12c3146ce8d980eaab9f0cb48dd50ef8b3643bc8b6523785d248da8b4d1690c1557062cd8439106929a65398a7f14d1509e04d9426ab13146c2d65583acee08928fbc79f0fa210d42d880d923ee036421a879f0f3a1c8c41f80ed2bee02e42c6840caa9b0a0c7b2461d801e1872a84c4ef0b59521e21a95b8892312441d75461a5f6292a0f2c519293103c6021963081d703ac0f280f0a82b0d3409b8726a77307f4103817ca4831b940c784bd24814df606c95cea27f036489f9466a6cb1aec18741e38666078a944c6250cbd24b64968929005122f645e88b90051498617882ef1475493e10a924ea4b715f41f8520f94320b9457f4c7d8abe15942814c79844209da62cc5190a1a3f3a27ec4fd09e616b260bc4eb07592fce27a84ed0ad52f3e0478180845f4ee41174ba597e62e941538c58974b2e94131826f04e2305c5e78c7918574bcc881874b27cd2e965f98351174a2f3c1538c5904c609c460b8c790a264f9c3a9874f0e36453461583470d0e2e72615c263182e00dc0d692f4974b09941378ba497e72fcc6154ba5a6ca31621ddc41b07752e8e289937d27cd2e862978554973b15cc2cd4b9981321bca5bfc105035a04ba5a7c41508fa2d7a4e0c47d25d911462e9845090a7148c984478387fa2dfa3b0c78309b613643b082548f07) (q (ReplayFast.packedGroup 6 0x370c2d9887381a6035c170835d0f3e0d3c479919b06fa10d417d81f51162240c4838131027221cc4844dc39182370c486519b81a6035c3cb879f069e088c10f88f306fa10d440a81f50c1a04c416f890f1206241c308856312113ca60698223043e22a444c85b329ea23f442088a51136547445548f583c21b9409f82e106ba0cbc3cf8247048a23d48cd889110fa1e5c3c3879f0e7a078409f8247048a0ce4794889b2d7a09544538895247f12f4940519b86ba1e5c069834f1e8a23cc1be949310293d1606980d706ba1e7c1a788c1026e07d499884cb12be25a42b1894291eb034c1a786c50b6622a446080d7026e07d2197c7970f0e078409f8247048a034c1118221030e0c7c47a85b3123e22a444688c1065e370c794890c9b87088c10f94f5108225a44ba849b25b923d61118221030e0c7c0f681eb0f32211c3cb876903c21b9409f8247048a034c1a7827f04fa20542998dc311ea186c308833911fe0c1c68d9285274e3d1247fc8ff108224827a2c6e50062089419c85130bf61a5247ac7970ed207ac069827d044608840c3831f114a246c4b488f511e5370e3cb82230442061c18f8787043e53d47a2887d1136370c44c4f458446087ca7a87970442061c18f87871852243448f888d1b870cbc7944c298f2e1da40f580d304fa088c1108187063e23cc21a88f5122a158c48c48f5865e0c1c68d8f8101ce17146e182731f0523ce3ce883f0f3e1c8c06982212b3623d490541e1844608840f08187063e244c0c68195119a24cc479924483c304fc0f089350dc6034c2d9889d01ae0afc1a78223043e30a448094f510820be44988937116a132c308813910e930a609f81e1126a034c44e80d7048e091411182211e8a233419e8c2912265af419089330d92132425e8743231222d2614c2bf1106034c1a7822303c60a0c794893718521e3c17f81f5026e22d27a2c6e3057e220c069822304420954479891304ee0ccc141858d1e52346c6e1878d01ce20fc96f41e1913a5aec10988cd116a095417c82ff122624040f18936827f034c1a78223043e548caa6813f113a24d449880d70b661b8c866919b09965aa4480861b0282078415f88752d7654ca15fc6630cd219aca9a41e18dc6034c2d982230442061c18f89130cd6063493788cd05ca23cc8e088b4827f553419c86e52a46088c10f90cd233617ccb54949503c204fc171923f06ae1e7c3cb82bf2b9a084410b821503fe080444a889b2d1a224209fc6e501a60d3c44c8881121a242406b82172bb616cc3cf87970f3207d43b48847027e457442595d11e8a095447f55d18f0e16cc335830f25b6094c34a85910bb1078610f822323365aa4a4a90cd0be6553419c86e52a46007c011822103c2061c1ad831f0f2e1e6442395cd11fe19ac0c686951192163413b80cd129d57361118221063e433437280d3069e087c171923f1eca3b14798957504f60b0423588150cc619a425c891caa9b548c069834f0446087c110893912ee22b44b6919b01ae085c26596a912220b8c0a0959f0f361e7c3bf81f52a7e061c18f8922aa47088c10f822129ea548ca4a95cd030e0c7caa6891112460cac91f554d8446088410f94f52a465254ae68187063e078406986e506720d6c3cb87692336553444c88ff121a457418381951eca242c17784552cce22c2aa6c223219a1b94069834f004a087c110801705c63d947628f312aea09ec160846b102a599caa6812ea92b088ca4a833918520a8c61f54958992088c4888973219a0b8c45796bd292a30faae6d5230446087ca7a80d3069e0884ae68977115a24442d986eb042e0b8cacf879f0f2e524c15f88150656198c1908922ab9b548c111821f29ea034c1a783392b9a08448ea879f0f32211c866919b0be6188c43f82bf1132242c06b928b026207d215fc0d3069e088c10f822105c63d947628f31057e09e40fa55cdaa460ce411190cd2a46088c10f94f501a60d3c4578895119251ac06b821705c61e7c0fa8f65057e3b12aa6c6630cd219aca42891caa47088c49c90cd2336188ca919533915e2332a91c223043e53d44808025002e06b419e9523029222d409782e52ae9548e19e8223219a4a2c24b893308d612f4aba8f7f054a39d2a72c79701a60d3c2d986eb102a524c30d88a4a9271e5c3b4879f069e035c10b884b290f0b0c0fa546b8dca576c8ea88949e8b2444a358f45119151ae46488ff10fe5af448548f3819a24a2188c30f11e60c422b1c43f0ac53ca60698223043e08841418f291d663e041878d1b04a608a4a2980312c3e1d2a91fc2e32a99466e280822309e6548a420c223043e210262fc37d18bd3aae3e0934098f30864ae848fd8446087c1108321063e1b44a7248f98b1a09da47ac58d017209da479c2530bb1020e0a4808291e3181424240eb843e03aa475c217280d239e06c95ec878b0e2c2a5837b0789239644e889b065a2252471c2230442524a470c0d92d9d231e10b959e915f140427996a4912f085ca4344af865e576a156c441247908b682c82ab1efd034e11682ad01a6231cae688ea81a7239419b821111ea1bac75583590f2e1e1c156876111c60634257830f0cc6034a3b0c22304420d0c8cc44af855a088c10f828311c21bbc06986d12afa0b7a069c0d3055a08b437782710d51034e06982ad845a23d447288fd11ce) (ReplayFast.packedGroup 6 0x116e22d846e91d70bc4475551ba472075aa85c29f21992a6e54d8756a9ff037c01454fd83de05aaa72c0cb018e4392945c4552a364a2aa6dc18f21fa5334a6754bd8a3e01241fe83b30711189e24992710c4e0a723a0c741072552de0398028a96313540fc928aa81703bc0768055005a026c03f940b0185156ea58914e8ab3156c26c8558a73700bc9cd54ad8a7e578a22fc45f0bd2043a00cc0192d09525600c94da81e300640784c7d803231f2231c01908c5449e00c912687cb00641f24c51803231420d1c019034548e600c92388abb00642ae5469803257e28f7c01923dd436e00c90daa74f0064ac3523b803248ea9d1c0192aa94d9600c94688a6f006429b41278032049a946c0192519494600c925090f7006443d46b180321ac28a2c0192289061600c8184989b006462650e38032438a870c01921c1439600c90e48053006401445038032140a96ec21d24ed1a6e900869aa3f71e6c3cb877f0f0e4d928eec019223a161c231519b8d1a1662273c4e710a1232e0138761068a232a47ec223043e23f44804f47868204ba7a2c21706b912be37284ae90ff0cec43f4f298b665aba721c0712cad118627b84609a3719dc35447898dd21e22479c62711e512462a184908f0702ac3c1485387f6214a1f4c5b907d1345e1d8963097f70df45fd4c6f86fa31ba5dcc37d177132961be8ca499470df46514c0f86fa303a618c37d1861311e1be8c4698370df460d4bd786fa2f5a653c37d194d323e1be8c8e993f0df464f4ca986fa32a2640c37d190132861be8ca09853143468b4bf1869a52da53fc4bd29f924a617394bc8f130bd43c4491b8dca4e8a479c4f72a151e061a6878091cb0cac53f487d81be55ba07bc2e901ed0c2612282d6827f1da44254027804e4fdc09f40eb811e03aa0d5d69b04ed009e0138895035604fc06988db0b66233410b88f3237106ae1118221027e466401388cb06562332013c0270446088409f9199113622a444e95cf0f2e034c37588e50b6606ac0c6887d116623d41848e43048a0a8caba48f5804a005c8c6812e916704648c6889086131e1c069834f0446087c1108e3717e2390c7118e7719e20c242868053062220520d5c027027e088c012801703564634448812f0232390c15182472ae906ae0138223044204fc8cc88e4804f034c0138929041e035c09f8223044246641a7821f185253d40d588b3123e25a40c684cb11ea1c0c3cb8f4691eb088c10f94f512d204e48c688c09167088c069820f01ae04fc1109199069e16cc37591b90f2e23d43b4915d109622cc381818d1e522472459c0d30b66088c10f94f5057a0d3c09882d705be183440a88b304460c2412382451f02346c9de93a728a522ce1118221027e466448d8139233506ae111821f185253d41a980d3004e24a410780d7027e1bbc1109199069e007c01184a50992063c0d58f450b661bac8dc879f0f2e07d409882df0c1a2054338891b027222cc48a821d295a53fa7a2c0d301ae088c10f8f451e8f576c1aa86e905c25aa44ba4f458446087ca7a89690992034c1a7879f03ea04c409c82d705f22302614c0271252088c110813f233230a47a28f47123e24344ba86710dd20bac30995db050656027a3c20f1e8d466e8c688b29e8f034c2d991b9027e23ce37791fb11e53d1661480271252083c7a291b911ea034c107892923721e5c37585b3027e1bbc1a78f4712e2242c30988150cc61ab42d589509e8f24a406985b3027e3ca6417858d1e513d16069820f027e1bbc11182212332247c486897512de063437482eb0c2619dcaed86ab0f361e7c2f988550e4618fc2a5923d09aa10cc10e880300ea3d12794d1dd1b8710cc91e4c29985216340698027125204fc3778dc30b6647ec8ee4dc3827e16ac4a94c29827e1abc302813e905f1bbc41748f581a616cc1be88f2804f083c06980d7027e1bbc1118221233221cc49a88f504e61abc35692210be6198c33b89330992009c4808c290c0a24da614c9330992034c2d9834f0dce52dc197d18d1169009e111821f29ea0cbc42082d927e624c442c893705c222d424d802691eb04fc11088f504ed24a61118221027e4664494496d83f20b7a494c331066e244a484c2a71c3d23f68cb88b491eb16ac494432f827e034c1a78223043e07d4098832e90e7244c0c688cc865f488416f41e186f657ba09fc0d30446088409f82e1048a091c0f0893912ee22b42d986eb042e0d74479837d086a25244b18563065e248c190831f11fa198c0c394e512210cbe0f0813f048a091c4bb88ad1272034c2d986eb05c2085c1ae88f3086a258c4a4856312da2564926897306fa035c1a781950ce2498c43982f91221078609f81e1065e084410b8215112a224412a82f905fe226c44c81e311550cbe0f086e5027e0b84111822106ba0cbc33186bd0cd219ac190891d123e226c4798435122e493448c432f83c21b9409f82e106ba1e5c123824501a60d3c28084f3065e0be417f83390c1623d46e18909185222aa6e1c0d3043e08842d989750bee3d1c13d8ee892131e5c37280d3069e24244ba8c298c2617dc634881492131e5c37280d3069e23cc1be88152926184c30d8c2912d523d63cc88470f2e1b940698f29121a243c2d988f30bee1a542e2905c865f0784372813f05c20d743cb8247048a034c19788f51e52))))) (q (q (q (ReplayFast.packedGroup 6 0x5b242fc824918963462442c5311082226444296bd11362284075889e91430a0c28080270446224417288b31eee09c41a28f75115a1a347b848858a62229c44284c91082226428080270652034c1a7822304425a7c24288e30492226c1418757032a1e2c3c7877f23fa224417281372ac634647938f6f04f205840fa4885914e210444c85310a02221412488a111665a7c45148b3912a14040128017112204bc08c96d11ccd228e01383290446087c110815522ca0604193811111360a0c54d8d191d62145c62548a190822264171889c910b14c428084848a6322a4013832905c2091c44e940304e21e6c3cf87970f321dfc39e88470a6222ac42082ff11322244442889b2d7a1d841a088a7115a2254444c18f247d221644881370f2e1e1c3cd877f0a02009c19482830eae54fc8fd88a7114a063444a8863abe61b24a424531913a1bac17080d30b66140401383290a620be444c861310c6229444288ad0686226c40d88a71a361b2c9454885804e078c2fb889b2d7a0d04453887f1129218e069834f099654fc40a889b2d7a1d844538669115914c6318889d004e088c10f8891060253d4452861109361e2448d853111291ff624d91f28ee71bc4a734501804e140427987fd0c160d1427985010ffa182c0e28773102310fc91e41e1887607823b9c4f30a021ff43058773124a1a1c013832901a6250c2d986eb113e233c4a395dd23ce500405e82f10a9e560c94747ff8432470409496b48e8b071421d87448ffb0714af2960f0de221040e284d1087a1ff4012801f0046005c48282e312591ff637881c5004e009400f84f30046005c26891af087a04bc1c48605068e11c4b5e844511a225644a8892d0f9712f4a6d4773a22e10cc28084f3247a182a3a2d1c9004d173e378842d09af07ec26b42c3841e1cfa0e2c2c3038a10cc280802509e6005c4a1895324a653a4b09837b25ba1bbc305812f08f10b0e0e284330b9e228c450889f05860ab445642c381a616cc37182230442494ca749277112a1b240fb82c3064e226a2e7c0d30b660df42198435129a24f415689630dc624bc01383292bb61e5c15689630b9e584c4b045cf8446087c11094e924ee1b2c36481f703f20b7c193890729f224621e8d30f221643d20e2c3d10b9e071401383290e8a235446686eb042e576c4688483119d1d163a287cb12b2173c3e58023004e0d041e881c5004a007c00b892d0dc6034c06b85b3004e0ca41a795dd25a6576c2c8858f0f3e1e5c48b894d110e1c8c3e887690f0e19ac26688032362457413f8815005a014c04d87728f97086c93b95d30e8a009c1a083d10b9e071406980d70b66009c1948949124a24f448a88b7110a1b8caee92d32bb6133433582ef0b22163c3cb928f28ee57b43c392db04a200b4029877381860c44b0f87148e8b07140138745068a23523a2c0d307a2035c2e781c50b66009c194895f119a1bacaee92d32bb6163405c879f119e1f448d883cf11a21ce6220840c87a307142e78027112a228c1e88531868a22b21e8c89d0dc6034c2d983d10f3e1e743e8883f242e566c1e7858d114203342068441113d0f4601383290446087c1ab929905c20b8c44891971131071606985cf0b6607141e888a3113614c445686e305851cde24d861105e652e2161c18d01a6036c26680270652088c10f96bb113a0d6c3cf879726621da496d813104fe183416182df113114c60c680d30b66009c19486872d762274a0086eb23be0d6c45985070f3e1e5c39e87690382484c01b921e87a3034c06b85cf0b66009c194821f07a21a1c29894010dd6577496995db0a96141c05e879f0f2e1c8c3b4880322ba09fc03a8053173a14bc126882b106620b430ed0e90e2243ec11882bd0aae4bbc03f453187a2009400f8023002e24b41568924865f046419743d1838a06b41a38026838b173c0138329038a0f4410787611272258c4ac86eb2bb62524241c44123ed0f460138343115907162e786e32d7a0c0c06985b3004e0ca41a796bb038a228c453889d099a036c0c78669097a480c1ad88110b221e7c3cb87950fa21da440a90fd23da484c2988482838b1b8cb5e80270652071425e893312ba2544aed91f7088225020e2c0d301ae1b8cb5e83030b66009c1948025003e008c00b8889110624bc49982bf125a13340c7881107a20714a33861d250222d496e89248c3b1b8c06985b3004e0ca41a787370e7a1da43fe881510d6457487e853110c6120e2eb8744838b063c06980d7004e0ca41a787cb0fa61f3c39c87ff108e1dcc39386c723d6071487e917f04fe016c29982c3017a175c241861c9113034c06b86e30b66009c19495dd25a6576c2c780bb017a1e7c3cb873d0e461f443b491eb1006457413f805322fa1d94007836128ce22224b9d6bd0ec225ca4afc345004d173eaa6895f2aaa25dc45488db041e034c2db84cd111a009c194834f068e24d4b5e86e528d625bc8f3879f0f2e1e6433484bd017602f439e87950fa21da442388150d2e1a648f58863238e47b489a85330b9e5a5aaaac95f2a9a236c0138343123e24d40c6918d1152236c10780d30b6e009c19488c105de5ae4a3b879f0fa24cc48f68139026e156aaa6c9532a3a250aa9ac5b3280d54ce870817caa4711740928470a8f701bca3d551d843649da900c6e30bee0bc434a92012805) (ReplayFast.packedGroup 6 0xf745d341f181a6035c0138329069e0c3c3c5878f0f1a1e443bf876f10960afc0f886c3058d0afea43881c8517084cae988b484ab07b4181802701a609bc13885b303d20944075853101ae14040e28329069e085ca01928f28ee1e7c3cb87990f0e211c12a828b068e0afc44089110cd62414183890b099206540fa92db00b60c442fd95d0857f009c0f683030a0214c4075825103d2034c138832928061e5c3c3825505160d1c3cd877f0b6651dc947821704de071411582290eae0afc183874512810c1e8e283dd0da21b242068433280e152c32b42bf804e0ca43ab828306060d1c00f802312a2253c44389590cd60c3c129c253048e218a145c02706520d1437688c90eae346c46c425581d6009c19494030f2e1e1c181827104a214040d683470dda09544828745120509560c6802706520a0c12a830e83db009c06982710b6607a4075800b0a62140419481ed0686232c37688ff12261baca01828b1a362472145c79701a60d3c264818f2926205412ac6630d5107b606985b303d20944075853101ae14040138329069e088c11081ed1272244449182170dd6500c12a89730f3e1e5c46f84c9031e524c0fa8815026e198c462832705fe57a48b241ed83d2009c0f68347122e1dcc48a41ed83d209440758531038a104c11182212d7a095415f828b030e0c9c33186d303da24cc0c788cc83db07b437180d30b66009c194834f28061e5c40a861b060e254421e9612860f1b8c0c788d7060e10ccaf888ce860f034c94785b301ae009c19491e72bba57b40169366857f009c19480d31202242c464940309624a3a145c0d304aa5af437185b303d203ac29880d70a02009c194834f05160afc49988cd0992083c25e92630e8624c418388b48517034c2d980270652500c14586c329250a2e013832928061e6c3bf80d30b6651dc11587970f3e4a3c37180d70ac607c4264837d058e236444591e72bba5004af685910515158e10b86e301a616cc06b834f03ea205409b81410cd2259445f83078c460bfc95c41e984a203ac0058531004e0ca4069834f12ea243c2d981e9060e2484b5e8971099224dc3b086eb280625e43cb949329650c1e0f482510016243c4ba80eb0a62071414180d301ae009c1948937042e500c3c0879712d61e1c3ab830f12e2198c8e7895683d3034c00589750b66094448780eb0a6214040e28027065207a40f681870ac624dc37594030f361e5c3bf85d912d60c1c4908283058e183492c89468bf31c5497a45d981a60d3c11182210c362054a9f8663064e24822b1c0d30b66243c4478027065209bc49b830128064a3ca3b879b045608a43bf825312420c1eb5e825512e2063c46e4253813e07a406982230506064412982c71eee370430b8517006e21da128c0eb0016034c29880d7038a104c0138329069e088c10f94f504de21042b18975111e25ac49b85b30996085c3759403251e51dc3cd879f0f2e0944129872f0eee17640fa8187060e06340c8830b11ba205430685330c2a4fcc16f88c303f2075c08882bb02ca145c01892828bb3087c11194f5108225ac098813905ae0be44614563857a009c19480d3108223fc4ba89372d7a09543b09403251e25c446e897909631e7c25e818f0cd21e5425840eb8016088c10f82e101d65aa48cb88c305de24da075c0eb05ca0bbc48040eb8016158c2ec80eb124a0b8c48145d9916a0b8c4584563921e0b8c49b44e58c46196a005c00b05c20bc417382f311f9002e069853101ae14040e28027110a0914123827104de17e42b185b30dce002c441864121761394a5385d88c831b9c06985b30446087c110854f0a9a19043198f611c2642f47d28f1d0517014c14548839b2622746c844e59c32039c2e5400b81a616cc06b80270652220ca3b889f0016386407388ea8017139426f800b0c39227eb678d930b8a36422ecc6e701a616cc06b85d90c7e153c2a686411b2622762e280d301ae009400f8023002e5b3c6bc8925087624b2320c6411137014c30e464181a60d3c111821f04423abc7618f2504fe30542b994530ede1d2ca6a86c6851700b404c857305164ef4142828710ed0a2e3ad8759001e0a2c3a4461da8a600c43a587530c3a1d322ecc223043e08843198f63218636447d685d91e45158e0138329111a24d437495db0f36215432089430ac625a424d88c1113310fcb0646418446087c1108f611b0e42f47d28f1d0c821766289857300a617622fcc027110a09bc13882470bf11d061b087408bf317e42fb822304420aac44c889b11223cb431a8f2a9137372c31a8dc891333eac31a8fa2910b22142fc85f70a02206c013822304e209bc44ac2ab1eea3704448d67727cd2216280881b0a62071420980270446087c7bb8ed504e209bc80b8de30ae64f9c3a5874f220643a4885914d25e64efc1418fef229e3f8420d8ffb01ce48d469f82492029206e11182211e4e0aac79e45318446087c29888851156206c44c94f505b2465c452860d1122126c17988a11165206e44f88a71152221445586e701a616cc013832905ce184c40d889b004e0ca412a8761113a225445685f7114719a425e93fe913f221445585312d7a227c44d48a1804e0d1444e891b1159227e2808223043e227c44888a105e62264a7a88a5093644ea44fc5010446087c0aa919711320b9c1418f771d62)) (q (ReplayFast.packedGroup 6 0x24bc1719550a3370bc41738afea2f70964193517985c60bbc5044297804e0a5c19251478216082289bcb450bee2d1a89ac021034a511a584cb5b164e2d740f18b08964b1b842fb863e852f096c14b832291cb2394592502ba0563532898d0e5092d0cb61968b2aa25302c4130502ba0aa1dec815494d929a1b7287ed4692b9143d6a3489710d3e1b72877c319053502ce05983eca1cf0c64a3950bb8da61ab27d1c13923e13e5e37483568a831b3c2a04f71a90204b47b04f6f834612da7b0c1ff016e438a795c325034222a41904f2786a6438c014820902160b7a78ec0db25f13b6631585489dab148c9824eb186a20822724c6052bcd3726234817c92ab0ff44aa4d9787fa5222062c5190189312e2bb80a3082a4da4a1a4ba7a1c200a4882817e969f0d84ad94b4d8a4a0e2258bd4f52c0e49c2586cb0d145e28241758a16961b4d8c17482f516192c4e50c8b4529c22cfa54dca31142e27ac9208a2a948b4cfc176959d14310bb61769338941f0ac41598e94936b24f416d4943927a47a24a0c943128125fe49e82de9293147435095d88cfb0c9c33e894892f302ac21849778dae1b3432d49758cfa1a0463e410d821a44e24b9c67d064d25be368896e92e351a432b496f8b1624f237dc6830df525ae31082368b4b16942cf893c92d357f4943496582321cfa4b1cb3b0bee2ce24b0d669224118de70786371c25257ea3d83ac92bb4d4414e4959927a1b724abd28d02f924d649a8e6492a7441492840eb83be03aa4a8c10f0051253e2bd867d0a05253690c862b0a0503de4eb8987137e03dc4da49498d02140a4a3d2a3226d250e8bd8ccd02be337a4a0d17b19a522366ed86351bbd0bb644682ed15fd0eaea5683aa927b18b431485029273068c25d49378c26283a2c2c5850db924d61548f749267192c32886dc92634854582492f95fa0b9c59c49219242247e0b1891e925b24b4497905d0c72413a497c6370c7a414a496cfc31f7e18d47dd49258a923132491c36106c6409a490ccf102be352a48fc15b1ce5247669595971f75246e367921505aa15e428141d9840207ec0ec46598da21b2432c49198a5e3b6248bcfc30572394a48ac52308024c1214bc2970a0505ee35195fc82e705ec0b982089227100c88d42cb85964c9a488c1050051243e0c786691489243603094f0921714342898e16920f45e49a748c19cbe397472b88c11cb12416a0b829b0296236a481cc4d0d51240691c81d891ff068c25c48fd816e00a247ac25b0b15238e62884b491bf4beca75946091bb2d341748b1691b75a9c16e85390ad5236634986912155235e7ff81bb1bb1235698e93e6919f396c466c46d1ff5230621988c0919711f425388c48e0b1c148cd48c98a26145c75448c5a2161f84b0c800d0899230e01b9147116d23064478b4e917f439424a48b7806e4f3a389c713093922d63fc849c82a3188c0a8476188c61d82459c571225122c605980af224522b65988435166d22ae1558f9686370c5c18d82769153485414e43f38b0a0fca453c6930b3122962b990ee9143314425d4813806a4f8a274c865237a44f2183c50f0ae20d8c25385d3102613a43e08701060d227e44f82b10546392244fce5b05523db244ec2a905623dba44dc1a5034200a244ad0fb0ab12216023816f02ea551c44280cf038e21e2448c0b307e1223e97e84d2911b0ba417a8b1291170d4c0a38208910f0c5443248858016551c0238127019d220e10e8881829205fa43bc41b233d21ce100913121ae16e421748638a12439a427d2af02961192420c1c70411206e02194a88f2302c4104478d84220bbca64478b85fe06021f7c3ef07da161425c4781841248e4a5447738c46197a3b0d4690cb516260e394a8816b162405a83f507dd0f5e27083d68eaf17a49e34447888e185424347458e9a43ec9b5472988fa0e42361d3d50aad190601896208c4f004493345fb92fe0b8c4c145d98086023ca1b4563844e0932298d10b0fc24fa2280c2ed26b112c63ae846e88a314ec1d7432f88fa0c3499992e88627010c0974311ad820d1a187c50d11350c3623e86fc860f58640068450857f1d549d4428b823e1ca4b1f4255804211920f8c1f11519094e9308b4505e628620e2c05503890946302919483e3558453a41ed8b3e1694a3441e996be2d9424d8a26838b11f40ae80f9093e1fcc88487e12669053606e80df251903ae313814d0929034e2d99594803f378c1558dc0801714c400f80d311b6083c128890d03d203ac0058501038a104c0138329044624d4138826f06aa1e7c3cb87950f0e07b440d81f105064acc7bb8517112907c648f96bd0ec225bc4bb884f238d07b61118025002e091412382ff025e4fb4a3a94510ab1034e128801f121a22340f480eb0a621404013832901a624d41378341068a085c1aa891f12ee4b5c3cd8797050619ac4b4877f0f0e56041868757061e1b0430c896f28ee08a412941958572390200fc2510a6214040698027044609c413781ed0606007c35986eb0dc6240449c8283068a21cc46688f506260cbc7278d971ca2143c448401f83da009c06982710b6607a412880eb0a6214040e28025003e008c00b8255120224b41418303004e06541a286ed10e6233468d820f126619c40f8419585060c0c0138347127219ac9378931051607c40c381951266) (q (ReplayFast.packedGroup 6 0x10fcab1445b804e2e94539852924c2006422d846f2ce6115c89e4a73a756408c76b830f1a8129a617d827104ce5bac23c92732ce523965348a7311c93cfe7a18d0d0ef63cfab75d33308de077c19056e9a5b249e4a7556e78eba077c23856e586d2467ab71d69b2756408c76b8d410a5e1872b70c7ad03c95b7e1d19270adbb16cc40c56bdad7a1b72a7fc0dd29fd4a9e1238271004e16842d390fd254d5b6e53b833116394a9e953923cad871e245aa4a6b865629aa0d0d1992306068453d56af848a5b0a76cd3651db12c8611293ab0e96408c76b8b211a814a9e2d085ab0b4e09141388027254e180c3518247231a0c041a98959203e4d941e48442ad2b4d9422152a784e24634377918b08de5a5418086ab03f219e411c92a6ace759cc9d596aeadb347f443256d7965e0cdc54056d5a3be2b2a4eac9d5137e477c4d456d38d9a1522b4ac6cb2d295b46a3795b6ab6b56d49fd4ed987463b62b64c54129295b0e12383ccad83084cade56bd8a8216f25d2d3ab1749439605b90e491fb0e74211841b11f95aee297852aad6b313435556af9ef20aac81250e3a4e62c142f6929490fb009c2d3887c924b438c16f487d8d561b4c49241a38cee468c88984b521c6068c43e93daad4b06e470a569b8a32145c286907aad2f273c5bb843516cd5a369d59024ad0f0c8418f86c903ee1352a97d52f29c140869d59020865b0cb459d56858292125c4a6c6cb0da21b5c4a65677960a0a740a1817ca0a707748c09428845b414c1165673854e0adcb34d3ab1f1d256e1a7895aa03f180c34f94ad2929407680e9673288d407615a9668a033407c76b90191ef20cbc80e567385524eac7bc5669854e4eac72256678c964ffa829c2b7054e3ea27becf7d056e0a9c7d24f7da0a60aac7be46d98da21b5c36c894c912315f44484eb19d620a72b2bcac705e627d2b1fc6390c7a3862b18d0e100e5588649e91d8a337466c5a24791815a1e42b02c10528e54ec61d383a909ea4ec2afdca3f226545e6055840895fb45e450b82e515f924662968918a9bb0fe4b6354d3a9ba405c348900ea38b534c17891c492f302944bc55f9856e3f4aa69d4d316713d861028f60abe704940e3947b005157c651991ed13f130f6aba8c3d2c0957be9c19514abc7180c3048502a3cf032c06391e6abc3551c06755d19a7e0ae467755cf85660a8c69455cd9ece0aac7e947058a261c1411255b387be10b2a5bc0b7274e52daacecfeb0c6a3fba9f4c45509164fa2acdcd3302ba396aacbca39130e10d45194543ac0e150aaa8d3ab1f613db6aa88f6ca2a75a1c8a950db8096436a8eec22123b956560fe8207030543760fd90dcab1f17142ac5587927a0b722a1d4d7074e520c2a182dcab0707dc9065581927a0b62abfc50b0a22404a2c3c5830b0e447245ac7ab0c6a22d2446c88d1bc555be15b8fb6aac7467c1e45561a02e0ae41558e65160a3dd2aaac4e908dd55461558ffaaa9b34e43468d3c8217042c1925153a2a63eeaa9cd147053d549614e81df2cc9542645481df020a11caa7cd365085153c6abf8b46965b0cac19c8b2ca9d753ac59d833d14e94f1ea4994b327aa4f1c9334f8b9cfe0aa47c54f9985523e62a75c339066e2a32a73c6fb04c654e22adc47d0ab5535682894d5209d536e71882a91d8153562e2903ea99326fc21a8b3ca973519449240b3834602caa59cb3f1432126c5a254a9827248d2a53d1092845524e5c08b7b093628caa43c5b30b62296287ac5a121e931466288b47067a29da628c3372d852566351869f12b107560ff81d483a3314425c41cb83a2072c104496f8dae25ba8d4c4eb2351521614f952528e5451e0849146a8ef40541558f72a5131bc4944546b8c4a195a9afd35f08c5518673182a91ee5511e9d58e688d87143436153ff8af216129f4c58107d53ac608581091d620a6a9f1c86508dd4f5651c8b8709362e429e3c6eb11cd4d464cb93508b0b1814b0445818b0216129d0d3572c114d269a496c4a6d31a849995065a75641929b1c1052b1d4d7e2c3858312654d4608c8a7ea67f0d4c3128578a67b13ac9af52618ca2498299ac03f26693a4620d933d293d25661a989589c0b410470281b91d214ce6a2a86fca1eb169c87a4e999c1a06e474c5335806e00ec6ce53338da21b2432b5263a4c62a5298ed3d92a724d1a98dc6d70da617c49b252fd80764f5a5a7c573169d4bee28680c096370cec58d445b88b6006287ac6ed21e94be69b2842ea5df1b443698548a5af148c1fd93048ffb1ba43fe52d3927a479a966d409151d4a0e5ca8b4506762a5a937c4fb2a11499e4c389d709362742931cb9316861f2c5c64f819f020ad41538e4c9f033e041548e769e5b3cb41548e3c9f273e4c1548e8aa4c3192c2bc846283ab07e40ea47fd85ea1ff202cc36100b148d61089234a1df17b487751b1886a46c248ac3bf122912460378490a4b30234044923f801600a2614c2b9185148ee107931a88ff12f423f4743841a1d0a20bc435082d13fe1a784fea46b13249d0521f8432578290cc2232475485615a82b71ccd0a5e0d08296a3fb4fd489e51f39c4a0aa475a51f1815a02c48914a0f941e4b328f7cb5d16b62a045128b5712cb08344b249b5936a087c16b51eb942e046453a51e9a7563f1a8f3d51323dd473e1a1886508e147161778a2e925f) (ReplayFast.packedGroup 6 0x432869d0d305665a2a819d579206655ea448d3f51122460a869d56f2d1540ce31c863d215124f649e850326ca158411a839b0a9137ee8698fbc93c3253c192499f85620abc1598e7a8aff468411b4567a7563f32086c87d0afe2784005910504ce09cc086808d047637ec23c410d93c2159c43e857f220a09cc819826700160934119847910a65c24890810d070221944cf80288acf27842b39309220a21f42bf823d233a4cfe16c82d724571b2cabe519da9ae5c22882c57f2dfe40ca14bc29d052e0a6a819c87d21993c9e1e483cd087e0eba6fdc3bf10a613447b0922a933f43449fa84d509a207ec21f93fb2acd15fe2bf887d0bb243322bfc87d1e4e27842bf8dfb0b1a40cc365899f09a60f340fc804b286e0b6a819c58d09a2267e219843f18a224b44cf4dfb8c4e21f499e96a28aff3c9c43e89e124de1634ac4857b0afe40cc11e8dfb0d960b7416c81ff020255aa6fdd4d709a20ef46fd503390fa49bc70acb05219937ee21f825318a25bf4b4e499fadf6267a670cdfb1c2a1dec6705027ab3a3f9a7bed011200a18d48064f7b847a535a793d44f043a278443e808f21ba56540c0910524de0a7486649e18b4e21f4377800b219a462cb5a86ab03f213dc33b8679232250a4aad439f873e124a43ec32d10fa2784200925293c321f41388273065a148c76d92b713c13b6e38681dc93c321f4138827300160cb40ee821b04e209cc025812921aa076c92991af0602091411c819b07621b2cb72487d865a21f4200961313c221f4196840104ce09c426984d103ee1b24192902693c30cb443e84010096583426984d103f21b2c18094372b9521f6196887d0a460e2400a870d04e227843788edb0b5a49bc99f829d2be93b6e196852300161684b8749e1865a21f42918389002a4c14386827113c249bc76d821d02fa051cb3b95f49db70cb4291827110fa1c341c4801513c249bc13395f5053e4fd48f749e18dde1aac8c5918d1db61b440fc89c3ab960c024cfc99f13c226bc8ef89c29db7002c37786ab2d6a48f433b919d08e6110cb6f913c90fb0cb41bd8edb065a21f4429826704e6002c1c093a71ef63c9c12295c5290d3dee17c8eda9e4f09cc1338edb00160cb443e885307024e9c10e926f0a4616b4138858d048a521cb3b84692d0e5834b3588e5086610fc7be822d13aa5164a9680d9112e085c5c38b8d172611fc54a4edb90fa49bc19685230b5a55dc429826704e20b8479386f1267e173cb8688e50536091411c82472bea1bc432b86230c624cf429185ad10a6163423486272c263df4b3583af086640ac76d89d528b254b444b8b8d094e498a793c32d0a4621f42d6826704e20c0411c8f2722422a84a7a84d32b062192793c267060209cc005832d10fa214c138823907023d841228f2709a21b2c16f94372e113c9e005885307023d8429185ad076210fc79388e51ef6409e23988652be93dee2c694372dfa3df276dd02720663dec1978edaa3b71af48ed5713885210ac36684d6ac6f07dc26954c9a9922d0aae2c38108d258dc36591312b8a125ab1bc4d109aa0ec4b1b552daa5a29daa2ccb8328b212f45be571193b2266c25e89d2a66f4cdc2bc487d8dde09c419686ab247a1b441de83b1047221f2b87c24721f95c362bd835122223cac1a982cf0af15c2e02a861cae1313a42395707885a10ac2dd83ac8b9f10fc2e74ccd999a0ae46735705921a0242b81d03f208618d48235147843a451a4ccc999151210d45415701888a1f2ab7fc1df08e55bf693393d52966225ca494f27a41a44440fb8201034a0b3c0398f26ad7f219423954d18926125436594d0ad6b1bbcb5a569bad365afaa43c21d02f92a861d8927094fb2a84a4396d114f95bee5a28b91112e2e02b7cc317068d5bde0e781c910f15bd640584c6ade718d443156f1859e0c6436e56efa9fe10bab76c35105315bae74082a91f19407e351901eaae711bcab98464add3039ca6556e5a7463c9aaf9c1cd2be55b8e86a90d900e55a6e0de81bf1b4159ce34f86a32bb155ceab98478ac6358c40145667837606fc73b448d891a115aab1c6e70b91255e10e895693ab27544cd5279843649e28c0c6f112e144a610d81db230244a2a09c441079929ce53983cca42314349089452909f13dc89e884ea54f5b949935261a4de4cf4290836b2aee10c25d2c0c7019600a258dc0c7019608640939532863f011ca8a943702060c7a22dd26f267a116a22bd19108ae00624bfd35712fe0c0230ec50d0c3929a6a15846e92db45bc943432d848e0cb222dd261250d0cb622d92a7048a25b41e6925329d507c60f8832d174a2c6a4b6c45b254e25b437892b714d24ffcb33844129d54ffe1a888e494d329a44b6c45b254e099c138896d250e49bc8b7844125b12e96181833503e12c8659b8b7706762a224b6c45b254e25b422094eb04365ba24b6d2a724de116c1388273047211e462891af043604a486c90530d96504a22dc24708b64a9cab185e3ac264a1cac585e32c1a0c04269823912d9116e1238b210de2091413896730c9608e45d2845b27fd59ce5348b21848e4a9c122827104e65a6c2d48b21088210f494391a928b623cc2f383a7047240669d59018964311bc11c967303be0af4590569ba54e49bc9439563848a09c411c93ab2dc63b5c0298d4096434ebcb4d8b2094e7)))) (q (q (ReplayFast.packedGroup 6 0x19d43398c7ca65b4f6421e9418a62f56fc1bc527d806e4c5ca4d521da5ea48745ce48ad9dd20aac759454383be4af493e4399a65a0e62256c8ad13790c2e22184d2832f10f4b0640fb842a126c30882f5272d027e17a86e70c22126c2d980d704260d3c09c84cb2b4a4a3c3cd879f0f2e1cbc3f681f5102a05ac954809f095a03ec185807700f2065a26bc6252a09101e2a19270873310fc1cc840709ae10ba996c43f07321b3436b932c88b70dec22d83cca7cb0edc9f255378826167479b5513aa260b642f48502aa1f15cc12b54f1ab263ca285dc6cd217553b609681d7009211c286dc181043a436aa58c4552962135436894eca97302148b2532b80624caaa56cb59138e10d45a9508580c2038278ccf192aa64212a4fc3a30931043e100810ea8b30e8ca8753ff809658729dcc38100994e2e7b0904ca5cf074caf7529f80964ad2168c6dd05a254f2826c96f05bd3a664f5833b142d379e6f3929f1d31379e7398de70376413295ac51f07114a9e2d995b8982f305c1c4453f8a460cb2212c53f08492dc65458b3916e249045bc528b966e2a245b7924116ed49865458a85093627aa7acc09b01323d6278cc52d0a6a3c628f8cdb90a5e385a8ccc6a9232a52e28a1d143081d460e2978230a287346c1f986a88d771aec31f51318a26570281ad4ad075929ae81a833714d5444619685a30b56570a87ec535060d43d628c914287bb0f7421649e1804e278282cc303285541261d29270a06b55a453a41a1834245bc305502b854e0adc6944b1985c60bc458c501d87ee4c223e5cb7d167a1f2c5c1425184a257227bfd0e1251a05fa76cd00d1cc606ec6ef4dfba7f2527c31591729b0f18f4a9b4d218a123482693cd270556364a692cd251b21348631a85fc8d1316fc344410f840a043ca7f4b2d965a53c249bc611126d256e109895a987b0f8c2814c278042116489840eba4e203aa5f7d3631151095612a83f091535bb44544b2387de12da58fc1c9025d0e76008801d073929e61a0942a94e351bc4f44a6f8cfa0d1a506ca0d143527566c382ab1a4101a6138806892db1a9c43e49518d965b4a49ed23912a1224610b92b501d1173e8f8928c88b711441e3439f9efe0a8c7de43538de253a2086cdfb055e4162034c069065a0dec08642079cee38dc6788d9b0a1a5ba20d1d0e509290436034832d10fa11b42918245048e09cc00581dd040e168487e810d0796407c1a993b906010436034887d065a002c123846d04e6077410385a10a4643f4086918d06010436034832d086621f4233800b048e0914236827303ba081c2d095e3073e180c29190fd070217cc11c82e104ce163417c8959127a068c2d795b5231607dc8c1810d2dfa07748268de7209240d499d8e72821b29c453795630dce5b4441e8855021a52cc94e420788b64ffc9c58bef184d043653c8331163d01a6103837b040e01a41df85cf021a48f49d045cf840e01a422bc3bf2c2501a60058069021a4e842d095e32af615841264069840e148c1398267001615a497396812b0645dc87a846d267a582493781dd00d24a2414b911111ca1bc461e4069840e15a4973800b2d0243d442985232b06119c99e88e304e611b40ee818124de582412691770c62099c2c69289264e08dc14b8457142201a4888843324c223948159459241e225c4ea42078b9e081c290827304ce002c44885a31db22c8c11e896d030243748b2812b0246561cb06496d8016081c29085cf112216aca2d85a31db22c8c11e958104ce284caa8951d12d93b662d5852128b6168c133823b2b0254740478a1312da5542591c24d079a0f2421d92a69123173c103800b2742168444885612bc5224610385cf27421684290827304ce002cabd824d011e0234129969d2bc6180caa888912ad65b9c8cc901d164611ac1cf48918b42224459186d91db24a2c1f54b23a9664fdc53ec32b066e29b2538ca7d14e22c8a2e7c00b040e14842e785a3203351a4a8245cfab2a0234044823b0ad24b9c005968121ea45dc103852104e6099c99e960924de4c24ace829722221bc48d795170b9e23941d7901908d64072acecf612d4d56562b4824d07924a24993558787ee0edca5b4207ab06081c96e810cab0715a4242557d94265542abdc6030d3e1a8cb64496d92da2392aadc2af2bf1237648b942921991626aad88dc8407080c2c4550f8db2543a948d291122d3a461dc8e90928f1b244a3524b81be492a1cfc62b073d545e3788772a4030fdcb44491184462442482c5e912093dc61028f7092931a944a4490f897a243a48dc223123516260fb8588a1cf0ce4900447f842211fa4a3c6d321cd206e1708946891b0acc7d84207821a0dec1034457849a4c9c1e5420784ce09cc086957b2d5e002ca8b846f2afa115c24681f9040a081c86c881b078d55f686685ef23fa50a2abdc441021955e648b94372199385670a8916aad73d84ac3494f929e4a52aadc2f52b4d0e761ce96eea1cb07fc10290e4a90f46740df81bd1b3150fe009943ea73b04b4092802882170a74085829a9c0b5a6c702519d9ca63ef40dd8dce99eb057c0b18cf48ac701d42b1410d90fa0432358c6cf0d6144162199252821b4414937919d219a50a40868267252a1b248d75215a7563f4a82cc2b320b146769ce810c922f267c90a89168db31b2c36c5105a7ee) (ReplayFast.packedGroup 6 0x442c753850d07b122ce04d93e7116615c493e84bd226108c67538e851d52267c1184ec384e2245a1ebc09b005a039c1eb94ba846308c47334e859d4e514c3a5910b223236a41188e670a0e01d474f8e8502c6171476190e11d29446675382311f4b09bc48b4231847208c2742ce9f00ea3a9c7338181090a18f40b18a4a981309cc6d4495b8fae10da40bc05500624cac11286f90ef61d14109874b0dce4464b17452b847638ca21cc4390f8d14061fa9306846338cc40b84330a023e946d493ab1d0a0ec468b92ff1d1a3aa41b185711b5214bc029803127ba1d2c87482310ea61c44286852b181201f4a26813712b60994b0f8e3e9f4b38cc280803127ba1d2c88588170a1a3e947548fa921c3345c74683d98ae2026c93e913107b212f475145018a5e014c01893dd0e9643a411887530e22442403a8e891d861dec3a2839529b21404b604fa59c6614347d28e9e902f3a54719805321c2205c6d450e19d2a38cc29782731d5251449b950c9854603d2842c41b26b53ebe1238e669f5b21f4733899f84e2267a7d4d3ab1d093e9601882250ea61c4498c887d1ccd3e7e07386f89f37015499792ec909f213c2394f95840207ec0eb4f919bae06ec72d43d7a216442402a841507ae0e4a7c7c14f05ad17f69fe85fc9f0b488485d91449d8b3eec7b28ec51f720cbc7d94f77a9a63f0c7de868d1f8119be86493bc852319bc14892549e8f08d4b104f2f8a4259ca58dc00b16353b0e67e95871d1139465ae8339165d2c7e0818b1e9c8700dc9a74dcd806e4c049f34d29806e4d2261dc1051e8e49ca4acc4f509d625648d448a98d960b3c4544c398dd60d24175861325a2231a53eca7d2db5196663e865892a702e4911494d88de1c342394873929a124a3f7c1fb040a05fa3decf6112de0b722f0ce4323951556297830e81eb1ef476180f51f3617847d685551a52014c3f78dcd102f039c37a47ef81ea3e6c2f08fad0f7a3b0c29785551a5209cca298faf0e9a43ec9b945558fde00dc6e6855504e63eba2aac7ef006e373401d8e51007e3e3c000802b00161ef476185e11f5a14bc28680f51f3630e42e28555103e442440b8c371f2250d41c98f95082602ac1fe8783210a21cc0e68952986f019c1da8090902f03d4b0647ef8bc23eb43de8ec30a5e14349a280f51f3617847d685c51f5e091438bc2712199178638b85e11f21031607380c48e2f1ef476182491a52014c018812127563e3c7d2871700fa1c2c884830d08d23e7a38bc2491a5203d47cd80e71b9a3ea401882731f5e144c132826f044a3cbc7c2874f0ae61a4c98145e1acd214ec07a8f9b0a3e0ecc88b856a80f70d8c01d809b116e1c5438b86f30cc201ea090ce51048e0ac47bb40f5a1c21d4c3d680f506e63e3a07ac1211f22345c7ca90e10e9603d46e6840304ca3cbc1d88309a21609ee221841326810486870874b2212048413d8e5082431ef476190e10e9643a48a7805f01ea37348758fad0ea61c440908d290ef6561c3a293550dce184c9cd94a529c504863de8ec321c21d2c874914f06c203d46e690eb1f5a14bc201957b1f5e144c3a7914d221630ec61b83bf1f5204847ca8571222a457c3a3868b0dc616fc30b88170886178413cc41328390486201941b09da0efc005804918721e0c09090d710f2086418440f5aaf63ebc87087530e361d2c8859109006e09e407a8d29077e4f447ca8d171f2209ec7288fa903764bd479782632be909ee3de8ec308d23e941868f9e84f355ec7d7851321c21d3c8a6874b22160fd47ca8fa90136445493e84bd2c3103d6ace957b1f5e43843a5910b27a23e5407a8f2f04c64c7207acc37187643843a5910b2b3a00dc3a9871b2af63ebc28993d11f2a345c7c887ef1f5a4c8c72890e90f7a3b0c9f7836100a6440c21992f325ea532c5cc827904f656940c6820f01ea4992abdd0e10e9655ec48a8d290802099c797910b04e63734ace8443082656947c88d1726823e52ad2c7bd294e3b0aacecc3b186e0ec41de8f911f5a1fbe3f78744aaf755ec1398dccaaf73e3c87096e10ea543868708fad2af637349f38faf27523e3c1de93ff04e257d2abdd0e11f5a43ac9d48f8ea1c3143461c93a928a64f74a4d94c71f1e34a40158dcd1ca20efc201888504060242090c0ab224e1faca12962508ba438409047bd8f7a08ec69447bdaaf608f47d68c3b186e56743f78f910472390c8e58f7700d21ef47d747efa8a61d2c88480310a1a0d84296805529b21decac393c325da039407186e70b62184424d8139090e210c40c95f70ade1d1c3329130890f1fbc0fa93cd090d567611c8dcd04de4332abdc23d1f5a08e47bb823b1a52514c3a690fb2af51d16286874528a5565618192e0ab2714343a294c6ab0f143402a932a8f7b390c8cf84132b0e039c3de8f9aab0f08f47d694530ea61c447d28163010155ee11e8fad0a1a586c7d248778e361d7a3ded1cb10ee0ec47ca8f8f0f7a5a82184c06300ca0c24abd82451eed55ee17095e91425080e31380610022080c0e68878a6bb4f9c5d1874d09c24d723b1c3fd22350cd604c87630e32453497980c3066a2e727aac5730ae23d52ab4d615278546ce8d988c6a3cf595c17882ef14053dae8f390d905b9066672c82a91ed5048609081988bff17fc63e55638dd218fa074c21701d1554e2c595e2aa7b)) (q (ReplayFast.packedGroup 6 0xc428987530ea21d34388878521f64dd45d08e6b01aa388a250c74d21f61d4c388874b221209e4678803100fa39e428993ab1cd20ec473982071cd509e69d58e6904f20dec2504279894201f473c8513275639a473a891f1b360ff473685710fb639bc2e2827903961a342c9882d21f620c441b85531ce509e673a87db1cde4eac73484671ce2128448f8d9b07fa39b403e8e790b8a144c4cf915f1cd620ac61b8dfb221609e248fc07d1cf21f6c2958e6e8fb712849d58e6900fa39e420183f51b361ab673688b31ce912862a593ab1cd212841df941b0a4a072c7398635039601f473c8e750d1a1ab2250c07d1cf239bc2e293ab1cd20114739891f00ce0ed461b8c170712055423d8525039618d42ac87db0941247e737807d1cf239ac9ba807d1cf217142898823229a247c8ad8e36923f01f473c947d04ca366a17bc6e323090356739807d1cf24c9c11c82bd1ca6247c31e961b05ee01fc04085c50b8603548f14207a5da4d6424d93ba80fb01f473b919d19e2514c3a987ad04ce38dc1398069236647e41038e6ea3f339dc67894530e96442c88484010886104c9e18e6b1a2e4d0473651b3a92239a28cec07d1cee14341398d9b04ce38dc01b8069044a1d2c3a9910b0e36467404c80370a46245498292d71cde16ac73680c31cea4c3c9a084bd08265a5a8cec2731b3600dc03e8e770a1a08943a987ad293239a203ec07d288d45fe1248cf080fb01a41248cf100fa39bc200917f1ca6060448f8a2480fb0924678823d1c46014c97f8d9b0062039c03e870f0e32390c1338e36a2ff1b3c20081fd0c9945ee0fe8852960f366c1588dce94cf012ca1b4a6394c60cf419b8b0694c7298c19c8a66a2eb12f43348799108e45fa34ac5850d29451e1a796dca28b1b3c8a393848cdf14bc3375125810a022c44d5119a74221f2879c03126914386927947094e311f45144a43868e09da506c2b30395265e1b1809b284116262c48a0d1485169e2d3899714e108be06a822ea1af146401f8225205f1d4c3d683749077172c41d91749f5f0ae41558d99160a37027d6d48b0cbd3ea637595269e5703acb6c4edba9fe10aa6c5c1bb1b153aa6879811e9d4f3a9c0de81bb1bd53a9eb5290549d4708449ca476da05a18d481746bb860a22922d0d4df0ed909fe2d9827e8b0b1acc35d41fd8a3616842d5870d03fa091c48b41fd8b0a07f48c545858b0a3cba74fc52d27761b0c40f8001295d1ab65ae8b5b232a518a2a9c6351a42138c2a945798a0631342bc86ac9d1b22147464e95acca448414e4e8d877e080e101927a92634e1c49848b38a2622ca101c6cf04053a26288915e984f005461348858d9e2212742c6cf224939ee3778d1a81a716ac06948a98dae22a261bc045186d18ae315949e9ccf0374af54947834a45ea36ac6d5128d22be9fb88ae90830734367884092ff516c4bf4e3f867a4d42482c51d120938ce02395f286a30d447954da9a2363b6a67ed4e5290130269d58dd0966b29fc59a496b8de2197c944896a8d8f0d3437086130d8d24ee37386e316f1169e106820f0422260a29fd487233a37740dc8e6081a701a429f8c0919fa24ec2d385a11b5251a437680d30cbd36a61398271138e4634a628dcf01ce34ac76a955099fb2cbc5ac93f715021634b6a40d398122cbc9fb8a810422152c5ac858d01a62b2a604d3f72dad256696f8aca8a7f14fc17f887d231a4e8229fcb2f16b21bac2c689c7042e0b841ae879d107e57dc5a9893b18120bec43e853f2742180c9b28959292930261808c078de221f432593370b092eae2e2937892b7256c37586e51725256e5a186e3168d23263648310904f16ec9624423808a209a1c9d1772d02162a0e5cfa90396091c0e5824919fa0e4c1d98e8900aa3a7c73381630846232499544239812072c1c983b31d12399c74f824919fa00c4b2f86610e9a4f9c7618ea8872709041c983f51d1a3a8c2008ea9039643ac6d488c911650f5e0188225287a1d2c21a94a68727072c1248cfd1d3e0f5c46483931cce058c11e944d1c650f5e74a96130396092467e851f0ad614ec744805504824bfc1fd8da907ae3a321c9c247039509061c981550396147c1c480170026092467e90db04823eb471988c928990f663d883e487273a7c0e5824919fa28940b18fae8463129c1e841cb9d4e301c1188cfd07b236a44ad8bab0806110c2118e890a5a104c48984ed00164bfc754850d008a38fc9c29425264253fc02780630396086c7518209072639ec86b87b50d263a348a691149c7f08c41ec8da912b62eac20184331d4e3a7cb078b59138e2d6c597863d2365108e0058403008a019c60b8c370846052410e90f9247257825d5c23119fa01145d5895b1d4e0f646d492ff1d523a5471f8e8d0ae247e47444e3f9d4e0f646d4895b25fe3aa41fe963492b70f646d48ea7046233f41da83bf1d123a540348ea9133e3a341fe878304ca38fc286899f1d1a17148ad882d12b6104c13795fa933f171420a93cb12b620b21ecc3d91d523a8c4cf8e8d1d4e14341388e7b037e49f24cfc23119fa267c1ec8ea8933f148c1fd806926090f6675383d91d2a14ae2e2850d27ce2e8c3a684e126990f661188cfd1d4e143448a83bf1d524f9c3a5910922160f648708e8d1d120fd42218413284614aa1ecc23119fa245475493e70e96) (q (ReplayFast.packedGroup 6 0xefc12082b52c950afe65482bf193a02ac1fc8e91191a09bc1328c69184a15cc01f8513099a132c1bc88570f4a0ccc88191092a1e001c1c842bf899a13242b883d3057e1f1a71dc037229537062668b3d09962cfc6dec399165d16862d0884a98c331843a44db9850e19949364c618b661ecc87d92eb0aae44348f64b23a52e46ca58dd3ab1a5925e625b841f16452206463952b28cd1ffe10c800b232654ca0bfc2172bad050e0bf8245028505fe0948c61243e051458d4143aba6002c10c9253235e04a444087ff0d921b340c0817f008205140a18f7f224e4744a2e83bf0616305c4bc4d8f887a474a538cc7d22ed0986374925d1d4506660cc82470dde0664a74838304c21bbc26a81f9047a236a130c6ef09aa08749fb86ef04c20664a7492b1070618145384d8ba9e2279a689d0c5109d29c697b84670ad62524509853d0a7629ac762419984c218140cc484f8a26470c11246d38ae215cc7aa8e3b1a2607147a945798cea1a8490d4199a56216ac130838300161bbc233923d088210f420183f509aa07e410e86d3070a0664180912105a215e41d4c3a9074e0074a0b92ae8af3002c18082d12196152435086dd04c625ba168c23504663134168419988da119c42790cb00161a1c0cc824d01224e14a0b8f8f142624d42a482631b8106668658a71244215e411a9353142624d40cc853f2aea144c93e82b51b3129c635082630a82554a427cc372c0e09322a4d2210a9215e2369c261247a11041fa8403087a4ac42d5838508ce555c36b849321761bbc26a821d08da4fdc3438f1f06020af4131824504721b4c538884f1bfe33946dc91f12e15213e8628f590a1a08943a5875321d21c6c0618d8b277a213c7184a719b1e42e475290b114e24222369c6ef09aa087418090bb03f607e423686871b7a44c400595570dae124c36986ef0ada15c42b995e3246e4abca0b8021228a55646898f551eae38ec7a98a7182ba29c26dec90b1e6a166c5ce857104c636f279ac8350eaa089412290c49e3f555c36b86d31e3e024496a938500ca51e4aac9417142624d46e0cf352262376c6e08dd91ba60cbc6d64f1f8926431412692370ada471478f92611bb644c48044f1f9db214349ee874b0e9e442c8a6859b201e400c6f0937f1fd909868c68260909f3c7c0dd8db884c316ac1bd82610dde1aa442783830016240c33a93010abe4602980cafd0dde1aa435790ef060206560ca81cb1f5f0aa407a419585560652130c6ef0d521abc4278383001619cc33a868729d248f420183f504c246041808afd04c655849808fae84c34fdc37794e9070650fc00586a90cea213c57e86791206157c18082610dde1aa491e84030ce655849818fae909f1bbc35486730cf20e0c0058903232a4fdc987853d109e012c9a6484fa61e1bbc1c1800b120614ec29e8d1b24e2213a987c6ef29d21bbc35486af27ee19e41c1800b120651948ca8385268a002c131826f046a4c3c2a4534da85250fc4924d8b99f6362c672534594ce5afa987d38b255e53d4492814f07c20ea2981c687247a0fd4980cf3522613ebe7d78de2a4ab08ec92a52d19fd622cc8095255a7e602427d6c99b151e10d454a46cf8d9e3eb22bcc6cf0af105ce36781729f0b1b3c7c24f2f8d9e3cba458c6cf1161494636796f68f231b3c3c848738d9e21ca81ac6cf20690b4636782d0a49f1b3c9af52398d9e5bc22e7c6cf0b9d38ce3678e32a03f1b3c80f52378d9e5af2911c6cf2d0947e63679604a3bb1b3c9f451b38d9e54e28cec6cf2a11461636791dc8b0f1b3c2c3517f8d9e52122c0c6cf0b012e9e3678ba692931b3c4a4495f8d9e257a4b4c6cf12d10eae36783aa92671b3c499417b8d9e05ea3c0c6cf0f0144ae367947aa2471b3ca39511d8d9e576287cc6cf2a8d432e36795fc9cf31b3c8654e778d9e43e273ac6cf224539ce367948a8c9b1b3c3264e718d9e494243cc6cf10f139be367911c8dbb1b3c36e42098d9e0822736c06904ed39ae15182b11c9939a610a923699eb33d47474e3781ba4e72711c50d2d75366e17a956499e3083c10889be933f0b8c505495585de483a2b2c65f0aca1d8248fc21d10f517e65cc85f88fb7118c8c0478585f6101a3afc41b2761087e290821f0bd2562c281869f0d461502394c6872b291ab69939121233d12863008c7c84f30e0c23740d581aa39dc11e80d51cee4eac734827921d639bc03e8e790a26388c1248cf1094252f473582651c6e15cc2a9c3d726f1128673693ab1cd2035473b82791cea43ac737807d1cf215c4711824919e2014c0188513044a4de43a5874f2216453488a868d0396119c738941d086a1be213cc0d51cee366c8bf807d1cf24f9c3a9871b00fa39e413c8e6f0ebe001c2898f9e84f34eac734807d1cf209e47358d170d5909e673a93ab1cd21d3c8a6875310161d2c884807d1cf222cc73683f504f2104c25081cb0d1a4e0425f96391c6d128602a93ab1cd2119c73987291ce109e69d58e6907ea035473b83bd088503569d58e6900fa39e413c8cf11cea035473785531b364f9c459874b094239b488483f51a2e39ac2c9d12b2785154e06a8e6f1cea09e4678803100fa39e428993ab1cd2100c9ee874b0e9e1284884914d22364b2c27681cb0d1a44547368d1712aa57fc73540d584f233c4a29827900fa39e4678852b0b8a) (ReplayFast.packedGroup 6 0x74c28d4515848214541bc87ab10121e94885807d09922fa425f8c9b0d220f6c6338269184521063fb824b0066090415c807d048230045f48c048fef090403e8c7b18ea1414636842717a21f5423c94dd03a659b2125c00b0faa109c03e824104962f4463d8c7517661a342828c6d07f258943fb82b917e91fde26481ad038e07342618879100a442c3f088b52cb603c463844b380c60184420424b984a002c3ea807d0496330c5df87df180200fc4188c97015653740e381cd024a39c2125c24b00fa090401f8be91979092e03e82410fee2f0c01f84b3198e092c1598c548fef1fdc1204c25807e307a5f4c51517d1307e1208515084e01f45f18bdf17d34c5c9e248b5815602a445a4b8b806600f45d74831a83e58ea3fbd3c50fb320243d58372884f109c3eac24100fa329c65187d5193e4f144048831056e4e041558c5f1836221c61847d5a8da328a213c241084e143c3ea80392ca60de43d58809278a32b43ea8241084e00e428783790f5620249e287a522060adc1558c6318662194443830325e6307a273c4e71a411f563ea87d9084e090423487df18024f144048831056e4e0415580d517d2221c5f547df857209023eac7d5084e09043ef8c912cb61f9440393c5192d1f7e3ec87df0fed26de28f853d0ad51f7e68b87df10bf4a6c36594b08fbf01f473d842704820fd42658b8b0d1a1f7a3fbc3f5264a345c3ee47dfacaa32b23eec4952456124a3ecc42704821f64638946d18e91f6663a93c5101220c415b93810556316c60c888718591f561208427099a4efc3e18809278a31d426693bf0f8620249e287012cb632b415c84691801115626684cb136d109e03e8cbd00fa109c63d82410fb2322c22a8bc32a82331c28087d488ab01f42138c7b0fb2322c12084cd0996015422a839119361edc1fa87f9093a127c31a815d198e4c8c60247d980fa109c63d8d170fab326c22ac09b00fa109c63d8241099a13241ea87c30e022024b2d87dd1961109e213807d0482145401c8cbd09661f546638c9b0fbe322c22a87d919611f7e03e82410966331c265948d0f4a1eac88487f9066612745e186390e27092c62a4455899a132429d841b074e11545b0442780fa1c4c3ef8c7b0072109c6458cbd00fa0904259948d198e1e941e1910918491f7e03e824107620ef46458cc72a8232f2389c24109961c4c1d883bd077e217c5e287df0c6a12743f987f72212201c62e47df899a132c6448bc100aa0e443db87f908d21f7a5e2c4cd099630fc3db8c8d178a3222646c4cb0c6a4c4c24e9661190530fe26587010ff2596c24e8635195d217e6428cb91d222ef2389c2410a1e1334265871307860edc42f8bb318d601541c887bb0eaa526a42fc713076e090401c91570f56202461f803922ae1ea48a687a52212090438983c3099a132c1c7833309c221445df471384821334265871318ee00e4213915719121e943d49109229a0e3c270885119811c4e42f8241099632345d983b918d61c4c6394c8d8482514c26587530ff64f7c63947df9972132c3ef8c0298ff0ec41db8c7698d31bfc8ab485f884e090401c807d18d2217c6454c698072455c3d287ab2212202462ed313187f4f146434c2586662f0a5f2c4cd0992132cb168b7a884f090401c807d076e523421387ab198e20249e28cc0884f090401c807d291a12cc3d5842719792f2e9898333195e0f0c5dd4bc5872201545e047138c6a1c4c98948b598320f6c636480d899a132c3df910b0f661e94a2b83908967132c25946d98db24a6a37fd16b262512ce45a948c80fb09cc12084b304e201a413982410dfe203429183890e1a00ac03e82b7179901f6120851b048201f415b8c5c80fb1334264809b07aa1f1c38e9427057201f237fc27100d2090437f880d865a09c415b82b3187d1bfe29183890026496c64c8852896709c425982b718bd12ce13883f7080244442598bcd055e2f2a259c4b32cd9146e15b8c62896720343d2910b056e589c62e43bb8de21392120c241199659041dd8c250482099c66543bb98d232745f283bb178a3c7c1208ccb195212cc28d93b319923a4464644b3813212cc9d58c7e896731a464e83bb178a00b45f28f1f0482332c65484cd099658749ff8d170026005c0e58c8d24b64f6c1b080550dfe32cc25983d9197e14a40ae964727811bfeb1e80f90dfd31a678f8c6918fe09046658ca927fe072c1dd8bc5005a589c3e382670e3a309497a81bb19892f961208ccb1952100463f83f7193a10146348be487773b145f28ca90482332c1dd8c9d122a31a463f43bb9ea609046658ca9122a31fc1fb83bb210a33248a48be49ea758a46468241199632a448a8c7f1e6b4c4c88487a506e53c7e120806919953b1612096229d2358549894c698a321f5260ac3f91d21090612092cf18fd0cce26684cb2c65090612080310a260ccc5f293eb195243ac66484cd2212442c9e18c8d1a2e58ec64e4333848213342658333191a01549f396510e950cce65484cd1a2e0afc64e4241978a0ccc1208be51952305463f83f5198a22cc64e4c1584822f94817824127ce2f92199cbc504822f9419990d718fd0cce1208be5006e144c654930719920ccc64e8d17191a10e411d8c14887314b426684cb00be0894a2a8396866709045f284cd057f10e49df4241857e31fc65484031d1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc402803308d648c48c444f186d610fc21e885f06d610f43fb821d006611ac99284f122e51fde1b584c90fee10fc21e8b5710bf132c0d38b548fef1334265885f034e1fdc5bd485f806611ac26684c9099629045cb8b4b16fa448442f82e91629217e26684c900662d2c402837d0d8a079c913858d2b6e2e7a402c36b006611ac4028849899a13243ee841b034e2df42208b60834f52c436581a6900b0dac26684cb0fee2dec21f8b548fef0dac26684cb088210f45af45518066133426484cb08d64af48908b97087e2da21b6c03328561d7426684c9099611ac95e9121087a2e5a1b5c55117f605ec01984c909960dac653836d18be11ac64f83730f4a1f8422585cd2c26458a1b6cca302f606f426481bf06d90dae0bd8ca30aa22fec0de803306ea1eac404836b18be1fdc2358c9e8fef05ec0de83750f4a1f8401984c9099611349cf80f31862505c3ab83032282306a3ecc1bd02f600e46344551837a05ec2648ca3097f06ec1b6c7d90981092e2c08c7c830b14741fb857d04964c2432781850d3e39ca0d3c6c9034d05ee0de817b0aa20db425f87f7100a1334264839908821a445be480597ea13341cc8441151e06ec63a47f7897e154426684cb088210fc5bd4691833e1a7225fc17b06da2fd42a881bd0d2231d40dd84bf15011a462a8817b099a132410d81d7033e130e5b0843d16ad0db62a8817b06da520426684c90996086c0eb819f09860ec421f91af258e2e5a261c0330992132c5b484672cfe46ba1b6c1bd06da130a25fc4410d210db61fa80330a4a132426587f718022fe4233962717fe2ff43e187010ff22024225849d097e17341b647f787ea00cc233837b0d2206ec6568c97173658f2261c0330a4a06f4a0d87f707620ef4402846709862ebc5da8bbb18ae1402261c4c3100e3214420d64d1905201e19985950f6e593c65544c38066149426484cb17fe2fdc6018c0117fa0ccc9f087b70b9a1fe4404849d09860db6318836c900b06f43fb80330a4a506c0de83b10066133426484cb08ce20145d78bfd17fe2fdc40387e917d603cca0b80eb257a10fc5cb47f780661494a0d84c909960e242338015002e1fdc4028baf17fa2ffc4038beb0bd2505c14e92bd22422da2403c4cd099203f49cf87e90fca2fdc3e08d172c4e2fe2402c1bb196e2efcb268cac8fef00cc29284cd0992132c5418a85150e217c1d18d1711c515460bd81bd006613246378bfb0aa2328c0dd87f70d7e2a1a3fbc1bd194606ec01984cd09921fdc35f8a9c8fef06f465181bb0066132426583990d7e2a7a348c4cd09922a0c9268a868aa3154465145158a2a2ee22a8c1ad17f61a4440285508fbf0914623469180661f84b1e841c8a2b593420ec467193d05ee019841d037a1454019817b08da1a4463d851318ea04442f9837d099a079c35c93e711661d2c3a98c6d1016106cb24836b127e2cc45668b631816316c1ad94f104c61e6c694852f18321ddc17894491c760a2415d4691806e00cc290817b08da31d43488c6d08360fdc9849529203d1a46b1387c70e3a509cb384515837a05ec28a803308da0ee45d9945318fd1456019846d0e96442c28a8c6d0e9e45343a9880b0e36440c1dc8bb3005a31fc286869107ee31ec63a836b18b6098c60c8099173a4bd4394950e8d2300cc236874b2216145463693151832026463f83b9176614343a9871b22061d3c016869118f615cca87884f066a4bd4181868725c2316a348c41b00661484900930927f611ac8d1417b806605ec262c46d18d505ee019817b083b11b4637436b899206fc34984c482f700cc28286910a3a1f543dd875527ce31ec3ef8c6d07ee4c2434f86a70d46009c739966f06d656d420e817a8fab11541998c0b04862eca348c5050faa1a4463d47d58a0a31dc98987b710121f7c3ea8c6c8fbf1ed43e085148fab0fdc019852109924c2434386a718ea316c0df84c28d2331dc98987bb0eaa141ca4d4515899a0f6c9df8c1904ce31ea282c46d006514069898333178106f601981bd178e4eac2368bd0884f11ac019426b8bbe03f49c7424b8afa3cbcac441bd837a4eac5e841bd8066119c5ec963d0fca1f041258bd507b62f244038bdf099213040de8bcd2c7609ac5f1424b80662f742928bd707ea345ca0d8bad0b2a2f4a120c6ff235501f62bd8e6e8067109c28a824b178e01f45f180330faa09045ee8bdf0a0a2f5468b8bd32a8216545f085011759092e213807d0a2a2f8c120824b17b251b45ef45158a2a090434882b917fd1a4601986910a2a1f5403e82412a821f7c6008c0517ee141468b8bf88d2314543ea803321d6090415c8c028b2b132c0ae9647066514563ea8033080643ac02482410a2a0acc15b8c5318ca074c973851b819e05c40bb90f88a2b00cc3ea90eb08063a3428a851b0482174c26484cb0b2a1a449f08c848d2311145e2459580661f5403e82411a2e596c3f187f52cb2325465b85051979146e12085d300fa2f045de8bc30c6a596c3f0884927a62efa28ac0330a2a442423487d50066100c74690eb00fa09042658bbb196232bc9768c831a2e165228ac0330faa100c74690eb0e96092c5dd9453195d092e2348033849609043fb8033183e210428d8be90a2a1f5403e824129ba074c15b8c668a371fdc1258033183e21043ea807d0482330c4188c9729ba) (ReplayFast.packedGroup 6 0x31ca002c005024e08fc01e82b1176100f611f803d000a091c5e0403d824e06f401e94310f5e1d5428594c6800b090401c81e70156305409381bd000a057c3ef41e78482019c01c8041024e06f401e81e7191e20c40028ca702aa01a404841e7807209040de81e702aa0012120c001047e2ed409381bd000a057c1228c42847f049c0de815d000906f60938001007200cc0de8c6b19021494201941b176a119c42041bd837a08fc5d98127048a090a11fc1bd024e00cc11f8c770482194c121c2b118810906019817b18dd08fea29812702ba132c3a987fb093d06f60938039006614940f981bd076a14520dec0330072328c29284cd25fe1d8c0de8ca7191e5914a0e4127800200e401993ab024e2fec5fa8bf70a4a07ce1d88912824f4eac01c8033024e07340f980ab015250fc0bb8505116a31046368c190f8e15148b68303054650ac61641f3807207341214127a75607cc01c823f0016090413581c72256049a135d3ab047e00e4120824380664794282846b18de31c413687c30e0209ac1b68c2c848300e401980a50156029c73b846b099a132426584b7172e134c21e9324847f00e411f80c7287d08fe019823f08da31bc01c8047006611aca1b95ef18e230b43fb826c847f07cc01c81d3004e38ca0f9c001098a00ca0f3c3b900ce50920bdc51d0a764e4a078c00b25190016265940f06e50006002800101e205ec28091090f4a079c5dd9491195d079e213817b01e22e2c000850122121e941bc850b1972300c2ca8bc0830b459425d417b80020014019817b030a32bc2358c02830b3cd4078417b81e2090400083730f4a442422a823b182103c60bd8c7300660014638837d02f631bc0008c7726261ed43e0826d007222d40028c71001619740c28bf5096603c20c2c17b000a31c4639800118ee4c4c3db87f900721ed43e088b518de09b40c28c0b0a1a00ec21c41858072132c0f98bf5093e057c11f8c40800305ec0f3836b000209b43df87b30309000601c81e706d60fe413a800122121e9412187b50f821334264872d09b60f4a121d65d1935000601c81e706d60fe426684c909960ccc22a8391071e001c00084d906f21e9488583d5176e090c606436b83ce09d40bd8c6f194e14441ba83710f4a442422a8243181d09d60bd8039099a1324265840507fe31bc647827509b613641e990ff071d09d626684c909961cb44068391000e0f520f3c03303ce0dac2f38275194e0e5e034807d80fa1a9c1cb80270a6d01f627e933d00f90e5e797869f1cdd09d6019836b0bce00e41ed839704ea009c29b807d09ea14e499e89670d3e1b7203ec5370a3a4e3403e8502872f079c65e836b09960e5c5e18243182611543db87f9084e301424f815f0e250e5e0f38cbd072e0daa1edc36b03ce0f0c0348cbd17860e5e213859518090dae0f3800506d5079e124854b02f6001401981e718e231cc1becbb308d616545fa41e786ea001428881e706e21e948848bcb087e2f921bac17b18de2ee4288962b066507ce08386b123c9079e01c80b906fa1b140f381f30d722d644e387250b950dae01c8273196109b601c840507f231ecb1d8c6c82f700140bd81bd8066149401c8913083905ee019800502f60efc20e417b80660014236846717fa32ac2ca8bba800b00e4019844502f600142928ca108da100c5ff941b100e2ef2002c17b000a31ca0bdc0050072132c0bd87e30f661fd422a81bd04da31bc5fa8c0b0b2a2ecc24f9313008201940aa8c7707860242136c17b0fc61ecc01c80330a4a09b4875840328361402136c17b037a1f8c3d987e50f8200e45fd8595177209b41fe930726263292136c0391946133464783db283a306c1368ca6837b1f8c3d98005006611b40c2d3130faa31da0bdc005099a1324265963d04d61134225800901e6138c2e683970f761edc38387f9007200cc265849d02f62fd45fd8beb0a4a43ac2018c03283618f45d78bed14f64edc15e93bd17cd05ee019846d18de30b43ae85512855001626684c909960614226844b000a05ea0c2c4cd09961f8c38087b30f560e3c1c884d928ad05ee00484dd26c20e4201cc03909820dac26684c9098500e62788039098212fc1b5817b037a00cc3488c03030a30141ba87a52212118442f8bf688c300cc27880390d22300c28e84c1097e0dac20d952908a614ec2be846118791a462788039098212fc1b584cd09961bfc5fb81a708362d7a01cc691034e0dac01c843d098213342658b5e8d230dac01c843d098213342648b608afb13c40bd836f17ca11c201cc4c1097e0dac221841b0afa130401c8dc109e2132c9928b870d221f64548457d8992069c5ab44c1897e0dac26684cb087e11045f2884916f500e625f836b02f600cc260803907ee15f44b387a319820904643841b276252c49fd47a380660dac25f83f70afa259c8d781bd0992132c0dd8a93034e2a4201cc1bd02f600e42648cc3198e20146179430898312fc1b5817b006613240c28cc3100a130440487ab0f450616005818490bf0ccc22a8baf04862f9a37fc17b0a1606f401c86ff06f112fe0de84bf2c4e442c3d2837302f512fe278817b037a132464b84bf17f11f660de837d0d8a06ec0dc8c870fb25002402c4f1037a30140dd8cc28fef43dc13544f18066133426484cb0fee13c4402846b172e45cc3659188900b)) (q (ReplayFast.packedGroup 6 0x171e299824919dd14ce29982c91cc914ce2e38e6301ce08f471080532c2e1c3c38c80e71c8614ca2e3c50d0a563994b7485328a033994730850119de14ac6cc826504de38d47298595806215cc349884e8a0310cc2a585008afb17cc23945518d461b72298d3ab0a6239522a2c00b09d613d47a3453384ce38d2298c2491cc6143403492ff1b324b5c72c927d0a3709c429f4515877e142e9d58e5489fb399427e83f51cb222cc73044fd9cc6506c29281cb006e0efc9ee874b22164f4472c84fd1cbd14161328e348a030ed47328e5b1cae14046cc8e571cb651f473145019cc60994a208e3489fb152c2f984850c6a142468b83f51cae2d6c1df8cef00aa398434693bb0fce208c884914d101e4e04209859d1c6913c613785f3122d136e31a877a89b34dbc20a8eab0f6912262bb8baa85e7270488393ba85cb1154ae842c981ce144ca4d86f90ea6001c43b42c58a7e020a160d0a30d1e42920b3c0cd2911059650d82e51601046e10682f302cd020e1608a7702361ba416289ed1336085c1ae879b10aa1dfc0418a910c222a54540944f14ca4aac8c68a99164a153ca26889902c90b1608d86e90582020c5488215093604e407d835d21c217cc3cd81110fda4fc495442c194ee0bc408d4083950229dc041946f02361ba44f682f506ba1e7441f879f0fa2266c1cc8a8f01b211ec4698a951f5a05942d895f7239a5024a33817f0ae215342a7838b25da026c93887b50f6629943e087490cda1072142c97522ed05964cd8a950dd62a3c7d688e682372a5454b8a770dd6583c4f688d313362a0427e82e105f653ec532879b0f3e1e7409b877f0fa220fc08d926b058e0b1454885330c2e0e645478fad281246c4a3395f711ce15c4a77850718c1046e54b84fd05f629941418a6d023619e430284da82372a5c27e82fb14ca0a1cb0789ed152a29dc17094fb0f3e1f443cd87ed0e5e04dc4cd8a8111a62a6462881650b22163c08d82851cd20b0403b82c928ce1224547839915210b2629a925728121d020b2ca77112e5794547411b952e13f454a8c5115320bec532828314da0a04b0789ed14ee0b84a7d879d107e1e7c3e8879b0e5e04dc3cb899b150215a410a834911a216442c7811b02ca01d403c84f1059210fc1e583cd07360dfc3ed42c99336136454a4285952e583c4f68a7729f61e6c3bf81371502234c95582c9152218641cc92572599046e1438285152e583c4f68a7729f61e6c3bf813711a6057408d850125560b2424e86190fea1d22280c8d314ae1bac06b928f045217e444844fd952e2a544cd8a810ad2583c4f68a77042a0d2437888d12a0a560c3b992890c422a445888a6505d253ec3cd87970efe49ac14084632a7e29b4278d663030e090c06b8a5689230bfcae38443011e5414b5985692b06469423684910791138e37184e310aa1a5431f88690d825662271c6e3107a219c2e340838106583c54b4083810629da26ec37f1205020e17884dd292e01d44cd808309c62a3a26ec4dd09c70e6454044dd93362a5417088c70f3a20fc3cf87d10e460874374821702922a3c06c946701065024afb838b00ea2a049618dc92d25020e10b80d909ba239c43896cf0d6e1c7c54b87c9244a020a26ec4131f59136e1a18c2089b32a3c37594092bee46c4a33937d0a0e4c348ff93ba899b445c94944cb80c210c2264c2b3213d131624d8b5488bf117c305447f965e2d744e38b5515022d5c5a980d908fd130e009801b11620242260c0470a3657ba101c885040512fe01895aa896f032c026449f8a621c54986445585622832229ccdf1ad636144598d8081e7087444540058d4e00141a1942b239d00162f48343053e005429286a5000a134421e843f071100162f4834305360a7c00281270a4a0084a5f88650446066422940058d4a134413785250bd20d0c14f801504464d94b47802128fe11841bd86050d4a0a6c4329121003a557caac85af08aa0af408480f328561a8419493f70d0e10cca0d918d093e0b84a2584b7000a4f1c016926729664f54aee86d3109d001625b80051af6420478a90ad215e0d84260400586ca12fc6c18f5f1d3642d46d28eff000912fe1b28f19097e130c2608e2d26763c12261cd851a2a35ac28982308983369477f93bd0eb61c44405800f2c2e02ec26344bf9b023c5c77f861c896f12dc25f8e0f1c02382c7088dbf0a0e08c470644bf897e33642ad8cdc897f56b425f875b0f721c449cd8d9f061a368a25fd183229e37f225bcd95199e36dc6da81c51b61127e890955f0dae0b7491b856d04a6121c689849e896734e47ed8fff038a398224fd0031fbe34f40e28e64890f40148048ddb11663f9a230c1990711115629286a50d4211541de86052239115635284d088a7098c1f7896e88973e447fa4001800236e221cc001228d109e00086c6883b000461c43db8002121a1e9c0010d110df6000887486eb0004917437180021d0a1b6c001221d0dae0009414866700045f8427580024b6a136c001246509ae000873483eb00040fa424380021c0a120c0010e4d08fe000881c83cf000440c41bd80022052093c6a50d421b7204ec06324f500f67fa900f0b8a403201cd2d9013a53aa002c1bb0bf100060028000806714ec0a88452800b001401c92cf04e632f2000c005006631cc2928005000200e46428ca103e6) (q (ReplayFast.packedGroup 6 0x4f9429343e5a31607e48c8800b231a01a412f86050c123134903800506a244e431795ca86a3284c180800c84bf002c377806909ba11e20d1c2f51d461e64423879f0f2a1cf43748631041a11ec19d83e5031e12f4ac6887f2d5a471c920927f06a211142f985f50222044c1e780b908ea113c3f287c1277e104c3cb87870f3e002c22183b106fe0e0424a8873034622fc098824f04be4cc49028aae87cb0cec17a8ea30f3a20fc3cf87d10e461ba410681a708f62e345ab839916fa16c41f284332b6e172c4e9854d26fa21c48d8946701764bac87f961887cb069c5ab839916fa2e3417a8ea30f3e1f444e994670716223a1a8d23d034e0a5c17a8ea30f3e1cf415c96ac852f06b45a28b95250647543cf873d11122e3a0fec2970de20ef428f82470712005c2af876109f607f41de851f0712005cb4a41fd877a0a5c2af81fd08860a5c37883bd0a3e0e24123870d09ca005c3b084fb002a4ab423981f707ca11920fec3bd0a3e0a5c2af92b703fa0e2400b90eb0c0a4614737897514850a5e1de851f27222fcc0fe8389002643ac14b860b1292482490d4297848e0ef428f870d0712004c00b891f04a60486090800c83fb091c0fe83bd0a3e1c34006807d1419048615c84550241056e0ad815d200907f61de81fd0a02147c1de82670712005c27e853700fa570c326933d17e615ec13882ab1b524ae4378862506a20a5c47282b11ec914061de851f00fa1c34280864d05620482280c3bd03f913f61de807d2722187c9378673257225b461044f196a628940418b57165e271c5aa8b5d01b252a21eacd3907aa334a26dc4b521be1e0a18cc6dd0632448a24fcb57150212f45ae4489856a0adc0e543d58376020a184c2b321910a8623387dc805f00d40178cd48517590c24e427b811e45920d9d3d5292610d493341af8e361cac0dd8ea880af0efc006805708064b2c1844057835e003402b83bf049224546f0890b1bba376415c81210a4a506c6ed83f51baa06cc3a594c68367129c15041af835e003202bc00d00ae06be233830880b7055461b4057801a00d405c823b049209ec239852528360fd414588d7037606bc0d98ed90a260d9407c8c4f1d9e3fa429794c70ae2026c3a58ba30de61d1c2e185bf00ae016c2ed85d706f90a2e292941b07ea02e411d8915051630dc24383911fca3b247ea8513298e11f499c428b806a05541c88fe50a2603e414543918a2649f213dc00d04f60c2615c812084f7003448a803501721494a0d83f504f50a8688588c5283a11ec23e841327f2374a13dcde11fda400c80780f904f50a3e01a827b8376127a090c917024234fc00690110076245480b826f04c6378c79e81bb25e1067e0ee80828243402c48b800d02ba404413d901508e643ac6f181bb00ea06040cf828f05520482147c865068227aa13dc00d0a1a0aa407a847310ca221c1818f3d04e209bc80b8e3b1bc5067e00683bd076240547f0900b02ba561a006c50b033e3664730800d1cb609ec73288b31cb20fd40068e5b04f639940cf8d991cc20e444598e591a2e395c9f3874b22120a3c73184fd0b2633ba147c00d1cb609ec732819f1b3239841c888b31cb2345c72b836127ce1d2c87491090a2608f495a82491c42005467793ef0a6a453c147877127810a3e15e91030ae64bcc3a38303051e17341508e4084f7067c6cc8391001a396c13384011c6a09ec73183d51cb20c24a4d8517039601f603e860324dd0f56291930903fb09c40fe430986121d2a13dc391001a396cb0e80131c6a14c4677840128a61d2c884910b07aa09ec72c43d58a6233bc0068e5b0802345c9ed95ff1cad0e460068e5b072233bc9d58e55077a398c286800d1cb60ef41d88e631cae397c26d88168723003428a8e5a833f142c0068e5b0806067c96584f10395067e0cf8e59001a396c8758e630806398472f839107aa072c242863504e639943468e7b17290f560068e5b1cbe0ec472b83bf19de43ac73184671cba0f544e043918722003472d90eb1cc60ec472b852d1cbe0efc67783630a0e15c41ea89c125da397423d913d08ce39040e586350ba90f560068e5b21d6398c1df961519dd067e0068e5b21d6398c2018d170156395c0cf87eb07da13b4209941b2ad233ba0cfc00d1cb643ac73184031cc2067c96592ff039639943468e5f090a18d473d8b78833f003472d8d171cae43ac73183bf19de01540cf84132c2a203a0cfc0ab001a396c2018783033e397c1df8cef1a2e395c8758e6307de119c26d81ca872309cc732400da75639542998d99001a396421992530f0500369d58e55072210cc244851f001a10542fc8e56801b4eac72a800d1cba119c0e58e610a6636641c892ff1cca1a3428796750a6614046cc4391a756395424485331b320ecc72b84150a0a12249d58e550766395ca1a823d1c4100367308489275639542538e5f0b8e0f041d98cef1cae015420a847d0fd20e4400687b50f820f522e3d3ab1caa1224222851f0866171c2fcc53b2c2615aa2e3c3cf08665c4c460457d888a15f2282c7b50f8214069a08504891314cc6cc82732756395424485250a663e946cc44899cc614cc6cc93ab1caa1224280911a89134eac72a8e631cca141c2e285331b320ff472c8265279638d4416848921f633bc11d8ba11c4114ce2998cef0a6239942e3852b1cc5) (ReplayFast.packedGroup 6 0x3eea03dc0c501ca099c6ed803700f634dc06e82a104da0ed4b4e42a181ba031407282631f76099c6ed8221006e01ec69b826d00ce0a8404882b50b9e0032150c07b1a6e0114b4e426da00e40247ec93d704da3fca072c0e501ba1164136c2a12d3903966ed8f37018a401c07282711f7600dc9ee87530e360fb2072c0c5200e3fcc79b8ddb2876402206ec0dd1f9603947f980c5200e0d7c80485c504d90d7e03480d304e22cbc5ae83391f75039606e8fcb01ca146421f8413007e0de43d2910922160ddc7f393411e6e099c132900927a2376a072c0dd1f9600fc03d8d37088601a41e183b9201255fc8038fd904da03941bc852d0b7e15c43d788570e3a0d7c79b826504c6376c7dd833d26190d7e7e5803f06f21e9c87d87a50ae2215c1af8c4907ca5122072c0dd1f9609b4288803f06f21ea48a687a721f61e94884835f00f634dc6248fe701ca0ddc221859d07860ee479b90071fb215cc5ce852d0b7e1d1c1f2c3e50aad0dde03d8d370826106c7ec942322c109b6288803f06f21ea48a68b5922b63a2479b8fe70b3a10fc072c5111fe6031480383730b8a1e9c3d487d7229a10dc8ad953681bb01ec69b837728364c1c98283b501ba3fcc803923d24a6223c03494c912b6020c804821106ba17143cd8b870e5e475cb06959681bb03140349009200e3fcc005807b1a6e01141da8fd901ca121c925842b1db603741369382890f01ec69b83b51fb203140349009200e3fcc3c180ab011209b600585c5273a564c00640e580f634dc1da8fd9018a401c7f98069201251f46ed40c5a25e01ee03d80e5200e0ddc01880c52d3a244c6cb92ff047a3fcc7f39009200a3b342b88513044a4de4427874b0d1a442c80584671ffa507421a943c818b5a74062900900f6099479b857301ca401c28983bd076608f47f98fd90aa63b32062c27300f709b4034826d04e203948038ddb047a3b342438ff300f603148bd8fca890f376c01680e5200e09b41ed8fcb27521d4c38d82711f76099c79b8ddb07db5114802426d9bb6039480390092d3a09b41648ff287b710040fe426d854207f203dcddb1fe603147e580e700a63f9c45b807b0e3600343a9936d0a2e11b480540e59892121c80483ed0916123c2e185bf2d3a0ec47ec826d1bb600b4296805506c2141ca2994d90ef6561c3a580e301ca4424976861102720f6c42c81e7253a15bc2e8426d87da122cb4e83b11fb201541b084870866402462480b904ca3cdc018945329b2561c2b9874b04264424b0f93c325da036409c826c891f5a7424583ed07621d147ec448b890e40247f985c528a61d3487d937309c24de21f6c48720120ddc1f68ff3006214aca298ddb0ea61d3c3d6914d22ae4f2c7e587631fcd0fb603a848707da0ddcb4e89130542376c38689c70302038c5978acb16b2289413f912d29f5121e8b384591fe6039c13395a11e6d1166b4e806927fe003413882b51f750fb62a5856287cb183c33285f50dc206f4a4e42a187ea100c243429787ea07f20edc2b522a60726236800c8347144c7e8419b8392073c1044149a55a0fb493b84d30772122c89084d50d9645cc180839904be49dc0a4912109aa1b7c3659173092e2914098819b0be6069c0ed85a701060f9414b81a3168229fc5a341dba4ee0fb422c848f0292448415084d50d9645cc24b8a4503fe002ca76849521ca098c0ed4495a5ce5542247d27704be069c1cc935707d507ae50c8a39130e4df4519419b82220fb426983b924ee07aa0a4c48f033605240a183008293123c0cd832907da134c1dc800b0742097c18088e50292191cb3b93ad12ad123e269927722420fb41dc848b88d607ae95f81ea83370fb426983b924ee447c0cd912108d607aa0cdc3ed09a60ee488f800b074249dc245848f03364e740f5448f865248a45d281da89170ca412f848b08d61d7426a86cb0d92125c0ff832311c9122e1f684d30772447c93b81ea8347068c5c98b83082e276222cc3b109a50fb63ee92c90292002c938950324ee097c1cc846b091e134c9568433235a0d44a8c8075089e33f404142a18542134a0f5c25f03d6086c95b91af115e1b2c61383ed08ce179c8d683c907422e9425b951a87db494c150c7dd076211c20f5c25f12b6314404185f3034e0e641509613255a188c21981f90932125c1c583a127ca1114a8b82e107ca498c3e581eb0f3e3ea45a38e3f168107ae2d880830e7a1f4420c946703d65c4494042a184be314404185f3034e0e64129935707d60f9408c80d506a200341a3950124e2448430591ad07160e84222846708b213cc93187cb079a16c41508433277200a4ab3823901a253d420c82810f9a1ddc15d43e5943228f44518a36854302e4150826f20410a86a96937d2e21097e8c581f923220fb412f86050542463415683e524e20c041298069001618246269207000a578c2b686870076213c49a444f84a6046450c8a3b130e238451942a1855a0fb4150847108b2462c0fc919104be01a40058609189a481caf181fb03ee48f437783990772122c1d091dd0dba160c13780b7277200a2150d18b03f246441f6825f247a0ec415043ed855a462c0fc9191001646349fb81a7073201a4a1f862707da113c304846b2bc6313424b92070dae11d6131858a889f462c0fc9191001648f4377839900d2240c8ca837f0932)))) (q (q (ReplayFast.packedGroup 6 0x2f42c89186811b28ec2828083144a107451e88b90a1628648ea879f0f2a1314519839909a2134c36486cd03ee07ec1ce842d085e0f3c1cd91c7146e12e41f383d908ba0dfc45e851b0a9602341e6451b883a28f450c91d5147628d4308879b10aa2c92262c4131432107451e8a391176261cacb84c48a1714140418a25083a28f451c88bb086610fc4c38a331432131606c85b10dc60d248ea88e7281256ec0bf879f0f2e153c2a6858f017a1f4420c93590e1619843a386670c1e06f21e9c54b098a0f4a282ca19130e06b451c841d147a1b8c10b89f901ae0ce4aed879f0e461f442828a332b2e57c4a0591b08a0b289426dc43f24a513163068656883b131451d8a1914724fdc041833723761e7441f87970ed21e7c39189870dd61a1c4fc85b3109645746e192df083a200c7948573057a153c2a6859b22a24a12262c4c514490cb600b832c898b034c45c84b3ad9a392220ec5b301ae286410b834914761ba445d8a451416231c94795ed02fe10743cf8797013215d40168769109608a403f86f70e1604ecb0f81f4886f057400642c5898a2d6a0b9cfdd0c6a3f82052d61303fa02940b9848508ce14948bb801704ca136c162843f22650b160058393203105ceb0981fd014a4a2421f83bf090a11b41d8846703024adc041843700f6003429f84b3065206ec4a081ea81534a2421b40a788ce3fc2052c0a503fa584a052c4850a4a0e2400a8605260a11b40c092cb22ee4adc94492ad010629ec21b81f7062214fa00bc523014a24540fe806912261c341c48013002e029c95b80830152436c94484370a3502a660380a7814e034c88c40a7814a245403485230712005c00990db298a09c403485230e1a02944898da90589029691e852300d255dc429827104e61c340ee80831c0a4b14a5640918a2e144c8554041ac4a0924139817300821974054824526523fac8098fcf1e724ea4041874b0e9e440c8a6826f27123efa020c65d014e0294054931f260e0244020824504763fdc7f58fdd1e72312c7684041a63e01041da8c17186e142c101888282e7141432e80a9014a029c299826f04e605cc29845338a0a197496a80690152091413785318a1a020c9d595511f8a3ccc7e88a7d06060cf4452409180820242282c2450cba1414442943e8a0b14140064515a02e0ae4006450b8cba30dc05280a702e5024674683bf00ae05cc0484505856a13f6137808689cb003415a8fc0896f035c10b86eb2bb653c43cb854b0ed25adc126448fa9820bbc1788a4a890f2c64243448b849e23e2173c2e705e22aa2173caa305ce2b1a243cb0305ce2d42230c263225110de9078955133d10a697a87291739096e12d832087cb0c247b642bf807e00dc6f74033876600ca0f6c17102ee08220b7c6ed03da1b7204ec16f01390696a7985b90b76118a0a6c60126ca39ba092c6e52a225aaa087c18d24e903969c891ac810f09141248087090a11b407283bf2c1e4a249c28a7b07d90396b0980878916021c12480e508da24b4087837b077e04941da84692c1a434c3ee81b2824b53545c8410f824a0394245810f24f5049624580e508da043c031806500c2189c86691af04361b2c94b9442821f009c042928d0b9e3a1413b40e5810e011407283b500ce245c2338dfb01210396087804501ca0e24292891681cb035404383bf011e121c072888f0365043e02289170a4a0dec08784610c15043e2f483ec810f05341df9253010e0ed41bf837b008a009c247810f0d7e58949ec8e6c81cb0ed41df83c1091640fc827905125fa40a2043c14d06fe0ed41df837b008a009c2368469010e039409294ff2dde4be42dc812f2a1a4f643f58e6c824b009c022814d077e0ed41bf846d08d203941bd8125020a4e0c98e8e6c81cb10a476d81052635021e043812301ca3b6a0a6c045004e139415f930509da13bc2928437096e048c0a68e7502f2542c0d281a911360fc41f244b7857e4c14292848e886f0afc98284ed09ca12dc21b8e8d284a4c8496a83e5147e0fc221bc2bf260a1494272848b091e11a498284ed008a024496a83e507e24af490d42bf886e122c25b83f509ca0f9402280910806104c15f824509fa3f0428282b320bd141623685018562035221bc4b70806091421b44fd88060554245802704ee173c06a8035035e1d4c9f342bfa0ae37a415f903689cb139425b843d283513ce82d8deb207222cc82a44e58a4a123c3668045231246bc93444dd83f6582a25bd60d096d132e289935c896f009c0229385186e5034b774495810a0392247c245122d122e02280270a46245403492ff25ae122c4868267048a02441e193a7085a5c1ca8f93648917092403492d725fe2454133848b208640c47a0850d0aee3794820949b24fa1d2c702910b08d24dfc81e448b84ce09240348ed50b464b5c97f89150a46011401396132c1a1344122823b099a30dc4a8956b125a0064586846d08ce17340068fbd1f72373c7da88131e6110ae44a882c821f53e421585e70bd2043a243c2b11f6d11663c88276886f10dc2368b06886f373c1598dec87db0354158957487cb019c26543c3829a1fba1dcc26b0ede09f21bbce8f19ea566a1afc69f0aa10a8623680d484db077467b808283b7517c880837281cb22c494640dd828e5282062c6cb0da21b5c94a912280f701ecb4e826f03b6) (ReplayFast.packedGroup 6 0x28b2243c00b00fa192432785ff0332160420743d58dca0d6c3ce883f29e243b42d889fa85c72934a788a04835715a4221416584f610f4054410fac26128428e807d0ad2157c2fd8165256e08f42e3848707aa445c13d854b021e085c1718a6329e227ca0b2c0271f09043e2b4823d0942171c13d8a070c9e19242c085870bf6121c1ea911700fa152c51192b70dc627a40b2878f108617d42e5810f0b5e151450a4165a56e169c39180a9087a059406c81aa8943009c25045fb87aa091c2af823d0c9209ec28e866d2a2617ea336c3d5047a15a413d85fb0b8f161c123851d11b65aa40ff920d1209121e1ea855f047a15a413d8649048e147450888db2d52544c0ff89050b0e48321eac247049215a413d854b07aa121c219967d145a285c4c2940901ce289c054923d249a2a6a243c2470abe01f4324827b090e287c4c78a0101ae4aec52686e502fe158405c85af230a09da2b0c0d71e8a05fc2e38796890f15a413d854b142e26144fb82172a690e7e1ea843700f509eeb07827b231a039213dc66d08da463413d42e78c26199a13dc5690cda04a400582470a3a158413d945b05ce098c53742e78cda15a428e8129048e09eca2d839f047a092433e860b0f6211ac8cb821d24ee5834a968433076e076c243876b096e0b9a1cfc5690cda091c1cf824704f604a428e867d8c1623942f2832283b701ec7dc8f651f62076c7d9467b88c61604913466d848e2f3a333d56327324e52130c61104c1198693393d52966502421f94928cbb0774b4881d908e20ecc03980270092240232dc007017d194eac08a128a33085c108899c89f303642d8910d2399105667982a91a3910162d986e70b950ffe03d8b1b07aa0ecc697846d001a01a469e823d1a02144ca63874b22120c3428c43d587fe0f540fe8b1a87ab0ffc58d846d2596003492983d487ff194c20283ff08da003469c84151b2e334c0dd807b0302584c28e861f17e615ac27c846710e6494c930441587fe1014698846d0ca634cc28e807b0302196c30f856b1a5e209c20a8b65144e144424d8b5e8cb7194cb094405880a0dec696440580d2194c1b784048ca7194c1ffc3ff19a634b403e90d71a79194e1fa8d390ca634c232cc03711a91446b09861f111d101620883ff9a5a0ffc20283f91a7a34e4698851104de09946958d0b056a1a4c35d88a5001a416468c43ff87fe09cc20443ff87fe34f469685111a720dcc3d4914d231e34ac3498b9d04ca342a329c46d21d60034669828f0a33119c69a424b8bce092a147c0f9051d068e28c81a28b6b0d0c90441c181c607021b3c9770cb65a7c0b7919486b31cbc3f6885500ab1744a5180550b690a0e0c682ef04220cdc09b828323f60d6435986b506ce043a2fac6b30d7a172a2dac6e506921914a7080fb0c2214249b5852d0bea207c87d91090e8e199c40785b5047d193691c89308c47071cac684a72405037e06f8e371f290b2e31194f90a8e0b2c33e4623a19e25ca2f1d0691dde50cc6ac432d865a21f488885ab0bc5187e28f83b32ba9187633a86730cb1027e3c4809e8c3310d4438460fa7220a94a7c4601808a5c122fcd31122ca257a03ec27100d201f4072864f0c924cdc013855f048e14743b045f195fa00e4aa8407d8b5601f22eac1df10ca535c8fe44b380d212ca2e8c2152a5e4e522e7c79f096e1c8c92f45c78ed2254c13e45bb8c3e17c2282c1430a0916e64d988df086a16222c9c67b0cfe29c22c1d38524f6494418943c18782386c12490c3048a158c11d8d291e490f062c18245078208ec79282490aea430c85e90170ac612149b88b5b103e100c1fe910921564254a1a908b0b17583461b4583a75641f21e0c08f078241f401f90f523ea0f049d4907c8783091480b8c37078242f42b1908b218615d49dd881f22120ac40e5823b1e4a0c3485945758a2656c22b7c921123910ee19292ef13c10c3e0cd8626854b14ec9c642198a724e320eacb7505ea2cda0e9d2e527cd07361238f7a832b065415982a481e7459486e80f2838f4754a6691c6818f08e406381d3004e07340948047256e135436586c904ca4a540e38301124a38cc7958a68838f011c06381d3004e073426a86cb24a6033412281d508860ec423686c904ca4a549fb8273048e4adc0e3812902220b841808469124a0fbca1485cd04322cb4187850d123210ec3b68635102e354a21dc9231e7e495c2bb857320750c3e772902d20ba416c81c904b21fa415210ccf19165a352c827830f1dc1075695b80c703a6009c0e68129008e48a4719939d060253fc9d1417da0463b5c2aa8d40819704a410c817d0ffe032c0ea440b9cf252e411b43e187c210ec2054563a546206c03d44d99f6e34ac7da8f311f7e13647d94553929203922a8c3092275043e198810e8a8b1a0447a4537867a2222299c51322b514c631086ce84b71a0412d451b800a516a25fc03f097d142e10a8d9a898b100c7464025804a309a22ec2f90a8910be0d68e3e885b0d847cd441d861257321f3c027129d0f66110924e854b072c07a82a5032907ae0fc82052365007e184801e815307ac1708a2507b215a405443d984a607aa1e9c5f30dc60f4a1cec28129cd07ae0f58a252bca02320f5c41d147a14140418a1923aa1e7c3e8833b011a261c3188a390dc628ccacb81eb11ce225ca0494670737)) (q (ReplayFast.packedGroup 6 0x236064806f008e008c0bd83bd048e01a413d823d29ae284c0d1824907fe03ac072846b06a205749d5944d23e501be064802301ca01a4035827b0a3a011c11e82470a9601bc067933f14260232067d45b241250aa037c02301920ef42388441019e01ac13d8249048e01bca2e9383039901be02380c900d201ac417806e819f1474023823d004609ec03580c927ee039401382470a96033c04640e5819201a403580e5241201ac064806901ca4884123807b008e08f413d8a1305b20b740a5941681cb091c03d806b004e09ec28e804702a1032612380c900f6011c13d91c48193011c13d80c9161a011c28e823d048e0392064c167008e147411e82470192039646d81f9231603920b3c04727ee0392064c167048e09ec011824907fe011c21985f30a9603240b081ab16ea2ce4a0385b315a906ae123802304920ffc0b0804702f62fcc0358027086614742f9854b093606ac599846b10e506ae33382e70d82501c585416784f6092402385f30a960884064ca17145e2824ad182e680d7011c28e851b004605ec11e827b048e152c035846b267e1f74509807b011a011c2a9408d88821982035c06b008e02349fb821b02920392046c247047a01aca6b802304f6023422080a90492011c12382ed00f610dc1ff408d8016091c28e8047047a01aca6b827b004609240bd85f317e6252436c808d035501ae023851d004601ac1de856b129246a2046cb0d044101ae023851d0a3609ec0118433047a091c03581b927ee2524156808d087e4cfc17793ab06a2020c227865500f5023613d80470a3a146c4a482ad275652cc7c5406b808e147428d832904f6008c1248433047a091c2f9854b00d627d45108a1f069e071420286e70b660db441e88550b0a4cfc509406b80d6530c4be898f28064564794406b842e023425b91e713fa01ac501408d891e292c0e2866680df179c8d640298016578a011d23d0492002c0b380470046147403780290a36182c13183472a3e07fc4b9406f848e0ffc03d8029008e09ec137806f02ba0034236918f23d23024073926680df00a4011804704f617cc0378a4b13e2293c5108fa90f32211c43f8a4901521afc8c7406f805209bc123807b0192008c023851d0a360ca411e827b0be6152c03786e7038a18fc42d87a11f2e0234a5941c58c1a0b6449b406f93de291c1308a1e80d718443334023808e039412480470a3a00a428d8023047a01ac037861f08ce0e0423694811f2a01cc005893c80df09bc014406b805209bc00583c70052008c03581b9033601bc9ce41b9808e14748b4406b80d64e747ca4029a4a600a40138167808e09ec123851d02a308f4067d45b26ae194a014c15104ca011c01482472aa223948b791ac8053054401180470a3a119c30f8027009206e4067816708da5a440ec8249047a197403981f708be00a2067c049004e008c023827b048e1474067837b17e608f40e241b9a4a6091c03d824907fe11b4006815d008e0544024827b0be606e41bd86bf035506e601180ce82a306e40a8846d049209ec12381cd83ba02a413680830a7e058c6f341518372011c123851d02a2494ca2d84d309a207dc364832314fa55420a8c27b037205420e2d2d3161906e60dc837b019106e603e84108193011c072408d80d246da011c08d04f6092401183c706f603240a8c047048e08f40a68a448047011c0728021004614740239391047a2fcc064827b048e054488e8679053e194a0a8c27b0192011c4a4851d047a2fcc01182471426560486889048193091c13d824907fe02340118021002605441e3846706f603220a8d253247a023413d8249008e14742f9854b0ad614e40a8822113d6285c51781ab0422199c94d861114510546236846b02a106ae4f58a2d1456285c5188211035624ec74c8a7e83572a6c5158a17146206e40dd812482a309ec0b28470819301ec23684d1001a1b340ae96ef2b2e3f5c0e28ff0811b091c023861f0a7601f40d5824907fe14740a8856b04f6023406483e0811b01ec0108013011a494c0ae812f001906ae023851d0a76054413d824700460fa411e85030bd2194a0a8c047003611440e6807d0c3e09241c5827b048e152c0a883ff23d201ec0b2800d02ba565c8bc841082cb00840099253025d05462c485b91366237c2d894670f9220e42e586df09a1053626884d30d9655b2023c0470866193c268410f8546392a023c1650016043c2af823d049215a403e86490c9e09ec123851d0aca16040d5814d008e0ddc0a88471070a1ef457e8221848e0e7a0a8d0eb08e1011e32782470c92157c2b28605047a15a403e827b08da19ec13780c9019a011c2e38627122217c20a6c1ab0c9e192400582470abe15942c0860502ca043c124856904f6147411088e304964adc1a38285029a0544278424b80fa09dc95b95ee844318140058569048e147411083768357193c324800b048e157c2b285810c0a0594087823d049215a403e851d08ce11ac1bb81ab0443110c0a692b712ea0d1c472856e8357103c13780cd0ade175412d88e482cb157c324864f048e08842c38564821f043cb09826f256e157c2b486490c9e09ec123851d0a9605940d5800b255a07dc24382e30b26228412584b885c710cc19485f305c6287c51189e9143a286c3718669097a16c441d42e38b4e10cc19482e307aa) (q (ReplayFast.packedGroup 6 0x8943a7914d0ea61c443a5839f06ee410c7a1910b1a9e08e47df83b920724d048af84350102058c82743b984723efc6a783fd0f06032c827816301510e7e82182c91bd50e061328f42802f0e0419680871a9e00b47df801707f6100481c904301ce099c7a18577120e0ac415982d906060354a15905c870309cc6f540b5810e0dda04dcdeb0222416c9f3874b0e9e44248a683810866026c1cf8f430386021c68b80b51a9e40b4209846d27824174270885120a90e7e9f3874f229a435c811846d20ba4e0482a4381a08637ac82d8377010e0b246a74377a756408a0e1d0d72045026e9f3874f229a1d4c38d874b2216144c01b90391166026c2b893cf261a4efc8af859b2c32083c0c785b103861cec87642cb811608740428ba68447149428d4071a7560ddc6d0807105723822038c0471c0e0ddc6d082a9056a371c6f285e9044637bc29283771b4200ec28d84670c623a54a5f86c326920ac4294852d1b66375c23183d91bee01c4a25919f0ca2192c2c082ca86ef37bc2368e0903560adc6f241d781ae2b4a071c0b901c6075c0c381f486cf085c06b85cf06b50d461a783b8860b083c10b8a7485db13dc11a8b0483e307c40cc801683e307c41c2801683e309c42918267086601a4b06910505da092461b823b010e07c4b1b843a85db09c4291826700d20e2417684cd0866584c2d1910525fe214c005832d060a12b4178835100fa4e444db956b1c290d4621984d92d2e0cec4cc4305865a581c152824c85db10cc03485230712584cb0692ff10a6002c19697130c02183c133824d0a8e4c9c8e580191ec2547a171c401002d0b6616c832d05c609c41f642d988da0b62173c3ed05c70abc16dc2b500190b6619687168583145c2ba42bf9f323a4a09ac133026a003a156c18d03e90a6e104819b2df20b7a13dc4f70a7a5042130c34711ca035212dc9f50232294a125d0e70672476a036c03929d64b64036929684432bf4aa841d9a12242dc4598e12837337e483f88b32105068e0548119010502469448625008e4ae2035c1ab004611b486981a308da0cb42348221048e06e40358f131e163c3c78485d31a4221343aa824528a63422035c46d065a068c2348221037209142368247034611a4110832d05c20244357806b00a600c49b6874d21f607648798e231742273c37385b30ac22cea110c32d208e411476e9041207a143c34685d3048e411cb8190430bfa218a0ecc2b7215106e646c82c0834708e40d141ab835608e401181ab037201ec23684c8837311b411c81b9047a40ca0e9c51f0ad506e611c81b92c1a134426992530d9607e453382db264d06e6b06846908da08ec194823d090a0f2c26884d324a6223c0a8923d0b4e2ce436f86c903ee2d944e68b75237212e48fb847e8357008c0dc846d03a63c4c0d582b31d9506ae0d581d31e1e11b47898635065a3c442348f090ba609bc6d993e70ea220dc9e98f0c83a7074c0ec863504e243cc234822104de091466d8d711aee4f9c2e98751106e4f4c6ba422188d20acc1378ff11fea375c7fc81c58ba607120ecc1d308da06ac110903303b108862aa82451af1076623681d304de34a470441d388da06ac0ec832d03a507660d590a708da42a4131826f1eba381c9f3874f229a4e0485041d3a1520acc7fb41b9804606e4236909e8373008c0dc88ab08d20cb40d5804b020a426c7859097213a142429781d3025e59e484c81ad1c061a341838037211a48747ad8315268d074e284815502f251346b941c583a64f4a0dcc2b300f506aeb06824700962c7c0a684d124a648f461d88c8834711b4869417b86f607c2011c17b1e9609946f782632036008c83481a303564bea0d1c17b1e96099413181c520c24d1c18181d9004641a40dc906b1bde4f9c3a7914d0b32170c2df81a30356406a0d1c1b920d605ec7a582651bde4f9c3a887930e9643a4131901b00460cfc1578fc70ac2068c11c85e283b305ec7a582630372076483541c5837241ac0bd8f4b04ca37bc459906683470abc1228fc68047008c8368247034506e60bd82671e9505ee0bd906b037209c480d41b982f641ac196824a835706fc833417b8356406c12581b902f506ae0d5851304de37bc15f914a837308846f781b9038a092e1578fc6838b07141108def04de406c125906d008e41a4a29874b21d208e477793bd057a1d741538f88849708846f7826f056e406a110c0310356144c8a541d98442406a0e2c1c51ab239f40d581d920d2514c3a5910325e637bc0dc8e7d03b241a40e28d5928a61d3c8a6828d04431a4c83341d9804608820e2c2451cfa0ac47e341ab83b241b40d181c5035637bc181824b020a01bc17c9272849739f40ec8221857241b20ecc1c50606144c023942b0bd241a473e803b03b23f1ca25829b1dde0af4112874b21d24ef40bd41d9838a0c0ca1582b11cf907160d58def1f120c140dcc26f203506ae18193e70ea61d3c38d914d0356026401b92e3051906ae05c848a83470acc7e3417b848a35620b3c64728b24d94ad9415189a21374269414b89a2134c365953081cb09cc6e882671e6609c47d880e5056e50bc7e980471f9d03963a9871b006e51147e640cf85620a8c72740c98dda0d9a046c6dd084a12ea037c0c72a2901ae15b8d78808f011c0378023019201a4035817b2a0646b404692210925) (ReplayFast.packedGroup 6 0xfee005890287e7002c9ce43ed801655aa1f4c00b12710f8e005958087c3002c47f43d5801653fa1e5c00b12fd0f1e00592228777002c47e43b9801658821d5c00b296d02ce00580b2873f002c969437780163dc21b4c00b1ec10d7e00585a486b3002c4a1434b801625c2182c00b0f010b1e00596cc855b002c1b4401980160062150c00b292909b60058c7c841b002c23141e5801615720ebc00b26c90756005887a838b002c28141c38d36500a0d8cfeb0b8a3fb20c2c34b0559031e06383ba819f033c49a417f88da015a05fc521250e4d941af402f817e06c46a0802f05c63542017c1b11a82061466a817f002e02fc2838d4d03860fd46a28571005e07146a9868d0b3620ac234910b26fe35220e2c1b11a8211b4017c18501aa00bc67b80bf036235040e183f51a8a15c466a8d4d261a1c5438e910b106a4dfc4288d4908ce354a0e1c18519aa35340bf801703623504136846d1a96354c31a8469038a35220d8c18502fe005c0c487530f5a079466a418584e635440d881c31aa60ae406a8185070234aa0e1c1d51a82352c0bf80170a1a02fc23692cb01aa0ec423394c71a8614046a4874b08fa34ac88486fd0385075613992cf1aa1070e11c8d02836302fc20192cf1a8102fe05f817f82fe091c69540bf8362099400b8d47038602fc66a41b18362070e9d58d408363351c0d881f11aa106c66868d470ae606c400b850d0b8a165c41a8755298e0a820d8c0170a1a34342b98d470b8a165c41690fb1aa6563c31a8d4a817f14ac0f880370172021c6a880e703121bd43a980070e3602fa0cfc03101ce196c7cf41898a1a514ca4d8cd4830b0acc6a9417f8566011c6a9416fa02e0aac7ba4157930a126c4e441139f2e0d5410b89cc8197084c1828143142d031e023951680ab2d640658b75018e2a2459b811316ee4634aae8ea30f3e28b4377821100aa2dbc0c7954f069206644e584d1086610f40ab8b6301b205fc0fa80b9027204dc2d5840f16d62c2ca1f862724e20fcc1d5415781962dd40638a89166e044c5bb918d2aba3a8c3cf8723145a084402a8b6f031e553c1a48945086610f45b180d910e205fc0fa80790176055c0ac81350b5620cc2cc8e9c82272cdc0638a890422032c5ba805516de12f419d85f70249031e4e580cb16ea2cdc0a18a2d042a55749ca879f0e46494c21980c710e2044c5b140c7928a032c5ba8b37028628b4aae9253086608549ca879f00aa2dbc0d6954f069201e403b80c702b22d6421e8b6301b205fc0fa809703265012063d253018e044e21e8b58818f050c516894501962dd459b93f716ee55740718b6b24a610cc10a93950f3e1f4410d954f06922d8c06c817f018e438409892c9071647b456940e3842a070c9ca40cba56e01545b7960f145a2cdc0658b770226038c5b140cb801618145ac80c9065a3924a9e825080ab2d644e5924d16c603640cf8a89041e05bc5bb8b3716421b948ea80550f3e4624b0696990e461f4436491e310e202e403a818501960f3c25d840f096a11a48b84185865a16a480e818482df05bc2d5882e82df069c5b5800b065206245bb8677033246340d88e490c0a0cb44bb816e836328b409c8b3716ea5574aa7849b01f6142c87085f30f360444a90847683130ca44e5819f249a2d8c3438b370dca576c3cf87d100aa5a641a391bd079e032e90b8ad280ab272c0cf8b370dca576c3cf872306922a24107924d16c603640d38b6b128a002c51681d50272015406586312c264ab40fa8871017602f40fb818d031206c403b86f30f622ca43d2881f237a07942ac83f507c631f483b419f9396069c5b593f702864adc5bb819f065207565ba86e1145a084c4a28b372aba576c0e1c79b0f420d620cfc0cd2489044e544820d097a063c3728055067647543cf89cb0e46036491d887102ae48d2071c05513960854372868716420d6c3cf872315121e545ac81d701de01dc06580bd0e7a104c9268b6f238e188c25e96ad0226265a065c0550dca1a1c59089cb16b2478c06580d916c501560718687251610cc10a86e516420d6c3cd88550fda1cbc3d08945034e2dacb098b7503aa0152071c433042a1b943438b2106b61e7c3ca8a890172038c5b791c70c460f3c2c6840d16b1038e21989cb01ce038cb098b7481c71a1c59087fd034e2daa065c687249a4a2a063c11102ae038a05ac51b2d4e29ea040c1370c2e06f42ee82c6804f05440d94017816a3efc196905b004e070c01380b9016a3efc1968081002e0fd42794017818e009c05c8016818f035401380b9033d009e6f580b51f7e009c04083f9018e03548278377010e1e0c6a7815d019602a2063c0c72d8d009e05a8fbf01024eac8118403004e03541c0c0c70981009e08893ab2046021c04084031a9e413c0ae80a922e231e498f802705724172013d05501024eac811904f0092100c81c80270a4a119c0f9904b1ede5a4c81684a708fa2e120cfcea7033d02d628080b5002f026c00b8376816b09cc82d92cf204611b4159905c810302d4821808120b607c41bb40819a9e410c2c68513073e02041268d4f1dca014c1bb8513006208943a9871107021e0c063904f273603521c0c5130102353c01882250e9e453481c915f0e96442c7729043287a10d49a08380873f37ac04d80e725420302040cd4f073e09942898d4f0062))))) (q (q (q (ReplayFast.packedGroup 6 0x598c23582608277579459740ef8abe188432f402d965e00b4890844524e20e2c1cc8b3d01de020c4df81a704be2d045a3958d10021f3ca338b4281df00b49389253235e1b3436481430436054c597806902922a841d083b708f204b41f983052d06149c156402d925626fc57f8abd01ae04ec0d6814327ee14145a38213026e2cbc1cc8b3d2992256c2db813d168a291430985a10452069c1488b410e3e19a407680ef0666025c0168191280904f695b813b968604ec6de94c8827704ec12f8b2e8277020c09d81a701062d040c7952d137e2af406b8aff18a20dc4b0780a882772d1414e8aff0c26256c5a38abd0b660d343348427047e1c8409d822d165d04ee4df80d9069a24ac678818f0c3203b4120836b005a02ec09e813a853b069c5a04291834e2d045a18aff069a4adc9fb8b45168e256c3098669037a2cbc2d8822d87322cf20c8c19103262c745d48b40827704ec37b407f8ae60264016807f0dee1c2c38791030e8e0cd4148950e83cb1bc495681f703ca15a4999946b29e608b414e919d06210a768ce95f4845b1bc42b486570c424624a79946b186a4ab40fb96132bca189c49883af0c4e121499981e5048a0c441e4822d053a54b20f2c069050a579c0f2936885430c44191429d83fa11a4025933307c10a6600586050dda4654af386570ce619d41364285850a181419686ae850b181437684950d55099e03c936684430bd42e8421f85f6135a10cc64d23f1076e19682768197085c06541af848e0ffa0a7c3c11b25043619d91748003185c000410bac0e0ea2084c69f0af103ae132846081a700d40d7407d840225e2036d60f03a500e621e84d080374eac7e74011803611dc95b862680170cb4008800b0e2d00666f890731a523bca008c0d30a4201b400893a10c164d5c8d480690bce0064ae1843d11e60e9c034892f0071006600880690a42182c2f391a900da002c19692532c1a134c50981f703f209c4a8f867d1f6e07c4a9d8627075a00e2008c047065a5a048bb80110de214c4865801880234adc29085ad0af6002c960827106422394196926f072e545c0349309267a55dc036801109824c4476a821915fa12441e18430802308dc008801b071211dc110406d865a01b493793a1072e4a22036c00b065a44e429080690b460f8c4da8359239607e403685e7255a052cae191c5007301a4005832d04ce09c401c81da80db1484005832d0b460f6c1f1400b865a002c03e829d053229ec2f5810900d24ae4085926f04ce03ac13884d9040207dc11d916500da55f2085c109001601f414e84f7065a042c10e840a81d713bc27b80ea8213002c03e829d09ee13bc133829914f609c41f3810903be0a92085c00b00fa29ec0ef93f705490426005807d053a17ac27784fb09ee29ec14c81df065a0f1c03492b9043a4e342fc824d08e213bc1338271087503ae138826713c101f6196800b00fa03ac00e823726a61b6c27b82670b5609c408586c9050a25a426c8bee81d701f411e807d003a002c196896b00d20054b01801d2696087c9b1407d820a0cb4084806900fa002c0ef84c108e501f61968b492709002e034832d00fa4a24075800b029e0b7413882a1046a04340f8852321a655dc267891a821b0cb403e928901d6053c10d800b05ba099c13882a124de4d8c14f93f5093e0432150c07d00160cb494482dd04e20d7c005823505410b762f49287043e13d4150414f865a01f4944814f0bd2462c943414f829e0cb4761414f865a053c079800b01d601f4944823504e20b74937835f8ce6308216ec27105ba0a8419691c504310b76291870c84333944aa8414f8476002e075832d00fa002c10c84d50d960b748ec814f049a49ec76a8478843303ac10c926f065a01f40fb81f903f60b74368824d228a0a7c1338271064908668c5832d03f20b743148218801703ac196807d251217a4943923d0886002c10cc62d054103ae196807d251203ac377918b0b3e0d7c10c81f9043e0b72075c32d00fa4a24ac580eb24a658340a682a50bde0f6e11a8018854b11bc533847281d70cb40754219865a1344075c40107ee10f4203955480fb0cb4048832d271a08645f9853d05ba07e403e918b2b1101f69c6832d0a7a053415280eb00fa0f6c1fb955489b30cb40f8840121a51336446963f0c6d13267be8d87218218e485a44c1808e093225ac2450be6044450744b3869e035c120426993c612d44c989e5137212cc4e283290a161e6c260849b13ba069c4ef89cf0732276c3bf94e305021ba4309834d0b6208fc33186711376273c03489d924ee11041bd81f7082209a419344c1842a1ba449444b5843a273c93b89d8896726e425989e506521e844e295650a1608444c98143134112ce4f282eb138912b615a82b11f790cc619886af08d648849fb8083231a02a4302918b16b607e459784972d850cc690493f701060cc406a8119090f4634054433181060cc459340bfa176121a005c00b017d037e00580de8597002c16541d1801607420b3c00b02cd128600584b28193002c064449580161872249c00b2c61123e0058494834b002c0d243c380160f0a142c00b0509122e0058ba4890f002c2a4447f80164662168c00b05a111de005891e88e3002c89244638016226a22fc00b1249114600587bc884b002c439440f80164132202c00b2635) (ReplayFast.packedGroup 6 0x9bc043832502f50176003802d00ae0174124800b00be06c402a8249001606c4b09837b1721017e003802d00ae017c03e80932c262e42049c07d06f6015203ec07b0016092401e85c504763b446ef93e70e9644243a9871b21d21704289858b1fba1bf49f794230902036c21a8e431b9a030404b81b706a1017e00383fd220a589202ec24900ba019c6ef805f202a0adc27e405f849201740338ddf0a26017c88a900d0d2613f2033c5130cb1017e28988350eaa064202ec5c508564f2a02cc07b04923fdc283805f00b206ac03583b51fae017474f847d21a611ac7f8405d82223fdc03d8635119d01667f1857106c609247fb8507188a01ec006803b00ce4f743a5807d0c6a18cc31d903308ce3fc404983b51fae14b4ac987470b7e1f84884803b0ae203e423e85db00b211341ca884f03ce12ac02e813d036a07d2049cfe300f6059c2338fd71fe2232c7fa407d84923fdc006803b27ba1d3487d850727763f5c1da8167141d019e033800d00fa12d47fd407d801a00ec1248ff70a0e029ca634067801a092431890330a4a024a02fc2491fee141c02f8ffb00ce003401d807d298e02cc053c11701f2029a08bc2491fee1d4c3a6872b21f6047c9dd8155186e3f5a059c00d0a4a18c4049c89f056a146c043407d835a1e0c2254067919a017e02f81ab2add017e2f98a0e80af001c1df8057013a1314005805f07ea130ca0d846909da123c1f8873100fa4af4187921a80bf001c02b802d098a09240bf823b00be377c6d68de31baa3774297830708d2376202fc007001600b4124807b02fe144c21993e70e961d3488590fb00be40342648fe909964eec1c888c3022e4efa02fd3e70e9e45343a8883711664b447f7868d09cd00b6003812b000e00b402f80670845017e003800b04763b4c7ef805f010a108a02fc007001601ec9c2811d08ce400c2ad832f057a29ec7ba402d800e022411d800700160ed47ef8249202600b47f680451da60474292846d00be104ca119109103e5b1427280cf0c62146a02fc00d00763f7c769805f06c201ec1bd84670166400c1f7830d01f2024c997411d800e002c124901300f614340a7856305724eec006881f22120c340a2402d800e04ec0d780070492002c809813b1ff208ec769852f079e072461b8167029e12142b182b925260034921802d24a6493408e8b7082cf30dc033804508da119c2928b4d0fde37ec0b397068393002c7698ff90492404c7ef94352212207cb6286310ac6149423684e50a36033a0d7c2490016404c11d8ed31ff214341da8fdf286a1eec8848755103e5b142b18191844a00ec0e4414588d2400a09dc00702570924005901304763b4c297805708da158c2628de1023b00dc3614007a75634b40a28d33000e0b8c69e4007827634ec28981451a664eac696811d1a160644669807b025611b4292800d03e6119ca638d2f1a6a564c3a583610a5a11f42e19103221251241ca86fd071e176c2eb80071e3a523a095c19119a634fc15b812a8323047468593e70ea61d3c38d914d1a7215cc9d58d2d10a200d40e48d3e8277051469993ab1a5a43ac0fe819119a50476131826519a60644017811d027506460a28d33275634b41fa8d39116634c208ed3ab023a34b20c5c50726f505160c582630289062e0c58cd304de05120c5d3ab1a5a07c469e8d0b0ae6062c0d78d3f2a9a44c20c5d3ab1a5a07c469e8d0b0ae650e469d4035837600d497a4145828a34fc15b802e828b00bc16d93ab08da34b209dc2b71a7d04ae137802e823b11b40c081cc82371864a0495871101045e107913e81e32e3c4778b94816300b405881710222050c041821d231a4624b06830b022e1b2407881a905f22c22078c209083e12ea058c2ff005b46340a18083043a02c40c181452c1a110ca4b811101e2583c8c486c90d9a045c0168e66822f2d744e38b5b05862d5a058c0b11cea05e410e83c3061502c60bc8201059602c423888850286002c13b918d068d00b6b06812b0ebe0fa2000c11727ee020c0168b3f00022d1408e849b027204ec3f88733023504ee0008b4516861b9c0168b3f023a04e424d8155022e4fdc0418cf10c2224ac4df8b132552111409d91131682063c2238b2f10222cf4a64806901b216c41c6818b03224994254837c832332d42538c92831716c406c86e7079e4f6489984f924ca30742a7834f19761d9c5ed413b822e07dc8c5411d890e045e5978117010614140008b45005a2cfc4df8b43168e24ac9298433087e2cf42d880a1069e2af208bcb2f19e206b45a18001168a2d1c370802d167e184449589bf18a244dc09d944f15fe466c1a6814103c62c740c58b412a5a063c334873f121e04f434c8117023a02ec271886710d621b42a6877f03ea12cc11792a48317150c37d960d237a10fc2ce413d8dc219a425e869710ce218442a81bd0b7e18fa09dccf10152094ca5a4001965e1bc42b4813b09d613d41a5860501de46bc04189bf05fe02a41098b470be60b8431084f7005a2cfc10f8aff0c3605041a6892b1686256c2178b41255a584caf281f708662cf406c85b1157a000409e86630cd61b7425d8b1d0b3a44d4aa4413d8b6210e427f836d06ea1f440c585070b1e1f1209dd2b7165e04ec24880a9043e12844ad84a1168e020c08c81e5255a17cc106860703ee10bc5a0854303a2)) (q (ReplayFast.packedGroup 6 0x465424b849910de0e8c1d2802510ca106c509830107f602dc91f838727565732055c2390156030424c83a512c208da060d1cb016710c41f88255287e11ca055c4eb0c56151c4a682550861025637786a90ce61abc1948d1b0042463491e93f70d0e110c12f82c72ae607f41d8837f08fe0fec1138239046a284c03d8083000202a407b9493012a4f52010d23d0dde066421e80ab004216ac3be826f228502ae0cc8479247a10f40cc918d0dde4fdc2d59515287e450a053d3952b3e2e42052c1390e5e0464a38409f83ae51fa04bc463064d0256588841681270914013405184fe212c028407d85563da2038c217236a0d52007c00f1462583c59d807105e22de2038cb5d00aa2cec4e788c70f3e1c8c038800f1462050c546820f01262db403e8b0f2c1a03cc21e80750c322d9a049d497010301d403fd3ab005901f659d800f1462050c54689cf00aa050420b960d087a2d9a038cad71676273c02a82e1118e1e5c3b4800f1462050c2d9928f10960bfc17c8b79161e53ac115822900e2153c59d800f1462050c546894b139e0154b4c87970f0e1e7c3918803241601fc8ef407196f201542d98b3b139e003c518969911d5003e00782ef1675003e4e780551676231c3ce883f0f3e1c8c3758071001e0bec587813715ae4a3c0408b2b00fa5a5c5b3880324164b7c20b8266810301c400782fb161e2cec3788283235e2a3203ec05515ae16cc0078b3b0dd601c419689cf00fa2a34b3e83410866158203ec055139e2cec56b8071001e0bec5878137118e1e5c109834900f9003e038815516f20c04007849b16da069c5b989cf00aa2cec46387970ed21e7c391834900e20cb4109862f224249c4012838b11022d9cb6f904915ae035c13f822710de53d404081590486061c0c78a8d0436122ca164081939e035c40180e9086602e45ae840d08220e0c1ef950680f310f49294071939e015459d88c70f2e0d24007821300e2001c0ac8079151a105c5b38ad700fb035c121818f16e649345ae407980fa273c109800f00e2001c0ae8159068201e203ec9cf0426003c038800702aa05740ac8079001a2cec03e94eb24f22d7203ec9cf00aa01f4546841716ce02046e78265063d02064e780e701023eda03ec09300a901e64e780551676231c3cf86eb16564b6403e80791519024e37589cf00f3494c56b843306cd01c64e780551676231c3cf8723042601d430c8b6700e24b6403c8119151a494c040c43d16b901e603a802d06de055400685832aa101c60aa938500e20034189927b0436067443c407182aa044408c8a8d043606748d388792849003e03d832d001e273c109805516761bac4638fa300e21e6c3cf8b6d0e5e1c8c5ae816b03de03a405c8245086610446c285110b8a360a007cb3b00aa2b5c2d989cf118e1e5c3b4884b0f361dfc94786eb069e084c4a58093280e56dc283852f0ae6003c318866f0102495a007c055139e2b5c94782130b66024cadb8573118e1e5c3b4884b280e14bc28380d70f3e1c8c0768099044e1e643cd86eb00ee01e44a58b791252027c58793bd16da1d6c3ac81a729ea003c09a874916e60a0408a8193089203fa049c9cf00aa231c3cf873d0f361cbc21980e701260ca4a5592531519024e21996132c6e2d74b4b805515ae16cc4e788c70f2e1da44258227251e093c3cd86eb0426252c5bc8929013e2c3c5b6886f2cf600e203ec73d031a07040c2406585fa43c40a3862503064924032804324a901c610a835d0f361cbca7e95ec80cf50041e9879680bf118c8f0920d0389017615380f4801311f4145849d001252bc3f9405b8e961384b084059a05600ba020c1a7131500f66d582a91b2900de6f0836f004e07f403880a50c3e374c0238de3047a36b4289803107ae1c146ee402d805a0924003402d804e001c62c802d01ca3f4401b81ad007a3744020800d03763f32020c027000e316401680e51fa200dc0d6803d1ba23f340df8fb104c63ccc2b9949b22621d2c34684bd22061f847e9917d060611aca158fc9273e3d9a01ec26504de01047998fb107f23f147e682b50d26003411886bb114a0f447e48f6706061294083930b0bde08eca6b8464806f009c003802d006e37441378fb104ca3ccc0728c591f9e0a9c7b3823b1d8e14bc01e83f901560b6c0829259040500f67d88fd11f9a1a4c7e28363056a2294384800d06061734a1588dc806f009c7e6803d04c63ec4013802d01ca3f443498037086631647e7949b01821d4c3a8874f0e361e4c8a680c3114e02542e195ed067e0ad4aad82a706060034a158f66807b00dc0728fd125e23cca016c007004e3f3c016802300aa17140728fd0805b08ec0118fcf00d23f442e28c591d8e2e8429588231ba2453413285331e65009e003802d00ae016402e805f004e0ff49299624804f017c013807b0492002c02a85c5007a377c11d93e71da21d2c3a9910900ce4054233846d2002003418680d300b63f72033d3e70ea6202c022824905721a34155800d098e3dcc2478b7e804f0dec04783b50c6201ec1248027099a05cc9f3852b01521d2c11d849b22121bf4768402780f6119c013405f8c6201ec022824900be019c03e8b4d2c1a119c1da8027a9a2009a03ec05f00161032033c4cd00ce409a02fc63100f65834929923d09a6134461b81f70d92054444781b304ca) (q (ReplayFast.packedGroup 6 0x2bb41c5822081972b3403c8a54818b2abc0628a512a3a2ab2063d1d50f32211c3cf87950e7a0cecb56887f2b1a04442be40c593462ad40098ab915562abc8ea820f018a2adc3738aad088253a493b837b00d247dc20486cd03f62ac41e783dd038e2aca062caad06a62aba01bc00b248d00ce01983bd2c1a00da05fc5a713d2362c4f74037806615a411e8247077a00dc056c14d142500de1b7804700660ef40568247017e098c0348249000e00dc07382c91e7656a480b4037815a09bc123803300d20dec01b40ad848e00cc03483b304920314023823d04ee245c866804b020a031c86e80ad07aa03ec07040c78492147c01983b3018a08f40348277048e011c48b90cd018e0ef412e80cb04b20ee493940cb82ca245a063c1050096124c07d923e818b01241238033077a011c11e8265219a245c062960d2af1031608280c521c501ae025960d286d00ce023824700aa00cc1248181021a044c0368a170dd600a4065891706520d6c3cd877f032a0a0403580c7012228a45048afd24d5044e019824905c9043603580330492091c0c0810d00f501b60b1843680d709241238033122e09bc1318271032a4e440e9806b00ae0d041a182e5122e0ca40c08055001e471403d800d02ba47ac0148a2f13ee12dc2fb85131e7a5ba46f1406b8a7207ac13d4033847a147c234836f006601b45f98247084a044c035814d2c1a05442dc929300f6055c02a843503d1044e03682472722074c019804b08da092414b90eb022643748b2812308ba0eac1318e1482274a7c21e90eb052e10cc009851f08d200cc0368bf3084a091c9c8846d0016012c2a580c9125e236c1cf83ed040a559c13188dc8193015400795df12763ddc8768329107a211442a87a102262ce450b8645166501b6123960f08da4a7c025969f01924adc9568a672af207dc188403388da147c234861f006601b4202929f0016091c866969f0b7609b41ef847480db14ec036861f256e299a05fc0bf21a504362b4824701222bf2085c477231203cc8689290818b03147b54107a75e43d490a810727564ddc2b393811fa104261608224820f4eac79940eb8436099407584fb20a5040e9ec932d082103fe670868d1c2e37fc3bd8ce481f75b8c31340f78402040c24940ed8a520e9a074c14f057233ea072c455024103060129408817f06ac50740ab8b6243b2053d12b075d0296099842c812b076485e4067861205ba02bc4550a2901061c9820c80572bdc57c8ab503c62a9a014c0a90082260c1a480290b4e015c015898d12f6263c19b80132c261bc44c98433087a26242d89203024a019c8ea4041931e260c375802912f600ac4c689912986549c086804080af00ac4c6802912f612f4020c013132500ae015802912f6004c4c9833d008210cc0d3898b2c26260c2d394c3132217dc30880a9274a47240ab402b805225ec009899312fa260c01591d513021e5c05493f50ed249341279213131100ae0098993005225ec4c191d50082263c4be85b30056445c4c84041805225ec0098993067a263c4be85b3094a224c4c185a723aa477ca78879f0f2e16442c787d10ed21e1c054924d1312036c9099217079e028c8de87c513020a24959402b8f2e263c37182750c220102014c21b015249dc4c2402581b216c4375821706921e7c3cb879d0e461f4441f8619083257dc03b852d0b22163c92b85570cca207c0de91090c2a0e52010c5b3042e1bac1ad92a729e21e5c283866f027d005615193ab2b0e3e1a009c6ef231a0084302801329d2094c009918b0416097c40886ef29d2008430285f3231a48f421993f70d0e020c00080a9014e1e6c3978855002a00940158b89170e00a432181a30a9e205a015c0fb02722e444eb8417170100a65c38b7b11022742012c0a9089e05a200ac0a70f3e1c8c054949324ce4f5430c8159082d004e04a8021002618148c6825327ee0054377800b0b6a29f4040860504a600a200ac013012a00843048605231a48f49fb846d22364c1404180a904a6250402b800d0376056a009c0210c06182491e80950886075c30285f3231a1bbc9fb832d0b6a00ac88d8b4d08ce13541808013002a44840fc82d102120a7c16f92070c1a0ca405482c5004900ae19685b50042180c304923d012a110c0eb8605231a1bbc9fb830114fa0b44015833105c2020cb00800106aa1e7441f8605060217cc2198005024e53d4306802527aa553c4ac402b8042180c304923d012a110c0eb86ef0c0a463418082d127ee091c3438245005602ac0528263016d029604a832d066100ae01593af097e4e0c09740958042182430186050be6463491e84330dde4fdc3438199087a16ac9588047014a09141808239012a49c405f826f04c64ebc17085a700aa577c05b80ab2b6e47ac5998b392b7a285a05bc0b32756343a059d3ab1e9e155475640ab8ae6213a052c021256216ac0cc8605231a1bbc9fb8a6b238a0204014c0470d0e0934aa886a104de150460480290ada4eac8988fd0812b581c4379483021500962d380830152094c0008355272e1e6c0528b888043002c37786a90ce619d4010826d04a1008637784d503f607e491e8095087e1aa433986750d5e16d4a3291951a3600848c693f704de098c05580252ae607f4059841b186e09344e184e90549009637784d503f607e40fb923d231a) (ReplayFast.packedGroup 6 0x3bc4ae4069802237cc66b85551b5d018e03180071aba057c67940638caa56ba021d2f31a1d00ee15c8fae807303d431a8f8c805b3a0c83c8ef900764d22008c245002201d403f803901160abc0438089008600b404485d9020a122a021c07500fe0abc04382b32d1a01d403f808b00860abc0438e6d008a00b69d5802c808b50ac90c875c8073004403a807f00720efc022808f047602b2022c03908ae004201cc011011e018c01c801100ea01fc11d8a1300d2011499f406986121764032c34127c5018e01c80110ad21214318826f00ea01fc151823b008a4eac030cf8d1b8a34a475a404594f2176201cc26f266a0044034807500fe11540239329044a1d4c3d682b1047600e41bc8e810c7a39fa01cd3ab1b3a3a046948e24802301d401c836f002209bc04382af0125004601c823b008a0dbc008800b00ea01840bc960f004e0abc0438263091e02c41c18451125d0186122803904760dbc0088075004e11540458061044602aa030d60f002100e6008806102f205d401c8e8503a900b603a802d055e0a8c7bc4039802201840ba809d001600e4008806100c6002c24792270161018e008826300c2018c124823b0016149c9d58179008601d4016892f091e1142031c24902ea05e404e800b11e245dc03284850eba018c01cc03902ea05e40ea406382520c44238834680c30184137824501160202030c24500c200440058081011608ec13180630157465c49740638102022c22a82b10bd20374002922d04c20c0c055406184760044040808b04c6092487882b10546121400593ab014a391418192f6802301d41229385047600441b780270e620abc0318061010e0c3c22a8525016a0b5c57e4011848a01d405c8011238a01fa008c01124f502e61228081238a091404082af05620354137823b01725aa457e40b9a70a09241228485282e0c0c00582af0562035413180aba75602966ce8e83185638e2045c2af0a0101e6735946080733a1422c402b81aa0aa4759402986aa500c28c4025804a000401280131592269401489f501162b040d38ac300561bc495b83530072294c55f8785031e12f406c8aa3067a0dc2015c025158e00a40458ac1034e2b0c4d289f5042601e40098ac90e7e00ac529408b804a2aec012801315922b144d2806906a61104a8e837b25ba2b1c52989f5093641c483284bd086a2b0c0f08abe80f3009400080250052096c015d51d157500a60128abb004a087493b8000804b009401482ef005653ec3cd879f10aa1f4403c8013011602944ca8a5f14c2002c39b8a5514b60e6452c937d2362020c05c83cf0e710296052951d134e0294045801300f200a4177802b29f61e7c3e88ad70196225c9be91b10b2249f2052cacb004a2b844d4808b00f200a4177802b29f61e7c3e880a509b6494c219824b0b222b649be927d236102960098ae28117004caa5832b0672031493c8ae280f3009401482ef005653ec3cf873d002601e44d788fb15f614dc5708af5249a2ba421a80c080f3004c014833705de00aca7d879f0fa21c8c10a878900f226c45788ad707322bac21a937d082e519c4389409017602f4052407980521e244b2808b00f22b6c0d38adc80f300a4177802b29f61e6c42a82150dd601e4568844123ee038203cc02b0dd649340d38acf09062b92014c02500561bac03c80ab0b4e279c8f3802914064e543cc8013108e281405485f710fe27dc4ff8441249a47dc4fd40ab80f2031c10880aa818f295496e80828157004c10e80ab15c649dc00740ab80561bac03c80132a9602ac17883570f32211c3cd877f0bee21fc0638add1596513c55281e3018a069c56d839d24d5031e06392dd134d031e01586eb05e20d5c0cb879f0e464b7408d8acc8157004c012802b135e297c57d8ae1010a2ba49268af5097a031a042c6eb2bb61e7441f879f0fa21c8c10b8435112e4df4a338871073602aa03cc14313ee5474282402580f200ac06680e3004a10d45668acb0de2363a012c0e3035a00ac066808500f218c456588e90de2050c93c8d8f13ee031406595df095e009417b879c81c701e452a802b00f2033488b86f1042e0a64aa591b9010a18c456588e9231200e44fb95df159a0094a0040cd80f2269a045c9ab034e26b2042c299001e01e695b802b0116085c04282852a9646e41a98085050a01e2045c6f129d226a2042c3530652128401586eb1352576c03cc21f154a1bc447689a915c618c401591890152584caf282e90866030456c402b8056004c57c402b810a28040458a5d00f24a643cd88550d0e0d0450092b715ee00ac39b8aef12c208e443740798116297410d808514021a1c95b8af725321e6c42a873715de2b7ca8e9279019a01e486a802b21b22c5c4798b228117021404580e306021bc456f94e900a9038e0428a0101162a9c17494cf0f3e1cf43cd872f026e06b408c82830f1a14dc56f800d156a01d45798627237e01540d3844108b5022e0458af705f61894a8280548117021450082f511ee038c57781a702a618bc24b970115e502160738aa705f203cc0738aa7289e021404591890d964952073d60f15ee0bac343814314ba533c3cc88470f361dfc15e85f7005621fc57986830352069c577926b05020a82070d60d01c22b9c4fd81a705ea2b945668221078a1912070d60d249a27fc568839902a2)))) (q (q (ReplayFast.packedGroup 6 0x18c15d87770f360d5c032951d000101961a78055001e285c4938b31137a2ce459985b30141018e0d68469065a0b8401980652a3a0fac031806b24ce44dca49940927a9018e196801100c618d403a807f105220943aa8837293603fc690407f80225b149dd8d0680eb0cb42aa877b1b623c041c88efc80cb10cc23480330e1a0fd4032806b00aa003c4b181e92d9617dc10a8a2e80d73c6484790af21720c1c85a406580c618d402a800f12c6273401096b080c7004422994530e9643a49de8f1b1e0a0e446db404180223c4c2aa8d7880330024b7f832d000a00cc00890c502121d2c87482630472010400c96be80830024b7f82bd065a00140198011218a04243a690fb0e9643a41318239057211cc4328303009a018c0208c2b1c3a1554675405180a23a6c74b8e2f061a3a1a031c2b91c625bcc74e405780120be4aa182ff02aa098c19482e1000a0a040088013028608741a396770606478402b8111009607b403591890a8603441ea86df00c60dec041800104220d5c3cd879f0eee1cf439182bb01e217dc1348b8302362e4a031c4330222009400482e10502004403182bb0eea1de400780550ed220fc2d9827d04fe43b42e485551856339a031c00f00aa258c2fb8b65151602144e6405780120be4b7f4019857a0014019830305260a5400c404d9b4e38f46158ea4808300440268ccc8033006470c90c318563d8a00cc1cb002200640208c2b18524ef47574051a6921b0c2968e26809b4ef46ca4041802233349de8dba8033004407493bd1e4900260088009001609dc0858005122e012c0759578801300140198011049a09c402082ed00120874079840a801300940028033002209341388041009612142348105065230ec097823305a644849fb83f30682066ca1480af01be17348bf86ad0dbe494c219804d00320dec004913724ce12dc9ea4009809a121400482532029002600884850582002401894530e961d4c3a691090e2243ec10382531fc100260038d691afe18f42968008803301340198025090a014415980c90c6a0062028c04d006600441268025044e12148e2800f003207a480b80c920221a2c3198f1c809b01ec1598094808300cc02b845501ca003450782b91bc614ac80a403f8b66014200cc0550022273425b8b38800b00641238239007e010415b80050eba4eac022400580820adc00c803f020a091c11c832d000a004417c806f2756076c022942b063603ac08282f900de076ca15831d059a22a41238627286e11ac890804d2d5e0f2421095450dba133c104404d802653aa022c01120f635942aa8efa808300641238239000a4eac016403f8032091c11c800500224eac01682b51c4a3a042aa8cf2805b00440be4019805a001400c804d0eba0044002800b0032041426086b104ee08cc0968044805b00b401f875d009900fe0028063008e08f4020803f001643d48a98011044a1d4c03282af056e4852032c7ad0e2200bcac88ee926323f0a031c02d009a002ca158011049a08cc11a8105000a004c07992892a2a09dc23592bd2242040c793922723dd013600293ab0083556c2469024805b001400cc08b001a0ad4aa84005803200140ef84b0800b010400c8011048e013417d82f9005a0014a15846b23520d0489086271e4d00b60328063003200440208247009a0f24b5782f9286e55141378239275601a49d7800b265208943a5910304c60b3408286d511520d1c14d941306060c5c267802d04320234059958520c645f2026c04100320bec17c81050daa0b840888329050201342f980050bd250ac23582bb297e0d0425c87770b4e1e6c02a800f2d7224ec59a8a74809b0194020826305f60af411c8247003209bc0888281009a018e1a193e2809b009400893af00164ca411287530f5a1c6c3a5910305c20ca41a38303001e0dcc034802d009a02cc4b18c2b20f9013602a800b265200a43cd8777057617dc4e6819f00410106020800b008e4eac02640418032004412682ed00824684031875d05a60b5423584971e4d018e9d5800b009b09bc131804d06064f8a026c043056641f46fa8c2b1ea1010600c804d008200443ae93ab28560c0c0828757001609bc02180f32389013600c804100164eac026927306060c54497826f0085013600c8041001600441378263009a04a48e28106809b4eac0058011002603cc1a391c50606010e7998fd118563742020c0410122077c023846e8083006424280910eb900d6242804108d6448442e402d99ae010c6b1401984de11e4b73801108f200d41238263005a0f341e4804d000a00649ab91a90a3617a4a5f957105260eec03a85bd00c501d62678149014d00b69d58479005a5b9a031c2cf24720c6436e83472a461a12016c0350022431c25f847904e2091c99482250ea61c6c3a59103000a08e413185e9297e17cc194869d068e0c0c0528055001e01a48f580b701320b8400880b701864bcc0dd81c2803300d411c847904c6091c2f48271002218c417d865114f64bdc0ef90ef2a4a00741818933084240d49d5826f002212fc99482250e96440c0348019005a4bcc7a48f4d1a1e0bcc7a7403584de11e40238011030200d49d58063282602a201ac47904e2098c00884bf008e4ca411287530e36060403a91c50ace4eac0068f33006a374203ac0110982011c2f492890de2) (ReplayFast.packedGroup 6 0xafc1d88263065a000c7968039055205747ce8ebf01f2002201cc011218a000c7268da71d2e3a947178e870132177c07e8513169d00de00180370552372c1648faa804b0044862832d000614342aa93dd007a1d2c3a9874d22121c4487d820700720ec4012852b29b500e60018e2705523ada01bcda705923a92012c0031d760aa4714402184c6091c11c805506520014170801d006e004c00786e3004a16cc01c84330042172c42287a12806000201cd613002614948aa83ca806f007412382390052015400890c50652001423382e1000615549ee803d0e961d4c3888025069e00fc3b4876f0f2e500c50b89bd02ba05840ac80d700ee38ac9e6826a803b000c008917123820072014c0031f42155475e4027800600440b64021800611b47d38f2d1f420cb41fa8f930aee028c0098021256e0d1c181804d04ae0aa40ae876501a6372a010c0130a4a0c041e5838506d1007600988c9231100660018011005e0ad41538cec80130044862832d0006014c2aa8641289a3cb438584df1732242a002c0190472091c00180110012091c0028239065a00449d781090ea61eb400e800327560114155803900c1007619682c1000600444ea882120e9001600c8239048e000c0088005001309bc02c801d002d001600c832d048e08e40018011000a002404d8059003b1554456401980060adc02e40098652091c11c80050096000c1318009003200740e7802724a64adc21981ad004a091c11c832d05c2000c18082bd29ea135436f86cb138604c41bb8d170052000c01d82e12966499c9ea821701ae01c4a7880210c6a0102014c00300220b0401d89d51dfe4cac8708000804f0014025826308d2494c95b83f5065a000c180836904f2103a00ecb1f048e04bc18881010da24ccc4e14019865a0d141289195287e117c1804009848e08e400c83430006001409481770096004400480b109a60ec48c486c90622251c07b4009848e08e413180190686000c002812902e20bfc0aa80250652012c19682c10022007421983f5231211043648311012e08040278073071600249958d2480130b8403f800901b616dc20c87d30f4200a44b1401d800a05dc2694019800a04a4009834680130cb4001801100fe0aac0048d231a4e33444598d1e8013514c3a5910b065a000c2aa8dab1d824efc75c4005800600ec00893ed28ea072c15585551c3d000e0028009006e11b423385250032000c139803306de022c013807b001a1394018806d056a144c11280171f721d4cac380f90e563ecc08f81f3035a3edc3c1818b1f69000e00280370a4a000c17d801328b5000e01b8011000a002400c852508da4bdc53d8051060218c400e830304e60124019826500be14a402b82b5000633e47508ea50b2a38f2001c2b5002214342ab86c3103e000c018910319f6543c6754057802200bc908801680a3149417f8265034100de0028009009200cc0088019006e245c126810500a208cc1698911091643e410e8a6680a3245c002800900224a4470a85ed04ca4a54192916514cd00de00c8005001200cc11c8057020a0e0403784032c190066137800980120014005801108da43141b78019011600dc013800d00f6139403682b50a26373c112875301a612b201bc01900120014005846d0066004411c81dd006e005c15a8cf91c5e3a846d38ea500a622ccb3385131f3e3a2c02d8082806f002400c8013000a1494a2d86310016004423690c504ee0f6429486c28033004400280090066088c00c824d00a208cc01b405b87ea3a4a028c019000a00241118a7b003a00de019801112d6093200cc009000a088c2f484671d2a149423680110f1618c41318271065200cc11c82fb25ee29ec8778543226a0c0c00e8933034a027caaf94f71d620d0410596130866006402681a306f600dc0288d6d1b12338c1478d7c80a300940ae80bf00a242fc0dd8e1680a30044369937929e247aa01bcf5f1c1e30ac85c40198022431428693dd0e961d3488190fb00324eec01b8cd91ace4bcc6884037802243149ee87530ff61d2c884807500a2046425140198022114c3bd81b9210d002600c80050066002419682c1002208e402b804b020a00dc15e82f9025e06b40318065002e36448608e191e46430c34980312936016c4274065865a00cc02b81110582004403f8041005e053c6738d8d0d26526cb7a8752808300cc19682c105c2514c40b85550ea63c0c6dd871b1a2e4f240204063800a00cc00480190472015c2348037057a0cb400882b7005e005c0c4874b21d24ef47708edf0ba6018a01bc0050066015c19682c10022150c582927309f617b41818065006e005c6c890c11c323c8c86181bf006222cc029936721263e7c7b190a907ea4f6201bc03300ae00dc035837b00fe4ed41f8407f865a01fc2aa8dbb1e4a3c844598f0680ff00440a78ce71b1a22cc6b7406b865a01ac2aa800f1dd23c943498f2080d70044017814f1b1a1a4c007406580220adc01780310066005c2e6832d0212018c2aa8ee080c71d3487d8751106e5bcc6908ee70d1a3b8a02bc011091203540178017057215547744019801208e4194800500660cb416082e10502009402b80190222012c0828469187604bc58f86d50972448415e82cd05f64fdc0e78341033650a406880df09ee173427d84ef22fe029c36f92530866)) (q (ReplayFast.packedGroup 5 0x3600193ab1ecd002600080110a1a0014001826f275e4f743a987ad0012001c15183791a39002600080050022002c13793af27ba1d3c8a687530f5a1c6c131850d00120a8c00893af10423024799804308523f42004c001000a152c008824d001a002c13793af04c60024318877b0d8614a400a91a1006a15fa00ac0030bc24eac7c34009800200142a58011049a09bc9d793dd0ea61eb428680030012005c89c8a73000647142f081550029005e99383c9125d004e00193ab08390036000800d0022001425f93dd0ea61eb4009400d801a000c0088007056233b2009c00d002212fc286800300120ac4a488e4480130de47b34005800600cc000800500f211b4001830928ed00160008003000a433423682e6800b00040018011000a001cae782a3056211b46764005800a00040088033049a09bc23694530e9a43ec3a987110e964424018850d00060b64184801f00ce1544295820707ca002403e8fe080130ec42f0400580020044019824d28a61d3487d87530e221d2c88480310a1a003400282070011003615182a90019002600182d9019e004c00485e1076218c4ac7889e8013000c00993270022060400483b10295004e0018e4705623da2004d1c50bc23da2002c003113a043c03d40018472091c00180110012001413780090472091c001801100020016002802f054e4eac68e40058006001400b82a7001f4eac7c640058aaa4eac001802d054e3ad2000c009000a08e4123801100024eac6b08011065a00649d79329000608949d5874b00d234746b18d051abe14ac29788b30046355c0078d550836004c2358d5a80271f841b285df273e512425294191a1d00061238239000a0024000832d003200449d79329000608949d5874b00d23e3477b805308d641bc1b280fd1732098c7a7400fa1d244241b093ef2846453c29a8771050e4d0a000c24700120cb400893af265208943a987ad2922091c1968009265200449d782250e9e45343a9871b0e961f8411c80050032155417081110be6205c00180691d6a3be477a8eeb059222cc0118eed0836003ca09859d0002004c756828d038e4bd2009c46b273e3bc2007cef90fc20154009800f08d6163c77883650bbe4ba43a3847b01d9006600c93ab0006004420a4019800600642aa93ab2dd5006600193ab23e500260028239048e00641378005048e08e4004801988da000c7c080190aaa000c00e82b512110076001802a801300142368239001200941238027002243140028003003a4d243188020804b000c0088cff19d1008629280130c160f2c2f281ff29020c42004c0050472091c010802908ce0cb40018025006e) (q (ReplayFast.packedGroup 1 0xc009804700360a8c0074007800a0004004800b001a004401782af000d003600682a705465542006c03128a61d4c3d68003001a0abc7bc91571f05) (ReplayFast.packedGroup 0 0x8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35517 : (runProg 6 (evenMask 217) (s35517,get4 s35517 0) p35517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h82 h84 h86 h88 h106 h108 h110 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,Z7675,(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R (R Z4963 u87 87) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1962,(R Z6155 u110 110),Z1962,Z1962⟩,⟨(R u106 Z2994 106),(R Z7011 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3923,(R Z7782 u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨Z1235,(R (R Z5148 u36 36) u38 38),Z1235,Z1235⟩,⟨Z2198,Z6575,Z2198,Z2198⟩,⟨(R u127 Z3165 127),Z7134,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4426 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5600 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z6767,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,Z7368,Z3324,Z3324⟩⟩,⟨⟨(R Z615 u108 108),(R Z4739 u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u106 Z1753 106),(R Z5794 u38 38),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2738 113),(R (R Z6874 u108 108) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,Z7585,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R Z7693 u110 110),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5010 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2009,Z6339,Z2009,Z2009⟩,⟨(R u127 Z3049 127),Z7056,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4014 u38 38) u72 72),(R Z7827 u110 110),(R u1 Z212 1)⟩,⟨Z1287,(R Z5190 u120 120),Z1287,Z1287⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6635 u108 108),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3210,(R Z7167 u110 110),Z3210,Z3210⟩⟩,⟨⟨Z486,Z4506,Z486,Z486⟩,⟨Z1495,(R (R Z5660 u96 96) u120 120),Z1495,Z1495⟩,⟨(R u113 Z2572 113),(R Z6813 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,(R Z7394 u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z656 79),(R Z4767 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1800,Z5830,Z1800,Z1800⟩,⟨(R u86 Z2788 86),Z6894,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3619,(R Z7624 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R Z7714 u110 110),(R u65 Z62 65)⟩,⟨(R u84 Z1005 84),Z5031,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u112 Z2067 112),Z6455,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3094,Z7095,Z3094,Z3094⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4110 u120 120),(R Z7850 u110 110),(R (R Z271 u22 22) u38 38)⟩,⟨Z1356,(R (R Z5458 u87 87) u96 96),Z1356,Z1356⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R Z6691 u110 110),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3241 63),Z7330,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4570 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1534 86),(R (R Z5720 u38 38) u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2633 113),Z6829,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,Z7437,Z3460,Z3460⟩⟩,⟨⟨Z692,(R (R (R Z4856 u72 72) u96 96) u120 120),Z692,Z692⟩,⟨Z1860,Z6019,Z1860,Z1860⟩,⟨Z2862,Z6959,Z2862,Z2862⟩,⟨Z3665,Z7641,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,Z7741,(R u65 Z115 65)⟩,⟨(R Z1075 u87 87),(R Z5101 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2121,(R Z6515 u108 108),Z2121,Z2121⟩,⟨(R Z3123 u108 108),(R Z7114 u110 110),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4318 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1394,(R (R Z5479 u38 38) u87 87),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z6727 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z7348 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z583,Z4642,Z583,Z583⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5763 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2683 84),Z6845,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3519,(R Z7482 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4901 u72 72) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1901,Z6091,Z1901,Z1901⟩,⟨Z2935,Z6980,Z2935,Z2935⟩,⟨Z3697,Z7659,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R Z7680 u108 108),(R u1 Z9 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4981 u36 36),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1971 u110 110),Z6167,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u106 Z3008 106),Z7021,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u84 Z177 84),Z3943,Z7794,(R u84 Z177 84)⟩,⟨(R u26 Z1242 26),(R (R Z5154 u36 36) u120 120),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2214,Z6591,Z2214,Z2214⟩,⟨Z3182,Z7144,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),Z4446,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,(R (R Z5608 u36 36) u38 38),Z1465,Z1465⟩,⟨(R u49 Z2543 49),Z6772,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3341,Z7377,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z619 15),(R Z4743 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1761,(R Z5805 u38 38),Z1761,Z1761⟩,⟨(R u113 Z2745 113),(R Z6878 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,Z7590,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R Z7700 u108 108),(R u65 Z34 65)⟩,⟨Z934,(R Z5015 u36 36),Z934,Z934⟩,⟨(R Z2024 u111 111),Z6407,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z3057 127),Z7061,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4038 u72 72) u120 120),Z7831,(R u65 Z226 65)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R Z5441 u87 87),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2312,Z6651,Z2312,Z2312⟩,⟨(R Z3224 u110 110),Z7172,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4518 u38 38) u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1500,(R (R Z5669 u36 36) u120 120),Z1500,Z1500⟩,⟨Z2594,Z6817,Z2594,Z2594⟩,⟨Z3417,Z7412,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4804 u38 38) u72 72) u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1813,Z5856,Z1813,Z1813⟩,⟨(R u86 Z2798 86),Z6900,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3635,(R Z7629 u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3842,(R Z7718 u108 108),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5049,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2102,(R Z6473 u108 108),Z2102,Z2102⟩,⟨Z3099,Z7100,Z3099,Z3099⟩⟩,⟨⟨(R u86 Z283 86),Z4138,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1366,(R (R Z5463 u87 87) u96 96),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6707,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z7335,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4586 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5726 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6833,Z2645,Z2645⟩,⟨Z3467,Z7444,Z3467,Z3467⟩⟩,⟨⟨Z703,(R (R Z4862 u36 36) u72 72),Z703,Z703⟩,⟨(R Z1868 u108 108),Z6043,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2883 u24 24),(R Z6966 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3680,Z7646,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,Z7751,(R u65 Z126 65)⟩,⟨(R u86 Z1110 86),(R Z5127 u96 96),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2171 106),Z6531,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3127 63),Z7118,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4331 u36 36) u87 87),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1400,(R Z5486 u87 87),Z1400,Z1400⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6732,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3271 63),Z7352,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z589,(R Z4682 u120 120),Z589,Z589⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5774 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2693 84),Z6855,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3536,Z7569,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),(R Z4910 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,Z6111,Z1913,Z1913⟩,⟨(R u113 Z2947 113),(R Z6988 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3706,(R Z7663 u110 110),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7684 u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4988 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1976 u110 110),Z6283,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u63 Z3024 63),(R Z7029 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z189 u72 72),(R Z3974 u72 72),(R Z7811 u108 108),(R Z189 u72 72)⟩,⟨Z1254,(R Z5159 u38 38),Z1254,Z1254⟩,⟨Z2235,Z6607,Z2235,Z2235⟩,⟨Z3196,(R Z7154 u110 110),Z3196,Z3196⟩⟩,⟨⟨Z459,Z4466,Z459,Z459⟩,⟨Z1471,(R Z5619 u38 38),Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z6784,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,Z7381,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z630 15),(R Z4749 u72 72),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1787 u36 36),(R (R Z5814 u38 38) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2764,Z6882,Z2764,Z2764⟩,⟨Z3596,Z7604,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3814,Z7705,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z5020 u36 36),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2029 u111 111),Z6423,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3071,Z7066,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z237 65),Z4070,Z7840,(R u65 Z237 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R Z5446 u87 87),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2319,Z6667,Z2319,Z2319⟩,⟨(R Z3229 u110 110),Z7320,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z512,(R Z4530 u96 96),Z512,Z512⟩,⟨(R u26 Z1506 26),(R (R Z5709 u36 36) u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2608 49),Z6821,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3437,Z7423,Z3437,Z3437⟩⟩,⟨⟨Z680,(R (R Z4812 u72 72) u87 87),Z680,Z680⟩,⟨Z1845,Z5983,Z1845,Z1845⟩,⟨(R u63 Z2814 63),Z6923,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,Z7633,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3856,(R Z7725 u108 108),(R u1 Z89 1)⟩,⟨Z1037,(R Z5090 u87 87),Z1037,Z1037⟩,⟨(R Z2108 u42 42),(R Z6479 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3110,Z7106,Z3110,Z3110⟩⟩,⟨⟨Z300,(R Z4154 u38 38),Z300,Z300⟩,⟨Z1376,(R (R Z5468 u36 36) u87 87),Z1376,Z1376⟩,⟨(R u112 (R (R (R Z2501 u108 108) u110 110) u111 111) 112),Z6718,(R u112 (R (R (R Z2501 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u108 108) u110 110) u111 111) 112)⟩,⟨(R u127 Z3253 127),Z7340,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4602 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5750 u96 96) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),Z6837,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3493,Z7452,Z3493,Z3493⟩⟩,⟨⟨Z711,(R (R Z4870 u38 38) u72 72),Z711,Z711⟩,⟨Z1886,Z6063,Z1886,Z1886⟩,⟨(R u49 Z2917 49),Z6972,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3686,Z7650,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R (R Z7759 u108 108) u110 110),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5136,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6547,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u63 Z3140 63),Z7122,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4346 u87 87),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1407 26),(R Z5498 u87 87),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2528 113),Z6737,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7356,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z594,Z4702,Z594,Z594⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5781 u36 36),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),Z6863,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7574 u110 110),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z737 15),Z4919,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1922,Z6127,Z1922,Z1922⟩,⟨Z2961,(R Z6996 u108 108),Z2961,Z2961⟩,⟨Z3724,Z7667,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3771,Z7688,(R u65 Z23 65)⟩,⟨(R u79 Z785 79),(R (R Z5003 u38 38) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2002,Z6311,Z2002,Z2002⟩,⟨(R u63 Z3036 63),Z7035,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3998 u72 72),(R (R Z7823 u108 108) u110 110),(R u1 Z200 1)⟩,⟨(R Z1282 u90 90),(R Z5164 u38 38),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2240 u108 108) u111 111),Z6619,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3201,(R (R Z7163 u108 108) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u26 Z471 26),Z4482,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1480,(R Z5650 u120 120),Z1480,Z1480⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6806,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3375,(R Z7389 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4758 u36 36) u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1796,(R Z5825 u120 120),Z1796,Z1796⟩,⟨(R (R Z2777 u22 22) u38 38),Z6889,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3615,Z7615,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,Z7709,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5026 u38 38) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z6446,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨Z3087,Z7072,Z3087,Z3087⟩⟩,⟨⟨Z247,(R Z4086 u38 38),(R Z7846 u108 108),Z247⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5453 u87 87),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6679 u108 108),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3235 63),Z7324,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4550 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1513 26),(R (R Z5715 u36 36) u96 96),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2622 113),(R Z6825 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z7431,Z3452,Z3452⟩⟩,⟨⟨Z688,(R Z4837 u72 72),Z688,Z688⟩,⟨Z1851,Z6003,Z1851,Z1851⟩,⟨(R u127 Z2846 127),Z6930,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,Z7637,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R Z7729 u110 110),(R u1 Z101 1)⟩,⟨(R u86 Z1057 86),(R Z5094 u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2113 106),Z6494,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3119,Z7110,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z309 15),Z4170,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,(R (R Z5473 u38 38) u87 87),Z1389,Z1389⟩,⟨(R u49 Z2509 49),Z6722,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),Z7344,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z574,(R Z4618 u38 38),Z574,Z574⟩,⟨Z1629,(R (R (R Z5758 u36 36) u38 38) u120 120),Z1629,Z1629⟩,⟨(R (R Z2672 u20 20) u36 36),Z6841,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3500,Z7466,Z3500,Z3500⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4875 u38 38) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1896 u38 38),Z6079,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),Z6976,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3691,(R Z7655 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z152,Z3885,Z7766,Z152⟩,⟨Z1141,(R Z5142 u96 96),Z1141,Z1141⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6562,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3154 127),Z7126,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4362 u87 87),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1428 84),(R (R Z5507 u87 87) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2533 113),Z6745,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z7360,Z3320,Z3320⟩⟩,⟨⟨Z605,Z4730,Z605,Z605⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5788 u36 36),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2727 113),Z6868,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3568,Z7578,Z3568,Z3568⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4957 u38 38) u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1954,Z6139,Z1954,Z1954⟩,⟨(R u26 Z2980 26),(R Z7004 u108 108),(R u26 Z2980 26),(R u26 Z2980 26)⟩,⟨Z3729,Z7671,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7676,(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z4964 u87 87),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1963,Z6159,Z1963,Z1963⟩,⟨(R u106 Z2997 106),(R Z7017 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),(R Z3931 u96 96),(R (R Z7787 u108 108) u110 110),(R (R Z167 u20 20) u36 36)⟩,⟨(R u26 Z1236 26),(R Z5149 u36 36),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2205,Z6579,Z2205,Z2205⟩,⟨(R u127 Z3166 127),Z7135,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4430 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R (R Z5605 u96 96) u120 120),Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6768,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,Z7369,Z3325,Z3325⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4740 u72 72) u96 96),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u106 Z1755 106),(R Z5795 u38 38),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2739 113),(R Z6875 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,Z7586,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,Z7694,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5011 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2010,Z6343,Z2010,Z2010⟩,⟨(R u127 Z3050 127),Z7057,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4018 u72 72),(R Z7828 u110 110),(R u1 Z213 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5432 u87 87) u96 96),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R Z6639 u110 110),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨Z3214,(R Z7169 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u106 Z489 106),Z4510,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1496,(R Z5661 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2573 113),(R Z6814 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,Z7396,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4801 u72 72) u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z5831,Z1808,Z1808⟩,⟨(R u86 Z2789 86),Z6895,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3620,(R Z7625 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,Z7715,(R u65 Z63 65)⟩,⟨(R u84 Z1006 84),Z5034,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2079 u72 72) u120 120),Z6459,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨Z3095,Z7096,Z3095,Z3095⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4114,Z7852,(R (R Z272 u22 22) u38 38)⟩,⟨Z1361,(R (R Z5459 u87 87) u96 96),Z1361,Z1361⟩,⟨(R (R Z2371 u42 42) u48 48),(R Z6695 u110 110),(R (R Z2371 u42 42) u48 48),(R (R Z2371 u42 42) u48 48)⟩,⟨(R u63 Z3242 63),Z7331,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4578 u36 36) u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u86 Z1535 86),(R (R (R Z5722 u38 38) u96 96) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2634 113),Z6830,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,Z7441,Z3462,Z3462⟩⟩,⟨⟨Z694,(R (R Z4857 u72 72) u96 96),Z694,Z694⟩,⟨Z1863,Z6023,Z1863,Z1863⟩,⟨Z2870,Z6960,Z2870,Z2870⟩,⟨Z3666,Z7642,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,Z7746,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5116 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2122,(R Z6519 u110 110),Z2122,Z2122⟩,⟨Z3124,Z7115,Z3124,Z3124⟩⟩,⟨⟨Z354,(R Z4322 u87 87),Z354,Z354⟩,⟨(R u26 Z1395 26),(R (R Z5480 u38 38) u87 87),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2515 49),Z6728,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7349 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z585,Z4646,Z585,Z585⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5765 u36 36) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2687,Z6846,Z2687,Z2687⟩,⟨Z3521,Z7487,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4902 u72 72) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1905,Z6095,Z1905,Z1905⟩,⟨(R u113 Z2940 113),Z6981,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3699,Z7660,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3747,(R Z7681 u108 108),(R u1 Z11 1)⟩,⟨Z758,(R Z4982 u38 38),Z758,Z758⟩,⟨Z1973,Z6255,Z1973,Z1973⟩,⟨(R Z3013 u90 90),(R Z7022 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u84 Z181 84),Z3955,Z7796,(R u84 Z181 84)⟩,⟨(R u26 Z1245 26),(R Z5155 u36 36),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨Z2229,Z6595,Z2229,Z2229⟩,⟨Z3185,Z7149,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z449 65),Z4450,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1467,(R (R Z5614 u36 36) u120 120),Z1467,Z1467⟩,⟨(R u49 Z2544 49),Z6781,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R Z7378 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z620 15),(R Z4745 u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1765,(R Z5806 u38 38),Z1765,Z1765⟩,⟨Z2750,(R Z6879 u110 110),Z2750,Z2750⟩,⟨Z3593,(R Z7592 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3810,(R Z7701 u110 110),Z35⟩,⟨Z935,(R Z5016 u36 36),Z935,Z935⟩,⟨(R Z2025 u111 111),Z6410,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z3061 127),Z7062,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4042 u72 72),Z7832,(R u65 Z227 65)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z5443 u87 87) u96 96),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2313,(R Z6655 u108 108),Z2313,Z2313⟩,⟨(R Z3226 u110 110),Z7296,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4519 u38 38) u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u26 Z1501 26),(R Z5671 u36 36),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2595 49),Z6818,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R Z7418 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z669,(R (R Z4807 u72 72) u87 87),Z669,Z669⟩,⟨Z1814,Z5947,Z1814,Z1814⟩,⟨(R u86 Z2799 86),Z6919,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3637,Z7630,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,Z7720,(R u65 Z70 65)⟩,⟨(R u84 Z1016 84),(R Z5054 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2104 u42 42),(R Z6474 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3101,(R Z7102 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u86 Z290 86),Z4142,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1369,(R (R (R Z5464 u36 36) u38 38) u87 87),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6711,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z7336,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4587 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5727 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6834 u108 108),Z2647,Z2647⟩,⟨Z3488,Z7446,Z3488,Z3488⟩⟩,⟨⟨Z705,(R (R (R Z4865 u36 36) u72 72) u120 120),Z705,Z705⟩,⟨(R Z1869 u108 108),Z6055,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2884 u24 24),Z6968,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3682,(R Z7647 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,Z7752,(R u65 Z127 65)⟩,⟨(R u86 Z1111 86),(R Z5128 u36 36),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u106 Z2172 106),Z6535,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3128 63),Z7119,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4334 u38 38) u87 87),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1401,(R Z5487 u87 87),Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6733,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),Z7353,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z590,Z4686,Z590,Z590⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5776 u36 36) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u120 120),(R Z6858 u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3538,Z7570,Z3538,Z3538⟩⟩,⟨⟨(R u15 Z732 15),(R Z4911 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,Z6119,Z1918,Z1918⟩,⟨(R u113 Z2953 113),Z6989,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3716,Z7664,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,Z7685,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4989,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,Z6287,Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R Z7030 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z194,(R Z3975 u72 72),Z7816,Z194⟩,⟨Z1273,(R Z5160 u38 38),Z1273,Z1273⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6609 u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3197,Z7155,Z3197,Z3197⟩⟩,⟨⟨Z460,(R Z4470 u96 96),Z460,Z460⟩,⟨Z1473,(R Z5623 u38 38),Z1473,Z1473⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6785,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3359,Z7382,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z631 15),(R Z4750 u72 72),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1788 u36 36),(R (R Z5815 u38 38) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2774 u38 38),Z6883,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3602,Z7609,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,Z7706,(R u1 Z39 1)⟩,⟨(R u84 Z951 84),(R Z5021 u38 38),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2030,(R Z6435 u110 110),Z2030,Z2030⟩,⟨Z3079,Z7067,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z238 65),Z4074,Z7842,(R u65 Z238 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R Z5449 u87 87),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2339,Z6671,Z2339,Z2339⟩,⟨(R u63 Z3232 63),Z7321,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4534 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1507 26),(R (R Z5711 u36 36) u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2609 49),Z6822,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3439,Z7424,Z3439,Z3439⟩⟩,⟨⟨Z682,(R (R Z4827 u72 72) u96 96),Z682,Z682⟩,⟨Z1847,Z5991,Z1847,Z1847⟩,⟨(R u63 Z2815 63),Z6925,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,Z7634,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R Z7726 u108 108),(R u1 Z91 1)⟩,⟨Z1038,(R (R Z5091 u87 87) u96 96),Z1038,Z1038⟩,⟨Z2109,Z6483,Z2109,Z2109⟩,⟨Z3112,Z7107,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z302 15),(R Z4155 u38 38),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1381,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1381,Z1381⟩,⟨(R u112 (R (R (R Z2502 u108 108) u110 110) u111 111) 112),Z6719,(R u112 (R (R (R Z2502 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u108 108) u110 110) u111 111) 112)⟩,⟨(R u127 Z3254 127),Z7341,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4610 u38 38) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5753 u36 36) u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2669 u20 20),Z6838,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3495,Z7453,Z3495,Z3495⟩⟩,⟨⟨Z714,(R (R Z4871 u38 38) u72 72),Z714,Z714⟩,⟨(R Z1892 u38 38),Z6067,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2920 49),Z6973,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3688,Z7651,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z139,Z3882,(R Z7760 u108 108),Z139⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5137,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6551 u108 108),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3151 127),(R Z7123 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,(R Z4350 u87 87),Z406,Z406⟩,⟨(R u26 Z1410 26),(R (R Z5500 u87 87) u120 120),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2529 113),Z6738,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7357 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z599,Z4706,Z599,Z599⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5782 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R Z6864 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,Z7575,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z739 15),(R Z4953 u87 87),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1923,Z6130,Z1923,Z1923⟩,⟨Z2965,Z6998,Z2965,Z2965⟩,⟨Z3725,(R Z7668 u108 108),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,Z7690,(R u65 Z24 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z5004 u96 96),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z2004,Z6323,Z2004,Z2004⟩,⟨(R u63 Z3037 63),Z7036,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4002 u72 72),(R Z7824 u108 108),(R u1 Z201 1)⟩,⟨(R Z1283 u90 90),Z5166,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2252,Z6623,Z2252,Z2252⟩,⟨Z3202,(R Z7164 u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u26 Z473 26),Z4490,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1490,(R (R Z5653 u36 36) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2568 113),Z6807,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3378,(R Z7390 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4759 u38 38) u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1797,Z5826,Z1797,Z1797⟩,⟨(R (R Z2778 u22 22) u38 38),Z6890,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3616,Z7617,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3827,Z7710,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5027 u38 38),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2057,Z6447,Z2057,Z2057⟩,⟨Z3088,Z7074,Z3088,Z3088⟩⟩,⟨⟨Z249,(R Z4087 u38 38),(R Z7847 u108 108),Z249⟩,⟨(R u26 Z1311 26),(R (R (R Z5454 u36 36) u87 87) u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6681 u108 108),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3237 63),Z7325,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4554 u36 36) u38 38),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1516,(R (R Z5716 u36 36) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2623 113),Z6826,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,Z7432,Z3455,Z3455⟩⟩,⟨⟨Z689,(R Z4848 u72 72),Z689,Z689⟩,⟨Z1854,Z6007,Z1854,Z1854⟩,⟨(R u127 Z2849 127),Z6931,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3651,(R Z7638 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,Z7730,(R u1 Z102 1)⟩,⟨(R u86 Z1058 86),(R Z5096 u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2115 106),Z6495,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3120 u108 108),Z7111,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4178 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1390,(R (R Z5475 u38 38) u87 87),Z1390,Z1390⟩,⟨(R u49 Z2510 49),Z6724,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),Z7345,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z579,Z4626,Z579,Z579⟩,⟨(R Z1630 u24 24),(R (R Z5759 u36 36) u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6842,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3505,(R Z7469 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R Z721 u110 110),(R Z4882 u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1897,(R Z6081 u108 108),Z1897,Z1897⟩,⟨(R u49 Z2929 49),(R Z6977 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3692,(R Z7656 u110 110),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3886,Z7767,(R Z162 u20 20)⟩,⟨Z1142,(R (R Z5145 u96 96) u120 120),Z1142,Z1142⟩,⟨Z2189,Z6563,Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z7127,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4363 u87 87),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1429 84),(R Z5508 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2534 113),Z6746,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,Z7361,Z3321,Z3321⟩⟩,⟨⟨Z608,(R Z4733 u72 72),Z608,Z608⟩,⟨(R u106 Z1749 106),(R Z5790 u38 38),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2731 113),(R Z6869 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3572,Z7580,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z744 79),(R Z4958 u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1956,Z6143,Z1956,Z1956⟩,⟨(R u26 Z2983 26),(R Z7005 u110 110),(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨Z3730,Z7672,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R (R Z7678 u108 108) u110 110),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4965 u87 87),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1966,Z6163,Z1966,Z1966⟩,⟨(R u106 Z3003 106),(R Z7018 u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u84 Z175 84),(R Z3935 u36 36),(R Z7788 u108 108),(R u84 Z175 84)⟩,⟨(R u26 Z1238 26),(R Z5151 u36 36),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2211,(R Z6583 u108 108),Z2211,Z2211⟩,⟨Z3175,Z7136,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R Z4434 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R Z5606 u96 96),Z1452,Z1452⟩,⟨Z2541,Z6769,Z2541,Z2541⟩,⟨Z3326,(R Z7372 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4741 u36 36) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u106 Z1756 106),(R Z5802 u38 38),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2743 113),(R Z6876 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3585,Z7587,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3797,Z7696,(R u65 Z31 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5012 u36 36) u38 38),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2015,Z6347,Z2015,Z2015⟩,⟨(R u127 Z3051 127),Z7058,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4026 u72 72),(R Z7829 u110 110),(R u65 Z221 65)⟩,⟨(R u26 Z1291 26),(R (R Z5434 u38 38) u87 87),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2295,Z6643,Z2295,Z2295⟩,⟨Z3216,Z7170,Z3216,Z3216⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4514 u36 36) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1497,(R Z5662 u96 96),Z1497,Z1497⟩,⟨(R u113 Z2575 113),Z6815,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,Z7397,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,(R Z5854 u120 120),Z1809,Z1809⟩,⟨Z2796,(R Z6896 u108 108),Z2796,Z2796⟩,⟨Z3632,(R Z7626 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,Z7716,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5042,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2083,Z6465,Z2083,Z2083⟩,⟨Z3096,Z7097,Z3096,Z3096⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4118,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1362,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1362,Z1362⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6699 u110 110),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3244 63),Z7332,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4579 u36 36) u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u86 Z1546 86),(R (R Z5723 u38 38) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2635 113),Z6831,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,Z7442,Z3464,Z3464⟩⟩,⟨⟨Z695,(R (R Z4858 u72 72) u96 96),Z695,Z695⟩,⟨(R Z1865 u108 108),Z6027,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2871,Z6961,Z2871,Z2871⟩,⟨Z3668,Z7644,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R Z7749 u108 108),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5118 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2135,Z6523,Z2135,Z2135⟩,⟨(R u63 Z3125 63),Z7116,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z364,(R (R Z4326 u87 87) u96 96),Z364,Z364⟩,⟨(R u26 Z1397 26),(R Z5482 u87 87),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2516 49),Z6729,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3268 63),Z7350,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z586,Z4674,Z586,Z586⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5766 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2688 84),Z6847,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3524,Z7567,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z728 15),(R Z4903 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,Z6099,Z1911,Z1911⟩,⟨(R u113 Z2943 113),Z6985,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3701,Z7661,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R Z7682 u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4983,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1974 u110 110),Z6263,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3018,(R (R Z7027 u108 108) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u84 Z183 84),(R Z3963 u120 120),(R Z7798 u108 108),(R u84 Z183 84)⟩,⟨Z1247,(R Z5156 u36 36),Z1247,Z1247⟩,⟨Z2230,Z6599,Z2230,Z2230⟩,⟨Z3194,Z7151,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z452 65),(R Z4458 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1469,(R Z5615 u36 36),Z1469,Z1469⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6782,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3352,(R Z7379 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z621 15),(R Z4746 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1782,(R (R Z5808 u38 38) u120 120),Z1782,Z1782⟩,⟨Z2753,(R Z6880 u110 110),Z2753,Z2753⟩,⟨Z3594,Z7594,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,Z7702,(R u1 Z36 1)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5018 u36 36) u120 120),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z2027 u111 111),Z6411,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z3062 127),(R Z7063 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4046 u72 72),(R (R Z7833 u108 108) u110 110),(R u65 Z232 65)⟩,⟨(R u26 Z1298 26),(R (R Z5444 u36 36) u87 87),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2314,(R Z6659 u110 110),Z2314,Z2314⟩,⟨(R Z3227 u110 110),Z7297,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4520 u38 38) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1503,(R Z5679 u38 38),Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z6819,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,Z7420,Z3432,Z3432⟩⟩,⟨⟨Z671,(R (R Z4808 u72 72) u87 87),Z671,Z671⟩,⟨Z1815,Z5955,Z1815,Z1815⟩,⟨(R Z2800 u120 120),Z6920,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3639,Z7631,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3849,(R (R Z7723 u108 108) u110 110),(R Z87 u82 82)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5055 u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2105 u42 42),(R Z6475 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3106,Z7104,Z3106,Z3106⟩⟩,⟨⟨(R u86 Z293 86),(R Z4146 u96 96),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1370,(R (R Z5465 u36 36) u87 87),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6713,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7338 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4590 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5730 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,(R Z6835 u110 110),Z2652,Z2652⟩,⟨Z3489,Z7447,Z3489,Z3489⟩⟩,⟨⟨Z708,(R (R Z4866 u36 36) u72 72),Z708,Z708⟩,⟨(R Z1870 u108 108),Z6059,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2912,Z6970,Z2912,Z2912⟩,⟨Z3683,(R Z7648 u110 110),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,Z7753,(R u65 Z128 65)⟩,⟨(R u86 Z1112 86),(R Z5129 u38 38),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u106 Z2182 106),Z6539,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3136 63),Z7120,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4335 u38 38) u87 87),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1404,(R Z5494 u87 87),Z1404,Z1404⟩,⟨(R u113 Z2526 113),Z6735,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3291 127),Z7354,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z591,Z4690,Z591,Z591⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5778 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6860,Z2700,Z2700⟩,⟨Z3539,Z7571,Z3539,Z3539⟩⟩,⟨⟨(R u15 Z734 15),(R Z4912 u38 38),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1919,Z6123,Z1919,Z1919⟩,⟨(R u113 Z2956 113),Z6991,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3719,Z7665,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,Z7686,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z4991 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1978,Z6291,Z1978,Z1978⟩,⟨(R u63 Z3030 63),(R Z7031 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3978 u72 72),Z7817,(R u1 Z195 1)⟩,⟨Z1274,(R (R Z5162 u38 38) u120 120),Z1274,Z1274⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6611 u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3199,Z7157,Z3199,Z3199⟩⟩,⟨⟨(R u26 Z462 26),(R Z4474 u36 36),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1478,Z5627,Z1478,Z1478⟩,⟨(R u49 Z2549 49),(R Z6788 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z7383 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4753 u72 72) u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1789 u36 36),(R Z5816 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2775 u22 22),Z6885,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3613,Z7611,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R Z7707 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R Z5023 u38 38),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2040,Z6443,Z2040,Z2040⟩,⟨Z3085,Z7070,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z239 65),(R Z4078 u96 96),(R (R Z7843 u108 108) u110 110),(R u65 Z239 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R (R Z5451 u87 87) u120 120),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z6673 u108 108) u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3233 63),Z7322,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4542 u96 96) u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1510,(R (R Z5712 u36 36) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2610 49),Z6823,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3445,Z7426,Z3445,Z3445⟩⟩,⟨⟨Z683,(R (R Z4829 u38 38) u72 72),Z683,Z683⟩,⟨Z1848,Z5995,Z1848,Z1848⟩,⟨(R u63 Z2820 63),Z6926,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3645,Z7635,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R Z7727 u110 110),(R u1 Z92 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5092 u36 36) u87 87),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2110 106),Z6487,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3115,Z7108,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z305 15),Z4158,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1382,(R (R Z5471 u36 36) u87 87),Z1382,Z1382⟩,⟨(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112),Z6720,(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112),(R u112 (R (R (R Z2503 u108 108) u110 110) u111 111) 112)⟩,⟨(R u127 Z3256 127),Z7342,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z565,(R (R Z4611 u38 38) u120 120),Z565,Z565⟩,⟨(R Z1627 u24 24),(R (R Z5755 u36 36) u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6839,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3496,Z7462,Z3496,Z3496⟩⟩,⟨⟨Z718,(R (R (R Z4873 u38 38) u72 72) u120 120),Z718,Z718⟩,⟨(R Z1893 u38 38),Z6071,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2921 49),Z6974,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3689,Z7652,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z3883,(R Z7762 u108 108),Z141⟩,⟨(R u86 Z1122 86),(R (R Z5138 u36 36) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6555 u110 110),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3152 127),(R Z7124 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4358 u87 87) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R Z5501 u87 87),Z1413,Z1413⟩,⟨(R u113 Z2530 113),Z6741,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z7358 u110 110),Z3318,Z3318⟩⟩,⟨⟨Z602,(R Z4722 u120 120),Z602,Z602⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5786 u36 36) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2718 49),(R Z6865 u110 110),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3563,Z7576,Z3563,Z3563⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4955 u87 87) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1951,Z6131,Z1951,Z1951⟩,⟨Z2966,Z7000,Z2966,Z2966⟩,⟨Z3726,(R Z7669 u110 110),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,Z7691,(R u65 Z25 65)⟩,⟨(R u112 (R u79 Z791 79) 112),(R Z5007 u96 96),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z2006,(R Z6329 u108 108),Z2006,Z2006⟩,⟨Z3042,Z7053,Z3042,Z3042⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4006 u72 72) u96 96),(R Z7825 u108 108),(R u1 Z207 1)⟩,⟨(R Z1285 u90 90),Z5167,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),Z6627,(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨Z3203,(R Z7165 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u26 Z476 26),Z4494,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1491,(R (R Z5654 u38 38) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2569 113),Z6808,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3380,(R Z7391 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4765 u72 72) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1798,Z5827,Z1798,Z1798⟩,⟨(R (R Z2779 u22 22) u38 38),Z6891,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3617,Z7620,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,Z7712,(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5028 u38 38),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u112 Z2058 112),Z6450,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3091,Z7079,Z3091,Z3091⟩⟩,⟨⟨Z258,(R Z4088 u38 38),(R Z7848 u108 108),Z258⟩,⟨Z1341,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1341,Z1341⟩,⟨Z2358,(R Z6683 u108 108),Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z7327 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4558 u36 36),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u26 Z1519 26),(R (R Z5717 u38 38) u96 96),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2624 113),Z6827,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,Z7433,Z3456,Z3456⟩⟩,⟨⟨Z690,(R (R (R Z4849 u36 36) u72 72) u96 96),Z690,Z690⟩,⟨Z1856,(R Z6011 u108 108),Z1856,Z1856⟩,⟨(R (R Z2855 u87 87) u120 120),Z6938,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3661,(R Z7639 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,Z7731,(R u1 Z103 1)⟩,⟨(R u86 Z1059 86),(R (R Z5099 u87 87) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2116 106),Z6503,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3121 u108 108),Z7112,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4182,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,(R (R Z5476 u38 38) u87 87),Z1392,Z1392⟩,⟨(R u49 Z2511 49),Z6725,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7346,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z580,Z4630,Z580,Z580⟩,⟨(R Z1631 u24 24),(R (R Z5760 u36 36) u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2681,(R Z6843 u108 108),Z2681,Z2681⟩,⟨Z3506,Z7471,Z3506,Z3506⟩⟩,⟨⟨(R Z722 u110 110),(R Z4893 u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1899,(R Z6083 u108 108),Z1899,Z1899⟩,⟨(R u49 Z2930 49),(R Z6978 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3694,Z7657,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3895 u72 72),Z7768,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R Z5146 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,Z6566,Z2191,Z2191⟩,⟨(R u127 Z3163 127),Z7130,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4366 u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1430,(R (R Z5598 u36 36) u96 96),Z1430,Z1430⟩,⟨(R u113 Z2536 113),Z6747,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,Z7362,Z3322,Z3322⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4736 u72 72) u87 87),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1750,(R Z5791 u38 38),Z1750,Z1750⟩,⟨(R u113 Z2732 113),Z6871,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3574,(R Z7583 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u79 Z745 79),(R Z4960 u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1957,Z6147,Z1957,Z1957⟩,⟨(R Z2986 u42 42),Z7006,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3733,(R Z7673 u108 108),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3745,(R Z7679 u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R Z4980 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1969,Z6166,Z1969,Z1969⟩,⟨(R u106 Z3005 106),Z7019,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z176,(R Z3939 u38 38),(R Z7789 u108 108),Z176⟩,⟨(R u26 Z1239 26),(R Z5152 u36 36),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2212,(R Z6587 u110 110),Z2212,Z2212⟩,⟨Z3177,Z7142,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),Z4438,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R Z5607 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2542 49),Z6770,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,Z7376,Z3328,Z3328⟩⟩,⟨⟨Z618,(R (R Z4742 u38 38) u72 72),Z618,Z618⟩,⟨(R u106 Z1758 106),(R (R Z5804 u38 38) u120 120),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2744 113),(R Z6877 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z7588,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,Z7697,(R u65 Z32 65)⟩,⟨Z917,(R Z5013 u36 36),Z917,Z917⟩,⟨Z2016,Z6406,Z2016,Z2016⟩,⟨(R u127 Z3056 127),Z7059,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4030 u72 72),Z7830,(R u65 Z225 65)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R Z5440 u87 87) u120 120),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2300,Z6647,Z2300,Z2300⟩,⟨Z3221,Z7171,Z3221,Z3221⟩⟩,⟨⟨Z496,(R (R Z4515 u36 36) u96 96),Z496,Z496⟩,⟨Z1499,(R (R Z5663 u36 36) u38 38),Z1499,Z1499⟩,⟨(R Z2593 u82 82),Z6816,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3403,Z7411,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1812,Z5855,Z1812,Z1812⟩,⟨(R u86 Z2797 86),Z6898,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3633,(R Z7627 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,Z7717,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5044 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2095,Z6467,Z2095,Z2095⟩,⟨Z3097,Z7098,Z3097,Z3097⟩⟩,⟨⟨(R u86 Z281 86),(R Z4130 u87 87),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1364,(R (R Z5462 u87 87) u96 96),Z1364,Z1364⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z6703,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3247 63),Z7333,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4582 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5724 u38 38) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2636 113),Z6832,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z7443,Z3465,Z3465⟩⟩,⟨⟨Z702,(R (R (R Z4859 u36 36) u38 38) u72 72),Z702,Z702⟩,⟨(R Z1866 u108 108),Z6031,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2881 u24 24),Z6964,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3670,Z7645,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R Z7750 u110 110),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5126,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2170 106),Z6527,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3126 63),Z7117,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z366,(R (R Z4330 u36 36) u87 87),Z366,Z366⟩,⟨(R u26 Z1398 26),(R Z5483 u87 87),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2518 49),Z6730,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7351,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z588,Z4676,Z588,Z588⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5767 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2689 84),Z6854,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3525,Z7568,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z730 15),(R Z4906 u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,Z6107,Z1912,Z1912⟩,⟨(R u113 Z2946 113),(R Z6987 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3703,(R Z7662 u108 108),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3756,(R Z7683 u110 110),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z760 15),Z4985,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1975 u110 110),Z6267,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 Z3019 63),(R Z7028 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u84 Z187 84),Z3967,(R Z7809 u108 108),(R u84 Z187 84)⟩,⟨Z1248,(R Z5157 u38 38),Z1248,Z1248⟩,⟨Z2231,Z6603,Z2231,Z2231⟩,⟨Z3195,(R Z7153 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z455,Z4462,Z455,Z455⟩,⟨Z1470,(R Z5616 u36 36),Z1470,Z1470⟩,⟨(R u49 Z2546 49),Z6783,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,Z7380,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4748 u72 72) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1786 u36 36),(R Z5809 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2755,Z6881,Z2755,Z2755⟩,⟨Z3595,Z7596,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,Z7704,(R u1 Z37 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z5019 u36 36),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2028 u111 111),Z6415,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z3063 127),Z7065,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4062 u87 87),(R Z7834 u108 108),(R u65 Z233 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R Z5445 u38 38) u87 87),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2318,Z6663,Z2318,Z2318⟩,⟨(R Z3228 u110 110),Z7306,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4522 u96 96),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1504,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z6820,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,Z7422,Z3434,Z3434⟩⟩,⟨⟨Z676,(R (R Z4811 u72 72) u87 87),Z676,Z676⟩,⟨Z1817,Z5959,Z1817,Z1817⟩,⟨Z2806,Z6922,Z2806,Z2806⟩,⟨Z3641,Z7632,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R Z7724 u108 108),Z88⟩,⟨Z1023,Z5056,Z1023,Z1023⟩,⟨(R Z2107 u42 42),(R Z6477 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3108,Z7105,Z3108,Z3108⟩⟩,⟨⟨(R Z295 u72 72),(R Z4150 u36 36),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1371,(R (R Z5467 u36 36) u87 87),Z1371,Z1371⟩,⟨(R u112 Z2500 112),Z6715,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R u127 Z3252 127),(R Z7339 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4598 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5738 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2658,Z6836,Z2658,Z2658⟩,⟨Z3491,Z7450,Z3491,Z3491⟩⟩,⟨⟨Z709,(R (R Z4867 u36 36) u72 72),Z709,Z709⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u49 Z2914 49),Z6971,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3684,Z7649,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,Z7756,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5135 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z6543,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u63 Z3137 63),Z7121,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4338 u87 87),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1406 26),(R (R Z5496 u87 87) u120 120),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u113 Z2527 113),Z6736,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7355,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z593,(R Z4698 u120 120),Z593,Z593⟩,⟨Z1712,(R (R Z5780 u36 36) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2705 49),Z6862,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3540,(R Z7573 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z735 15),(R Z4918 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1920,Z6126,Z1920,Z1920⟩,⟨(R u113 Z2958 113),Z6994,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3722,Z7666,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,Z7687,(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R (R Z5002 u36 36) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2001,Z6310,Z2001,Z2001⟩,⟨(R u63 Z3031 63),Z7034,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z3990 u72 72) u87 87),(R Z7818 u108 108),(R u1 Z199 1)⟩,⟨Z1280,(R Z5163 u38 38),Z1280,Z1280⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6615 u110 110),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3200,Z7160,Z3200,Z3200⟩⟩,⟨⟨(R u26 Z465 26),(R Z4478 u38 38),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1479,Z5630,Z1479,Z1479⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6792,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3373,(R (R Z7388 u108 108) u110 110),Z3373,Z3373⟩⟩,⟨⟨Z643,(R (R Z4757 u72 72) u96 96),Z643,Z643⟩,⟨Z1791,Z5823,Z1791,Z1791⟩,⟨(R (R Z2776 u22 22) u38 38),Z6888,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3614,(R Z7613 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3823,(R Z7708 u110 110),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z969 u87 87),(R Z5024 u38 38),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z6445,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨Z3086,Z7071,Z3086,Z3086⟩⟩,⟨⟨Z244,(R Z4082 u36 36),(R (R Z7845 u108 108) u110 110),Z244⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5452 u87 87),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z6675 u108 108) u110 110),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3234 63),Z7323,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4546 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1512 26),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2621 113),(R Z6824 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R Z7429 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z686,(R Z4836 u72 72),Z686,Z686⟩,⟨Z1850,Z5999,Z1850,Z1850⟩,⟨(R u63 Z2826 63),(R Z6927 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3647,Z7636,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R Z7728 u110 110),(R u1 Z100 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5093 u38 38) u87 87),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u106 Z2112 106),Z6491,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3118 u108 108),Z7109,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4166,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,(R (R Z5472 u36 36) u87 87),Z1388,Z1388⟩,⟨(R u112 (R (R Z2505 u108 108) u111 111) 112),Z6721,(R u112 (R (R Z2505 u108 108) u111 111) 112),(R u112 (R (R Z2505 u108 108) u111 111) 112)⟩,⟨(R u127 Z3257 127),Z7343,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,(R Z4614 u38 38),Z567,Z567⟩,⟨(R Z1628 u24 24),(R (R Z5756 u36 36) u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6840,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3498,(R Z7463 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4874 u38 38) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1894 u38 38),Z6075,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2926 49),Z6975,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3690,Z7653,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z146,Z3884,(R Z7763 u110 110),Z146⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5139 u38 38) u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6559,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3153 127),Z7125,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4359 u87 87) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1419 u20 20),(R (R Z5506 u87 87) u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2531 113),(R Z6744 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z7359,Z3319,Z3319⟩⟩,⟨⟨Z603,(R Z4726 u120 120),Z603,Z603⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5787 u36 36) u120 120),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2719 49),Z6867,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,Z7577,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4956 u36 36) u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1953,Z6135,Z1953,Z1953⟩,⟨(R u26 Z2978 26),Z7002,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨Z3727,Z7670,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R Z7692 u108 108),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5009 u96 96) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2007,(R Z6335 u110 110),Z2007,Z2007⟩,⟨(R u127 Z3045 127),Z7055,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4010 u36 36) u72 72),(R Z7826 u108 108),(R u1 Z211 1)⟩,⟨(R Z1286 u90 90),Z5178,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z6631,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨Z3208,(R Z7166 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R Z481 u42 42),(R Z4502 u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1494,(R Z5657 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2570 113),Z6810,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3392,(R Z7393 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z648 79),(R Z4766 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1799,(R Z5829 u120 120),Z1799,Z1799⟩,⟨Z2787,Z6892,Z2787,Z2787⟩,⟨Z3618,Z7622,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3829,(R Z7713 u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z1004 84),Z5030,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u112 Z2061 112),Z6451,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3093,Z7081,Z3093,Z3093⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4102,(R Z7849 u110 110),(R (R Z270 u22 22) u38 38)⟩,⟨Z1355,(R (R Z5456 u87 87) u96 96),Z1355,Z1355⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z6687 u108 108),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3239 63),Z7329,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4559 u36 36),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1524 u22 22),(R (R Z5719 u38 38) u96 96),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2632 113),Z6828,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,Z7435,Z3458,Z3458⟩⟩,⟨⟨Z691,(R (R (R Z4850 u38 38) u72 72) u96 96),Z691,Z691⟩,⟨Z1857,(R Z6015 u110 110),Z1857,Z1857⟩,⟨Z2860,(R Z6941 u108 108),Z2860,Z2860⟩,⟨Z3663,Z7640,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,Z7732,(R u1 Z104 1)⟩,⟨Z1069,(R Z5100 u87 87),Z1069,Z1069⟩,⟨(R u106 Z2119 106),Z6507,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3122 u108 108),(R Z7113 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4186,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1393,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1393,Z1393⟩,⟨(R u49 Z2512 49),(R Z6726 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3264,Z7347,Z3264,Z3264⟩⟩,⟨⟨Z581,(R Z4638 u120 120),Z581,Z581⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5762 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2682 84),(R Z6844 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3517,(R Z7480 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z723 u110 110),(R Z4897 u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1900,(R Z6087 u110 110),Z1900,Z1900⟩,⟨(R u49 Z2932 49),Z6979,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3696,Z7658,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z3915 u87 87),(R Z7771 u108 108),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),(R Z5147 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2193,Z6567,Z2193,Z2193⟩,⟨(R u127 Z3164 127),(R Z7132 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z429,Z4422,Z429,Z429⟩,⟨(R u84 Z1440 84),(R (R Z5599 u38 38) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2537 113),Z6766,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,(R Z7365 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z614 u108 108),(R Z4738 u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u106 Z1752 106),(R (R Z5793 u38 38) u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2733 113),Z6873,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,(R Z7584 u110 110),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),(R Z4961 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1960,(R Z6151 u108 108),Z1960,Z1960⟩,⟨Z2992,Z7007,Z2992,Z2992⟩,⟨Z3735,(R Z7674 u110 110),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35517 ok35517)
