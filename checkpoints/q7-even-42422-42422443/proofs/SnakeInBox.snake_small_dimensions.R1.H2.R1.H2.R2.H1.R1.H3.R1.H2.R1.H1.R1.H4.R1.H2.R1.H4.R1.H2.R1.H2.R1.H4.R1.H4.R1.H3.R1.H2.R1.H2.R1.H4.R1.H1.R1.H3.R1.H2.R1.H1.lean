import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s38596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 9003056033251550101540) (lf 57349)) (node (lf 88521223348365) (lf 981891933633462330) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 131953878499386) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 1062972120894373958) (lf 1908841) (lf 1908841))) (node (node (lf 1122313) (lf 3440943) (lf 127555295051826) (lf 1122313)) (node (lf 11611185285) (lf 105562780467216) (lf 11611185285) (lf 11611185285)) (node (lf 15772278987) (lf 12818907144) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 747672310303211528) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3473755) (lf 115454224498748) (lf 5301723143)) (node (lf 59927477723179) (lf 9297933718055750565916) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995510293) (lf 1004393987374891044) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028069) (lf 127552744914956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 774708755769425936) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 7822239236948668891180) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827023) (lf 13556768842) (lf 1827023) (lf 1827023)) (node (lf 68727732084797) (lf 91270471270436) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1204359) (lf 3375377) (lf 127554489745446) (lf 1204359)) (node (lf 778255) (lf 981897981551394894) (lf 778255) (lf 778255)) (node (lf 1630403) (lf 7896161339924160348238) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 14966030416) (lf 16712016101) (lf 16712016101))) (node (node (lf 6198790635083801870468) (lf 3522875) (lf 13154091076) (lf 6198790635083801870468)) (node (lf 6715398561535624495238) (lf 9150566924451595370512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15839297676) (lf 122604673957896) (lf 15839297676) (lf 15839297676)) (node (lf 16040911023) (lf 9127559176) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 3178861) (lf 945863680062013508) (lf 44531361882121)) (node (lf 1062944631225090188) (lf 9298023790048298139676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856248672326) (lf 1004418176631062564) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130803) (lf 76971988615180) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143619751945) (lf 1134996726496591896) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711606441) (lf 113261241024556) (lf 16711606441) (lf 16711606441)) (node (lf 1990887) (lf 16376127604) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975724) (lf 107763145932836) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 8707745999584586399782) (lf 2483200005)) (node (lf 1318945) (lf 16644333688) (lf 1318945) (lf 1318945)) (node (lf 12027664488512300269574) (lf 131955623329876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 1062977068226936936) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3260741) (lf 753744) (lf 11476885643)) (node (lf 128104447402149) (lf 94568200896536) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434513) (lf 891789698409218060) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541484) (lf 8560172030501967134728) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570207763) (lf 3195253) (lf 127550328897616) (lf 5570207763)) (node (lf 1071961176664260750) (lf 6862963506918730334248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 136353804877976) (lf 1004418176765280294) (lf 136353804877976) (lf 136353804877976)) (node (lf 1693423836756607080) (lf 7231889370199221420052) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10805780617) (lf 819747502097350696) (lf 10805780617) (lf 10805780617)) (node (lf 32439015923739) (lf 9298276000423524368428) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 122609640030268) (lf 7315693637) (lf 7315693637)) (node (lf 2105591) (lf 90165322678308) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 801734196187250730) (lf 2617319431)) (node (lf 319523) (lf 9150287701274697891856) (lf 319523) (lf 319523)) (node (lf 1630345) (lf 9298276037806919712880) (lf 1630345) (lf 1630345)) (node (lf 13429788193594314358828) (lf 7748299118475156291592) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10537246859) (lf 3178833) (lf 882803388868755506) (lf 10537246859)) (node (lf 96218878664843) (lf 138548666662936) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953375891) (lf 14966489108) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 8560027917512914272268) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (node (lf 133602945163411) (lf 105564391079976) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 1062954526829281322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332411) (lf 801722102901522452) (lf 8255332411) (lf 8255332411))) (node (node (lf 8043618171440365453450) (lf 1080958479508570156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 8855392018564662329398) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 107758515617860) (lf 1892455) (lf 1892455)) (node (lf 8658067577) (lf 8707755005684329529380) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 548869) (lf 3326211) (lf 765703200144965670) (lf 548869)) (node (lf 87971467575436) (lf 1116994973108994106) (lf 87971467575436) (lf 87971467575436)) (node (lf 1441187619047702560) (lf 9298276008120105762874) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 66528037642281) (lf 1004418179181199434) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9739988966106397196292) (lf 3277107) (lf 13288128572) (lf 9739988966106397196292)) (node (lf 30239724216359) (lf 7822347307946563190800) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772246155) (lf 105012487749640) (lf 15772246155) (lf 15772246155)) (node (lf 7584210991) (lf 6567806576947399835656) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 3277149) (lf 1098993765584617532) (lf 11745239183)) (node (lf 59926403915789) (lf 7822239228152575868956) (lf 59926403915789) (lf 59926403915789)) (node (lf 16443416787) (lf 12819136548) (lf 16443416787) (lf 16443416787)) (node (lf 16980549861) (lf 801717705660317708) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175955) (lf 10939924496) (lf 3691175955) (lf 3691175955)) (node (lf 11437512784544503480342) (lf 7822257251347178405932) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 876647) (lf 778320) (lf 876647) (lf 876647)) (node (lf 70926889558109) (lf 747687704271306788) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1335435) (lf 3490065) (lf 882796790993616934) (lf 1335435)) (node (lf 1319055) (lf 14227767331) (lf 1319055) (lf 1319055)) (node (lf 1459221260487139394) (lf 9298113889528636407886) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712016041) (lf 134153237332048) (lf 16712016041) (lf 16712016041))) (node (node (lf 2885787659) (lf 3326269) (lf 13288210502) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 9298275985030361579536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028197556295) (lf 1044909887320743944) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 7231925392399170682888) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389081661512728584) (lf 3309933) (lf 1062957271447470148) (lf 10035389081661512728584)) (node (lf 61026049810471) (lf 8043735265026314502172) (lf 61026049810471) (lf 61026049810471)) (node (lf 16577650899) (lf 1062939679261450276) (lf 16577650899) (lf 16577650899)) (node (lf 16577880279) (lf 90169885884436) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261021641035644936) (lf 837759151358033948) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2040001) (lf 9298113870836938735660) (lf 2040001) (lf 2040001)) (node (lf 1925315) (lf 1004411580500721714) (lf 1925315) (lf 1925315)) (node (lf 139105000128748) (lf 115459727441956) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 1044926379995136038) (lf 10000343173)) (node (lf 2214797329) (lf 1117024659922944112) (lf 2214797329) (lf 2214797329)) (node (lf 15503843527) (lf 9298239993616737894484) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 6051162634893771505672) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3211591) (lf 14093615186) (lf 1155085)) (node (lf 11342749833) (lf 7084387477402337886232) (lf 11342749833) (lf 11342749833)) (node (lf 184725470322704) (lf 122604942393356) (lf 184725470322704) (lf 184725470322704)) (node (lf 7986913395) (lf 945830694713180168) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 3342709) (lf 9003056058540317540434) (lf 12013707411)) (node (lf 63225878470707) (lf 7895981175048344272936) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626206978123) (lf 1062972118746890278) (lf 67626206978123) (lf 67626206978123)) (node (lf 2040055) (lf 9932603412) (lf 2040055) (lf 2040055))) (node (node (lf 3959660571) (lf 11275624488) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 116559910174766) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 129755190755388) (lf 6778560549) (lf 6778560549)) (node (lf 2056439) (lf 1062939679261163556) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 1062942977796046890) (lf 4764917767)) (node (lf 1368227) (lf 7822176171160722800656) (lf 1368227) (lf 1368227)) (node (lf 15637979273) (lf 12818571356) (lf 15637979273) (lf 15637979273)) (node (lf 139104127639725) (lf 6272631650169745866760) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293082253) (lf 3293521) (lf 8707809056576439468082) (lf 95118293082253)) (node (lf 102816082649227) (lf 7084306414808068325404) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 1004411578487455764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 747674507984289804) (lf 2007157) (lf 2007157))) (node (node (lf 10182981046450943836164) (lf 3539325) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466517) (lf 8043735271623384268840) (lf 1466517) (lf 1466517)) (node (lf 68725718556701) (lf 14966734898) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 1062930883168141332) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237069845) (lf 1135001675037114412) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311917) (lf 131953610063926) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274535) (lf 1062972120760156228) (lf 7047274535) (lf 7047274535)) (node (lf 8658034753) (lf 8707773020082839044132) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 548875) (lf 3326217) (lf 8560054953404329705510) (lf 548875)) (node (lf 270359) (lf 954868685058244672) (lf 270359) (lf 270359)) (node (lf 1441222253865320480) (lf 9298113881832055013440) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196226605860044840) (lf 1062960575552520266) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 9740061028098951421956) (lf 3424567) (lf 753724) (lf 9740061028098951421956)) (node (lf 88859811120685952352403462) (lf 8855364976076177129488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713357) (lf 891817738707189768) (lf 13624713357) (lf 13624713357)) (node (lf 110620845065368920025317422) (lf 8560054936911655288840) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11745222791) (lf 3260771) (lf 891820484533469252) (lf 11745222791)) (node (lf 95119232770189) (lf 102265050841116) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704470319253) (lf 90166329311268) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 1044912086343712780) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 734172511369134104) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 9297996777246626889772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876579) (lf 1564764) (lf 876579) (lf 876579)) (node (lf 68726792364093) (lf 765702100633337892) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1089541) (lf 3227925) (lf 945847186716327974) (lf 1089541)) (node (lf 1269903) (lf 14362632278) (lf 1269903) (lf 1269903)) (node (lf 11953940565910645915652) (lf 131955220676686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 1044950569250971730) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3440961) (lf 134153707094086) (lf 5033517067)) (node (lf 57727112241161) (lf 85772107743256) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 1099000913752653832) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 74772159889416) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 720655664502898824) (lf 3375473) (lf 9003074065242245660740) (lf 720655664502898824)) (node (lf 11142328850567594852366) (lf 117658213859356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 14966636582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 738671708923527188) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 981891931620196380) (lf 10268893333) (lf 10268893333)) (node (lf 16711688345) (lf 119858310889516) (lf 16711688345) (lf 16711688345)) (node (lf 1597603) (lf 1099000916571226162) (lf 1597603) (lf 1597603)) (node (lf 1056863) (lf 134151425392676) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11074117765) (lf 3408159) (lf 108863060230186) (lf 11074117765)) (node (lf 10805813393) (lf 6198808649475800924176) (lf 10805813393) (lf 10805813393)) (node (lf 15503777927) (lf 136353804124246) (lf 15503777927) (lf 15503777927)) (node (lf 62129722712109) (lf 630578718649188360) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9887580933094851559428) (lf 3342663) (lf 15570108508) (lf 9887580933094851559428)) (node (lf 1400875) (lf 9150449835259330035736) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 1062954524816015372) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332403) (lf 6051198665889813790732) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 95668786282536) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 14966669354) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114409) (lf 9932767252) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361547) (lf 1134999476013858856) (lf 10537361547) (lf 10537361547)) (node (lf 855786745484361882) (lf 131953073193006) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241445) (lf 891820491177246788) (lf 15638241445) (lf 15638241445)) (node (lf 2023663) (lf 882795692287361060) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 909820588586516522) (lf 11208302727)) (node (lf 10773096719422698307588) (lf 94567664025616) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979639883) (lf 630578720997998600) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517101) (lf 7305649318299359805448) (lf 16980517101) (lf 16980517101))) (node (node (lf 11610988677) (lf 3359063) (lf 107757508788284) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 9297915703657241051164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 1004418175557320724) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681444) (lf 97865930522636) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 117108525670547) (lf 3441023) (lf 117108525670547) (lf 117108525670547)) (node (lf 1351829) (lf 9298113868637915480104) (lf 1351829) (lf 1351829)) (node (lf 12839492372788973043740) (lf 1826876) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846315739) (lf 8707745989688981749780) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 837769597188259894) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900736126696767532) (lf 8855301948771138011194) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15638257863) (lf 108864469598278) (lf 15638257863) (lf 15638257863)) (node (lf 17249050817) (lf 1044925280483409956) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 108862791794726) (lf 1204357)) (node (lf 221199) (lf 13087801408) (lf 221199) (lf 221199)) (node (lf 581699) (lf 136352327729216) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 115461539381328) (lf 16712016103) (lf 16712016103))) (node (node (lf 11342520453) (lf 3359035) (lf 108864805060676) (lf 11342520453)) (node (lf 100617059360903) (lf 9298113855443775946768) (lf 100617059360903) (lf 100617059360903)) (node (lf 13557596300) (lf 909801897895477256) (lf 13557596300) (lf 13557596300)) (node (lf 16175194287) (lf 108860778528776) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 3211625) (lf 9002920942854914785348) (lf 1187857)) (node (lf 95119165653132) (lf 7822284264148849655836) (lf 95119165653132) (lf 95119165653132)) (node (lf 134704470204565) (lf 891802892548751396) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 8560172032700990390284) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 864780748853870616) (lf 14429905047) (lf 14429905047)) (node (lf 2039991) (lf 8855301941074556616748) (lf 2039991) (lf 2039991)) (node (lf 1990885) (lf 15570108511) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672121417788) (lf 765702102780821540) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630585349) (lf 3375385) (lf 1098969576328626214) (lf 4630585349)) (node (lf 1826967) (lf 14631329882) (lf 1826967) (lf 1826967)) (node (lf 15369674949) (lf 119860995244116) (lf 15369674949) (lf 15369674949)) (node (lf 8255266859) (lf 127550328922204) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476770955) (lf 3547567) (lf 127556905664586) (lf 11476770955)) (node (lf 1333122667058085896) (lf 7822176175558769311768) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 999912930287337614) (lf 9396019212) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303419347177) (lf 1098953083654209544) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87970662154376) (lf 3482023) (lf 1098987168514932806) (lf 87970662154376)) (node (lf 131403384971407) (lf 138548935098396) (lf 131403384971407) (lf 131403384971407)) (node (lf 16711868569) (lf 1004411579695415334) (lf 16711868569) (lf 16711868569)) (node (lf 70926621122665) (lf 7231871355800711905300) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805780629) (lf 1116982328255512604) (lf 10805780629) (lf 10805780629)) (node (lf 33539064487963) (lf 136350985551916) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852597349) (lf 122608834625596) (lf 7852597349) (lf 7852597349)) (node (lf 974943) (lf 801730898994544676) (lf 974943) (lf 974943)))) (node (node (node (lf 13221798021) (lf 3522847) (lf 11409260586) (lf 13221798021)) (node (lf 12953329809) (lf 7822122127965194256400) (lf 12953329809) (lf 12953329809)) (node (lf 1630405) (lf 138553095848026) (lf 1630405) (lf 1630405)) (node (lf 110016824881924623630630956) (lf 8559919828922833928200) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9887652997286160605188) (lf 3293515) (lf 134155988795496) (lf 9887652997286160605188)) (node (lf 32438747488267) (lf 8855392002071987912728) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361361107) (lf 1004392886789505044) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 90169349013516) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 16308986035) (lf 7822257249148155150376) (lf 16308986035) (lf 16308986035)) (node (lf 1126021967331868874) (lf 891817740988891178) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2040041) (lf 129752305074196) (lf 2040041) (lf 2040041))) (node (node (lf 14698111123) (lf 963864889196724268) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 8855274924974350483510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 1004413780731969604) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 8707745998485074772004) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3391789) (lf 111062620389426) (lf 11208417415)) (node (lf 10773348923200854310916) (lf 7084387473004291375120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328513094792527882) (lf 738665112055087112) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104127590573) (lf 9002749773083725561864) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140973579) (lf 3539287) (lf 1062957271447273532) (lf 1140973579)) (node (lf 33538124898341) (lf 7895981168451274506268) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158341) (lf 1062954525352886292) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 111060070252556) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525670533) (lf 1597475) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152365310100) (lf 136350717116456) (lf 134152365310100) (lf 134152365310100)) (node (lf 778327) (lf 13289119814) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 8560235087493820203028) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 13087719478) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 116560715481146) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 122608834805830) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 1044925280483508260) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 9003074047650059616292) (lf 90117)) (node (lf 720662262378037388) (lf 12483584058) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564855) (lf 136351925076026) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 1099000917913403462) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13745036271623) (lf 3457327) (lf 129754318340146) (lf 13745036271623)) (node (lf 15369347237) (lf 8855301925681393827856) (lf 15369347237) (lf 15369347237)) (node (lf 13893197963) (lf 9127583752) (lf 13893197963) (lf 13893197963)) (node (lf 7584211051) (lf 747672311108517896) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301985295) (lf 3490139) (lf 6174670908) (lf 5301985295)) (node (lf 59926403964941) (lf 7822203199355556839452) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045589) (lf 765702102982148132) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980582645) (lf 129751768203276) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910035) (lf 819744752043212816) (lf 1677910035) (lf 1677910035)) (node (lf 65424633159703) (lf 7896026213243641315372) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 14966931530) (lf 843877) (lf 843877)) (node (lf 68727732019261) (lf 747687702123823140) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1335431) (lf 3408145) (lf 129753513033766) (lf 1335431)) (node (lf 86441664369572614215221262) (lf 13825761358) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 8043735292514105196622) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 127550328922192) (lf 15638241449) (lf 15638241449))) (node (node (lf 1138699) (lf 3178813) (lf 127556503011396) (lf 1138699)) (node (lf 8486322024707362447522) (lf 136349106503696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 1004418174752014344) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 127552476479496) (lf 16040714415) (lf 16040714415))) (node (node (lf 44532435656713) (lf 3195245) (lf 8560235113882099269700) (lf 44532435656713)) (node (lf 129753983254668) (lf 7822347314543632957468) (lf 129753983254668) (lf 129753983254668)) (node (lf 12618104422856248672278) (lf 90166329573412) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 1044912086343876620) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330320810210796666888) (lf 756694358065217564) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16711606425) (lf 8043735273822407524396) (lf 16711606425) (lf 16711606425)) (node (lf 1892547) (lf 16375513183) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975724) (lf 108862657576996) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4630683653) (lf 3522841) (lf 9002893904764476096550) (lf 4630683653)) (node (lf 2214830105) (lf 16644595832) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 136353669906516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 1062977062656868447) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3293509) (lf 15570108496) (lf 13624369291)) (node (lf 11342766217) (lf 8855211858086892765208) (lf 11342766217) (lf 11342766217)) (node (lf 184725470322766) (lf 909832137485139980) (lf 184725470322766) (lf 184725470322766)) (node (lf 140753663541480) (lf 8707745983091911983112) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570453523) (lf 3228021) (lf 134148203970640) (lf 5570453523)) (node (lf 1071961176664227982) (lf 7084324435803647606824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 122606687322150) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 765693305882492948) (lf 16712130805) (lf 16712130805))) (node (node (lf 1319065) (lf 837761900606865448) (lf 1319065) (lf 1319065)) (node (lf 67623924949035) (lf 100067235512366) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 6376095804) (lf 7315693605) (lf 7315693605)) (node (lf 2105583) (lf 945846087204700196) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 882798990016872490) (lf 4764803079)) (node (lf 352291) (lf 9297861653864642740240) (lf 352291) (lf 352291)) (node (lf 15637995657) (lf 122605479125012) (lf 15637995657) (lf 15637995657)) (node (lf 139104396091627) (lf 8559955857719852957704) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11610988683) (lf 3211601) (lf 882803389674061874) (lf 11610988683)) (node (lf 129204361732267) (lf 9298275989428408090648) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605092909203) (lf 1004400583371014164) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 9002749775282748817420) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182728842672787832836) (lf 3391869) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 133603213598867) (lf 9298023796645367906344) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718605909) (lf 1062942977796333610) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255266875) (lf 882786895388966932) (lf 8255266875) (lf 8255266875))) (node (node (lf 1286173) (lf 1116987276527599660) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 9298113876334496874550) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449944167) (lf 122608700588100) (lf 7449944167) (lf 7449944167)) (node (lf 8658067569) (lf 909817290051633188) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 90119) (lf 3178761) (lf 7231889380094826070054) (lf 90119)) (node (lf 86321998758028) (lf 1135009371618508858) (lf 86321998758028) (lf 86321998758028)) (node (lf 1441222253865320508) (lf 113262583201856) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13282196226605860044900) (lf 111057050501194) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9740061023700435124228) (lf 3309875) (lf 13556596796) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 7896134284241535614992) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 122604673794056) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 7231889363602151653384) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892722831) (lf 3318163) (lf 134148203970620) (lf 13892722831)) (node (lf 59927477723149) (lf 9150404801462079504412) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916693) (lf 11006631972) (lf 14295916693) (lf 14295916693)) (node (lf 16980549845) (lf 8560090967907697573900) (lf 16980549845) (lf 16980549845))) (node (node (lf 5838921751) (lf 13087408144) (lf 5838921751) (lf 5838921751)) (node (lf 12282388647) (lf 102266124582956) (lf 12282388647) (lf 12282388647)) (node (lf 942183) (lf 1826896) (lf 942183) (lf 942183)) (node (lf 68727329366109) (lf 8707610890496253411364) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597579) (lf 3522833) (lf 891803990382575654) (lf 1597579)) (node (lf 1564833) (lf 14228414548) (lf 1564833) (lf 1564833)) (node (lf 1459212463387459588) (lf 117661569302606) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9150666052579048063144) (lf 134155384815696) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5033271307) (lf 3350935) (lf 13288308806) (lf 5033271307)) (node (lf 1384489) (lf 6346382606463792283672) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 1062954524547579912) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186217) (lf 801715506637062152) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 79724190736521) (lf 3342701) (lf 1098986069003305028) (lf 79724190736521)) (node (lf 61026049777679) (lf 116558702215196) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134423) (lf 1062972118612672548) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 7231862348601457147924) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261025489527685128) (lf 864780749122306076) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1384601) (lf 117659287601196) (lf 1384601) (lf 1384601)) (node (lf 1925283) (lf 105015306485810) (lf 1925283) (lf 1925283)) (node (lf 140754468897004) (lf 11006607396) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 11074084997) (lf 3490077) (lf 97867943788586) (lf 11074084997)) (node (lf 4362346521) (lf 1135043456478969976) (lf 4362346521) (lf 4362346521)) (node (lf 13893165191) (lf 9298276022413756923988) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 6124949611188743929864) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3227975) (lf 127557442535506) (lf 15944059559941)) (node (lf 15637749925) (lf 102264782405656) (lf 15637749925) (lf 15637749925)) (node (lf 1728595) (lf 76972190040076) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 9002956938666584981512) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161191059) (lf 3252619) (lf 1062977062656868444) (lf 14161191059)) (node (lf 11289920815357227327522) (lf 94569274638376) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 67626072694859) (lf 1099000915765919782) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018101) (lf 107762072190996) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107144219) (lf 13087604776) (lf 6107144219) (lf 6107144219)) (node (lf 138001260109995) (lf 9298113871936450363438) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 129749620613180) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 1098968476816998436) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3424553) (lf 882798990822244394) (lf 4765048839)) (node (lf 1400995) (lf 92368640737296) (lf 1400995) (lf 1400995)) (node (lf 1908873) (lf 127556167467103) (lf 1908873) (lf 1908873)) (node (lf 15906726061) (lf 90169080578056) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537279629) (lf 3162451) (lf 1044932977064902706) (lf 10537279629)) (node (lf 129205167055019) (lf 7822176177757792567324) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 1004413777510744084) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867109) (lf 8560036924712169029644) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981046451145187332) (lf 3359103) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2007219) (lf 116559507521576) (lf 2007219) (lf 2007219)) (node (lf 1567320846287716436) (lf 516156) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599019) (lf 1098959680723976212) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129505521685) (lf 1135001672419401772) (lf 51129505521685) (lf 51129505521685)) (node (lf 68723839311901) (lf 9298239977124063477814) (lf 68723839311901) (lf 68723839311901)) (node (lf 6912794663) (lf 1099000917779185732) (lf 6912794663) (lf 6912794663)) (node (lf 8657969217) (lf 9002920925262728740900) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391755) (lf 97867675353126) (lf 77978150488493595035746308)) (node (lf 270351) (lf 963875884313002048) (lf 270351) (lf 270351)) (node (lf 140750441922720) (lf 117660629778496) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196226605860028456) (lf 1062960569982378058) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9731907719) (lf 3473719) (lf 15570108476) (lf 9731907719)) (node (lf 100617059377319) (lf 8043735258429244735504) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906463885) (lf 891787499385962504) (lf 15906463885) (lf 15906463885)) (node (lf 16175194347) (lf 97865662087176) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3309923) (lf 9002902928456405270596) (lf 13892706439)) (node (lf 130303739125925) (lf 8855274910680699322396) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443416773) (lf 122606552842276) (lf 16443416773) (lf 16443416773)) (node (lf 8121147507) (lf 1062926485121630220) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642899) (lf 774708756306296856) (lf 14429642899) (lf 14429642899)) (node (lf 1581239) (lf 7822284272944942678060) (lf 1581239) (lf 1581239)) (node (lf 106994141370981130044981282) (lf 778332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672658419804) (lf 7231889378995314442276) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 872488965) (lf 3277077) (lf 91265639612454) (lf 872488965)) (node (lf 1564827) (lf 14362894422) (lf 1564827) (lf 1564827)) (node (lf 1745093) (lf 136353267253326) (lf 1745093) (lf 1745093)) (node (lf 7315742763) (lf 1062964968028889170) (lf 7315742763) (lf 7315742763))) (node (node (lf 80396297311661228071944203) (lf 3473729) (lf 13556645962) (lf 80396297311661228071944203)) (node (lf 57727112224777) (lf 9150287705672744402968) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 1004393985764278284) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242064) (lf 945830694041911304) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 79724123619464) (lf 3408241) (lf 1098987168514834502) (lf 79724123619464)) (node (lf 11142328850567594819598) (lf 119857237147676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761493) (lf 1004400584578973734) (lf 1761493) (lf 1761493)) (node (lf 9150697582724241866934) (lf 8707601874500905631764) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893321) (lf 10940022812) (lf 10268893321) (lf 10268893321)) (node (lf 1116998272919339160) (lf 8855419034664868462636) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 8929278100447367282850) (lf 107758515421244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007735) (lf 801730897652367396) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 111062083518506) (lf 13221601413)) (node (lf 12953329821) (lf 6420169578360718196752) (lf 12953329821) (lf 12953329821)) (node (lf 127008023109831) (lf 138552827412566) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722662957) (lf 7231754255613330292744) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9887652990688889487364) (lf 3162443) (lf 15838576732) (lf 9887652990688889487364)) (node (lf 32438747504683) (lf 9298023787849274884120) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438002440724053245970) (lf 1062926485121916940) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 81373255860236) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 7822239234749645635624) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 93464864194602) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2040053) (lf 115458653700116) (lf 2040053) (lf 2040053))) (node (node (lf 12550643867) (lf 819749701120606252) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998078634) (lf 136351119769646) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443613413) (lf 891820484734795844) (lf 16443613413) (lf 16443613413)) (node (lf 2023647) (lf 7748515306650433257508) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3244331) (lf 1044928579018293290) (lf 13355786375)) (node (lf 10773348923201055662114) (lf 95667175669776) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 58829174300683) (lf 1004379691844468744) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104396091565) (lf 7453223270889304653832) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11611119757) (lf 3424599) (lf 945863679390810172) (lf 11611119757)) (node (lf 8633913990596238000266) (lf 6862963500321660567580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 81370236551188) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272316500) (lf 9395732492) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295408787) (lf 3473791) (lf 14295408787) (lf 14295408787)) (node (lf 2007205) (lf 117659019165736) (lf 2007205) (lf 2007205)) (node (lf 1567320846287667228) (lf 13154902084) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 16846315707) (lf 945837291111841812) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 864791194952532022) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900734477227884572) (lf 9150449853951027707962) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15638257831) (lf 108858027147334) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 1098968476817162276) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 11140726822) (lf 1335429)) (node (lf 778267) (lf 1080969474624847936) (lf 778267) (lf 778267)) (node (lf 614467) (lf 138551351017536) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 122609640030288) (lf 15638257833) (lf 15638257833))) (node (node (lf 10268844169) (lf 3391803) (lf 111063828348996) (lf 10268844169)) (node (lf 127005875364007) (lf 117657408552976) (lf 127005875364007) (lf 127005875364007)) (node (lf 129755929673868) (lf 1004413776705437704) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943823) (lf 111059801817096) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898509) (lf 3228009) (lf 945863679390908484) (lf 44531361898509)) (node (lf 129753983303844) (lf 105563585773596) (lf 129753983303844) (lf 129753983303844)) (node (lf 1098995421161226388) (lf 1004411579561197604) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798679) (lf 9002893890470824935436) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026202252887867526) (lf 10939990040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953510057) (lf 9150449846254446313516) (lf 12953510057) (lf 12953510057)) (node (lf 1876163) (lf 15571083368) (lf 1876163) (lf 1876163)) (node (lf 114852675792886373586534460) (lf 8560054952304818077732) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 882796791798988838) (lf 1409392645)) (node (lf 1564815) (lf 1135026965952036954) (lf 1564815) (lf 1564815)) (node (lf 14295801989) (lf 8855419056655101018196) (lf 14295801989) (lf 14295801989)) (node (lf 7181262891) (lf 129749620613212) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3178821) (lf 129755928952906) (lf 13624254603)) (node (lf 1333122667058069512) (lf 92369177608216) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1071978770998050958) (lf 14966423564) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731837160) (lf 882780299124572168) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1204243) (lf 3506545) (lf 1098989367538090058) (lf 1204243)) (node (lf 131403384938639) (lf 9298239962830412316700) (lf 131403384938639) (lf 131403384938639)) (node (lf 2040021) (lf 1004413778718703654) (lf 2040021) (lf 2040021)) (node (lf 1693423836756623476) (lf 7748380189865518874644) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10268876937) (lf 1134996726765027356) (lf 10268876937) (lf 10268876937)) (node (lf 67624059232307) (lf 138550008840236) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047258181) (lf 122609103093820) (lf 7047258181) (lf 7047258181)) (node (lf 909407) (lf 882795691481989156) (lf 909407) (lf 909407)))) (node (node (node (lf 7231862348606289805445) (lf 3178789) (lf 127554758180906) (lf 7231862348606289805445)) (node (lf 864779649611399312) (lf 7895909104260166680592) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15637995717) (lf 136355548954736) (lf 15637995717) (lf 15637995717)) (node (lf 13429734148749317144620) (lf 6051198663690790535176) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 86321394720907) (lf 3457359) (lf 134156257230956) (lf 86321394720907)) (node (lf 90068884478223274941366282) (lf 117657945423896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410819158163) (lf 1004393986301149204) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 738667308729532428) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308920467) (lf 102265856147496) (lf 16308920467) (lf 16308920467)) (node (lf 999919527894007962) (lf 105014769614890) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056315) (lf 134150351650836) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 981879287706239020) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 105565330604086) (lf 35738222026797) (lf 35738222026797)) (node (lf 16443547813) (lf 107764957970500) (lf 16443547813) (lf 16443547813)) (node (lf 1827007) (lf 9002893903664964468772) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 11946033202) (lf 13355901063)) (node (lf 11611218085) (lf 9150422809263519252496) (lf 11611218085) (lf 11611218085)) (node (lf 12175328519691862294538) (lf 1004392885984198664) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906676909) (lf 6272640657369000624136) (lf 15906676909) (lf 15906676909))) (node (node (lf 3154255887) (lf 3359067) (lf 1098986069003108412) (lf 3154255887)) (node (lf 24741897609229) (lf 94568469331996) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 1062930883168428052) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114419) (lf 9395896332) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295474325) (lf 734170311808974864) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 138549740404776) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 13288333382) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 1044916484390486036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 1135007172595253302) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 9298113878533520130106) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 1044943972181205062) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 1062939679261425700) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 93469628776486) (lf 155653)) (node (lf 720662262378037388) (lf 13087752250) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564847) (lf 138550948364346) (lf 1564847) (lf 1564847)) (node (lf 66527500754985) (lf 111063492853834) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 22541129293831) (lf 3162419) (lf 134152364916786) (lf 22541129293831)) (node (lf 8412490009117514285188) (lf 9150449830861283524624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772377291) (lf 14966390792) (lf 15772377291) (lf 15772377291)) (node (lf 7584211047) (lf 8560036922513145774088) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956875) (lf 3539291) (lf 127550328799292) (lf 9731956875)) (node (lf 33538124849165) (lf 95667980976156) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135043605) (lf 1004396186398179364) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 134149814779916) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691192343) (lf 837759150552727568) (lf 3691192343) (lf 3691192343)) (node (lf 11437512784544503578662) (lf 100067101294636) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 876645) (lf 655423) (lf 876645) (lf 876645)) (node (lf 68727731888189) (lf 7231871364596804927524) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 1597575) (lf 3440913) (lf 134151559610406) (lf 1597575)) (node (lf 1319067) (lf 13826023502) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 116562057658446) (lf 1728707) (lf 1728707)) (node (lf 16712081641) (lf 129755190755408) (lf 16712081641) (lf 16712081641))) (node (node (lf 1006739467) (lf 3244349) (lf 129755526299716) (lf 1006739467)) (node (lf 8486285992611741450374) (lf 138548129792016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 74773166784520) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 129751499767816) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035172900632860393480) (lf 3244397) (lf 9002956971651933814852) (lf 10035172900632860393480)) (node (lf 1433647) (lf 8043708243428550230044) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 122606553104420) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 1044912086343974924) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 774708756574732316) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581225) (lf 116559775957036) (lf 1581225) (lf 1581225)) (node (lf 1892515) (lf 16376389748) (lf 1892515) (lf 1892515)) (node (lf 140754468946164) (lf 111061680865316) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 1044926379995037734) (lf 4630814725)) (node (lf 2214830097) (lf 16912769148) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 138552693194836) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 1099008066416705644) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3342661) (lf 15838576720) (lf 13624500363)) (node (lf 15637749927) (lf 9297933715856727310360) (lf 15637749927) (lf 15637749927)) (node (lf 184723389923344) (lf 105012756348940) (lf 184723389923344) (lf 184723389923344)) (node (lf 140753663525096) (lf 9002893888271801679880) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10134659219) (lf 3277173) (lf 1044950569250947154) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 7600833269868454576168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 1044926379995160614) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130805) (lf 8560054943508725055508) (lf 16712130805) (lf 16712130805))) (node (node (lf 1253513) (lf 864783498371137576) (lf 1253513) (lf 1253513)) (node (lf 94905178124558541550665754) (lf 105564793733166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 127550328922172) (lf 7852564549) (lf 7852564549)) (node (lf 2105567) (lf 90166127984676) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 93464662868010) (lf 2617368583)) (node (lf 417827) (lf 6346436645261274316816) (lf 417827) (lf 417827)) (node (lf 1908933) (lf 122606687084582) (lf 1908933) (lf 1908933)) (node (lf 16175177963) (lf 9002677715489687502856) (lf 16175177963) (lf 16175177963))) (node (node (lf 86321394720901) (lf 3244369) (lf 8707746006181656166450) (lf 86321394720901)) (node (lf 102815948431499) (lf 6346436651858344083484) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361344659) (lf 81370236289044) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 6272640659568023879692) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187346) (lf 3416479) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 8929061901273685835922) (lf 113260972589096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 1062972119015325738) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 81369229656084) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944730714125) (lf 1116999921515298860) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 119858981978166) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 1044942872669577284) (lf 7986815079) (lf 7986815079)) (node (lf 8658067521) (lf 7748542328248197529636) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 7748398214159633039398) (lf 155655)) (node (lf 87971467526284) (lf 1135014320964337722) (lf 87971467526284) (lf 87971467526284)) (node (lf 11806492703664705601568) (lf 8043735284817523802176) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282160193960349040680) (lf 122609103241290) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9740061028098481635332) (lf 3326259) (lf 655420) (lf 9740061028098481635332)) (node (lf 88859811084653856798556166) (lf 8043708236831480463376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478159274122) (lf 882810539452432392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 7305676339897124077576) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222795) (lf 3514795) (lf 1062977062656868412) (lf 11745222795)) (node (lf 11068532865973856059404) (lf 7084387479601361141788) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134704470319301) (lf 14966620196) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547861) (lf 882782497342455820) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893331) (lf 1116982327450206224) (lf 10268893331) (lf 10268893331)) (node (lf 12282290327) (lf 8855274919476792344620) (lf 12282290327) (lf 12282290327)) (node (lf 942187) (lf 14093639762) (lf 942187) (lf 942187)) (node (lf 68727329366077) (lf 9002758795676143108132) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3178773) (lf 909818389160493094) (lf 1597587)) (node (lf 1826977) (lf 14227767363) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 119860592590926) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 115455097012306) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3375425) (lf 127556637229126) (lf 2885804043)) (node (lf 22542605918217) (lf 6862891440528599253016) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 1062924286098661384) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 8707664918298619166728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417976457) (lf 3211631) (lf 8707908145663846449220) (lf 88520417976457)) (node (lf 11142112669538808283150) (lf 8855392004271011168284) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16577650887) (lf 1099000915631702052) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 738671708118220820) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261025489527668744) (lf 927831143905607708) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 2039977) (lf 8855401020266358947884) (lf 2039977) (lf 2039977)) (node (lf 1990851) (lf 1004418177570586674) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 127554355527716) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 11408998442) (lf 13221568645)) (node (lf 4362346513) (lf 5756068777307456864272) (lf 4362346513) (lf 4362346513)) (node (lf 15503909063) (lf 119861129461846) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 6272523563778688778248) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957921293) (lf 3260743) (lf 129756465823826) (lf 24740957921293)) (node (lf 15637749897) (lf 9297996766251510611992) (lf 15637749897) (lf 15637749897)) (node (lf 50033618231379) (lf 122604942491660) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 1044909887320719368) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013723795) (lf 3375481) (lf 1099005860212703324) (lf 12013723795)) (node (lf 11289920813158002606098) (lf 9150359772062875484200) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357961290) (lf 12819185706) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018101) (lf 108861583835156) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107389979) (lf 1080956280485314600) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109979) (lf 117659421818926) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 129757338239036) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 7305793448880598712356) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 882798991627550762) (lf 9597689991)) (node (lf 1466531) (lf 9297915697060171284496) (lf 1466531) (lf 1466531)) (node (lf 127556637982856) (lf 129755190755423) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104396091621) (lf 738665109706276872) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11611021453) (lf 3277139) (lf 1062947375842820146) (lf 11611021453)) (node (lf 6862972516324592599178) (lf 92369446043676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206032956583854226) (lf 105013293219860) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867093) (lf 93467883945996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268876947) (lf 3383707) (lf 10268876947) (lf 10268876947)) (node (lf 16443138213) (lf 8855392010868080934952) (lf 16443138213) (lf 16443138213)) (node (lf 1567303803656110108) (lf 1564732) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980599003) (lf 882786896194338836) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521677) (lf 11678277678) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570745373) (lf 7822284280641524072506) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040927463) (lf 909835989198389318) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 945846087204864036) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1106053) (lf 3457291) (lf 11140562982) (lf 1106053)) (node (lf 778273) (lf 981890282822516800) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 119859653066816) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1062972121162809418) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11342520455) (lf 3506487) (lf 15838576700) (lf 11342520455)) (node (lf 96218610196615) (lf 116557896908816) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906414733) (lf 1004411577682149384) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 9127297032) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 3342691) (lf 909834882237677636) (lf 13892968591)) (node (lf 130303739125901) (lf 9150422815860589019164) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295802005) (lf 882795693293994020) (lf 14295802005) (lf 14295802005)) (node (lf 8121147495) (lf 1098955282677465100) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159239) (lf 878296495538143256) (lf 12282159239) (lf 12282159239)) (node (lf 1499305) (lf 7896071249239915102252) (lf 1499305) (lf 1499305)) (node (lf 1892581) (lf 1826908) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672658419772) (lf 7305676355290286866468) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409359877) (lf 3293461) (lf 1044926379994873894) (lf 1409359877)) (node (lf 1826971) (lf 1135024766928781398) (lf 1826971) (lf 1826971)) (node (lf 1876165) (lf 138552290541646) (lf 1876165) (lf 1876165)) (node (lf 7449960523) (lf 1062972121699680338) (lf 7449960523) (lf 7449960523))) (node (node (lf 9597722763) (lf 3506497) (lf 115462277578826) (lf 9597722763)) (node (lf 1333088032240467976) (lf 9297861658262689251352) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 131405532684431) (lf 860280996711710732) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323209296) (lf 1044909887320457224) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 87970662170764) (lf 3441009) (lf 945864779573641286) (lf 87970662170764)) (node (lf 96218744414351) (lf 131951865233436) (lf 96218744414351) (lf 96218744414351)) (node (lf 2040023) (lf 122606687060006) (lf 2040023) (lf 2040023)) (node (lf 2039929) (lf 9002749779680795328532) (lf 2039929) (lf 2039929))) (node (node (lf 1253527) (lf 13087506460) (lf 1253527) (lf 1253527)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 122608700391484) (lf 1876069) (lf 1876069)) (node (lf 1007711) (lf 7231925407792333471780) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11074183301) (lf 3473695) (lf 11409162282) (lf 11074183301)) (node (lf 10805780625) (lf 6862891436130552741904) (lf 10805780625) (lf 10805780625)) (node (lf 118211393151111) (lf 131956025983066) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930605) (lf 630578719991365640) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887652997286160605194) (lf 3195211) (lf 16375513180) (lf 9887652997286160605194)) (node (lf 25841543503883) (lf 113259898847256) (lf 25841543503883) (lf 25841543503883)) (node (lf 102158438020455122562727954) (lf 1062972117002059788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 666609716033650700) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 3473785) (lf 14161436819) (lf 14161436819)) (node (lf 16308953267) (lf 100066832859176) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855819) (lf 122606955495466) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 9932865556) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698127515) (lf 837764099630121004) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998078618) (lf 138550143057966) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676933) (lf 1004411581708681284) (lf 15906676933) (lf 15906676933)) (node (lf 2023615) (lf 882795693092667428) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 11945869362) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 6863008529720864587792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063694914) (lf 1004384089891045384) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177901) (lf 738665111048454152) (lf 16175177901) (lf 16175177901))) (node (node (lf 6346382602072256233604) (lf 3473751) (lf 107758314094652) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 7084324429206577840156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 122605479362580) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 107761535320076) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537345173) (lf 3506559) (lf 10537345173) (lf 10537345173)) (node (lf 2007189) (lf 119858042454056) (lf 2007189) (lf 2007189)) (node (lf 1826911) (lf 13154115652) (lf 1826911) (lf 1826911)) (node (lf 16846250203) (lf 81370035126292) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 981884785264377910) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900736126696652828) (lf 9298023806540972556346) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 16040911047) (lf 1004418178912763974) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 945846087875969060) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 115459861659686) (lf 1597573)) (node (lf 188431) (lf 1116998271643877440) (lf 188431) (lf 188431)) (node (lf 680003) (lf 9298239982621621616704) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 12818546768) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11342585993) (lf 3440955) (lf 13153992772) (lf 11342585993)) (node (lf 127005338427527) (lf 9298122862643030704144) (lf 127005338427527) (lf 127005338427527)) (node (lf 15839346828) (lf 105012487913480) (lf 15839346828) (lf 15839346828)) (node (lf 16040943791) (lf 9127460872) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 3309929) (lf 107758314192964) (lf 44531361898505)) (node (lf 1062944631225090188) (lf 8855301932278463594524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 122606553006116) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 909804096717406220) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 13087473688) (lf 1253401) (lf 1253401)) (node (lf 12953510041) (lf 9298023798844391161900) (lf 12953510041) (lf 12953510041)) (node (lf 1876131) (lf 15839256684) (lf 1876131) (lf 1876131)) (node (lf 139105067245805) (lf 97867541135396) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 7748515307749944885286) (lf 2483134469)) (node (lf 1826959) (lf 16107462768) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 9150566961834990714964) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 129757338239068) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3195205) (lf 134153975529546) (lf 11476787339)) (node (lf 11342766245) (lf 6862963498122637312024) (lf 11342766245) (lf 11342766245)) (node (lf 1071978770998018190) (lf 882810539720867852) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731837160) (lf 7748515291257270468616) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1812111379) (lf 3539313) (lf 115454895603792) (lf 1812111379)) (node (lf 855780147877691534) (lf 9298275991627431346204) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1745049) (lf 91265841102886) (lf 1745049) (lf 1745049)) (node (lf 1693419988264583272) (lf 9002758786880050085908) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10268876937) (lf 1135014318951071772) (lf 10268876937) (lf 10268876937)) (node (lf 33539064422427) (lf 9150666019036560490540) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047258149) (lf 6375997500) (lf 7047258149) (lf 7047258149)) (node (lf 115457138689183988937637950) (lf 891802890870947876) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3195173) (lf 129753781469226) (lf 1105927)) (node (lf 1335331) (lf 85771570872336) (lf 1335331) (lf 1335331)) (node (lf 13356277897) (lf 138554572243056) (lf 13356277897) (lf 13356277897)) (node (lf 13429788193594314407980) (lf 81372987424776) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731940491) (lf 3490127) (lf 882803388063383602) (lf 9731940491)) (node (lf 90068884532266470469812234) (lf 119856968712216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133604958691475) (lf 12819005460) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880275) (lf 7231862344203410636812) (lf 16577880275) (lf 16577880275))) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816619585683) (lf 9297996775047603634216) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126021967331868826) (lf 1004418177033715754) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389615707) (lf 7231925398996240449556) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 11544059948) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 7822347328837284118582) (lf 35738222026781) (lf 35738222026781)) (node (lf 15369543845) (lf 122608700489796) (lf 15369543845) (lf 15369543845)) (node (lf 9445859000902036996286) (lf 7748524313849688014884) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 115460666966066) (lf 13356032135)) (node (lf 11342749829) (lf 9297996761853464100880) (lf 11342749829) (lf 11342749829)) (node (lf 99740291233317385788735498) (lf 1004393985495842824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484269) (lf 91268592222216) (lf 16980484269) (lf 16980484269))) (node (node (lf 5301739535) (lf 3391835) (lf 909835981346619452) (lf 5301739535)) (node (lf 59926403964965) (lf 8855211860285916020764) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135158293) (lf 1062972117538930708) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 115458116829196) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295408773) (lf 878287698908119056) (lf 14295408773) (lf 14295408773)) (node (lf 30239992635415) (lf 7822203208151649861676) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 14966898758) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 9003056024455457079316) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 864793393975787578) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 117660227125306) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 1062958376529264710) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 1098968476817260580) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 6567806593440074252326) (lf 286725)) (node (lf 87971467575444) (lf 1080966176089964602) (lf 87971467575444) (lf 87971467575444)) (node (lf 1581121) (lf 9298239979323086733370) (lf 1581121) (lf 1581121)) (node (lf 66528037642341) (lf 122609103142986) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 22541666230281) (lf 3227955) (lf 13153894460) (lf 22541666230281)) (node (lf 1368103) (lf 9298023783451228373008) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 860285394489851912) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 93467615510536) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 3244381) (lf 134148203872316) (lf 9731956871)) (node (lf 59927477723173) (lf 9150368772665060474908) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916741) (lf 11006369828) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461525) (lf 801717703512834060) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838675991) (lf 864780748316999696) (lf 5838675991) (lf 5838675991)) (node (lf 11437512784544503578646) (lf 7084387488397454164012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 827459) (lf 1564752) (lf 827459) (lf 827459)) (node (lf 70926889558125) (lf 747687703466000420) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1204363) (lf 3457297) (lf 7231925408891845099558) (lf 1204363)) (node (lf 1319063) (lf 1135020368882270286) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 9150539936938691559502) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 129757338239056) (lf 16175145129) (lf 16175145129))) (node (node (lf 1812045835) (lf 3277117) (lf 134153572876356) (lf 1812045835)) (node (lf 8486322021408760414342) (lf 9298239956233342550032) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028331806795) (lf 122604674056200) (lf 61028331806795) (lf 61028331806795)) (node (lf 1974385) (lf 134149546344456) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512728588) (lf 3260781) (lf 1044942872669552708) (lf 10035389081661512728588)) (node (lf 25841409253391) (lf 113260167282716) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134471) (lf 1044925280483532836) (lf 14430134471) (lf 14430134471)) (node (lf 16712130743) (lf 6125057704176870785044) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261025489527685140) (lf 819744752848519196) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1581209) (lf 8855392013067104190508) (lf 1581209) (lf 1581209)) (node (lf 1990891) (lf 1004410480989077554) (lf 1990891) (lf 1990891)) (node (lf 140754468946156) (lf 11006509092) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 9002956955159259398182) (lf 9463472261)) (node (lf 4362346525) (lf 16913031292) (lf 4362346525) (lf 4362346525)) (node (lf 14430101703) (lf 9150666041026793046100) (lf 14430101703) (lf 14430101703)) (node (lf 16846250187) (lf 5460866824533992112136) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 16375513168) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 95667712540696) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271052884099088) (lf 76972189941772) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1990771) (lf 1044909887320621064) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 3309941) (lf 1098993765584699474) (lf 10403094675)) (node (lf 1466419) (lf 7822194198753371848744) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 1044957720237375526) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130793) (lf 97866467393556) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269787) (lf 981877088682983464) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 113261375242286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 129749620351036) (lf 7852564517) (lf 7852564517)) (node (lf 2105535) (lf 1044925280483246116) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 1044928579018129450) (lf 4764852231)) (node (lf 1351843) (lf 7084306408210998558736) (lf 1351843) (lf 1351843)) (node (lf 1613961) (lf 122608834625599) (lf 1613961) (lf 1613961)) (node (lf 16980484331) (lf 6125057697579801018376) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940485) (lf 3260753) (lf 97862709542962) (lf 9731940485)) (node (lf 129205167038635) (lf 6862945485923151052828) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206034056162730178) (lf 1004410478975811604) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 91268860657676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981044251920580612) (lf 3506557) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466533) (lf 7896161319033439420456) (lf 1466533) (lf 1466533)) (node (lf 68725718605853) (lf 12819251250) (lf 68725718605853) (lf 68725718605853)) (node (lf 114248065300118170422165562) (lf 81370034962452) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 33537051025429) (lf 1135001672419213347) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221912093) (lf 8855419040162426601526) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274567) (lf 1062957271447494724) (lf 7047274567) (lf 7047274567)) (node (lf 8658034801) (lf 909817290856939556) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 765703202292449318) (lf 155659)) (node (lf 270363) (lf 927847087293972544) (lf 270363) (lf 270363)) (node (lf 11806492703664705601568) (lf 116561118134336) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 1044946171204460618) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9740061028098951421958) (lf 3359031) (lf 14093533244) (lf 9740061028098951421958)) (node (lf 88859811120682653817520134) (lf 113259361976336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906463941) (lf 1004410478170505224) (lf 15906463941) (lf 15906463941)) (node (lf 7449731119) (lf 765686708812726280) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3162467) (lf 1099008059235991612) (lf 13892706443)) (node (lf 11068532865973856010252) (lf 7822257242551085383708) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 117112149942421) (lf 1004400584444756004) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 76971183144972) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10268893319) (lf 1116999919636250640) (lf 10268893319) (lf 10268893319)) (node (lf 16577388711) (lf 9150422824656682041388) (lf 16577388711) (lf 16577388711)) (node (lf 876611) (lf 14966997074) (lf 876611) (lf 876611)) (node (lf 68727329235005) (lf 93469494558756) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 91264834306086) (lf 7158066364012550996100)) (node (lf 1269911) (lf 14228676692) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 8855419053356566134862) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 122609640112210) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033385995) (lf 3408193) (lf 129755660517446) (lf 5033385995)) (node (lf 57727112241189) (lf 7084252369413516525592) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 1062972116733624328) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186193) (lf 882780298319200264) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 720655664502898824) (lf 3285391) (lf 9003056050843736145988) (lf 720655664502898824)) (node (lf 11142328850567594852390) (lf 9298113862040845713436) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430036119) (lf 12819152934) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 7748371182666264117268) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 981874339434151964) (lf 84122774184073) (lf 84122774184073)) (node (lf 2039961) (lf 9298122878036193493036) (lf 2039961) (lf 2039961)) (node (lf 1990819) (lf 1062954527366152242) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 129753378816036) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 107763548586026) (lf 10000375941)) (node (lf 10805813401) (lf 83572547584016) (lf 10805813401) (lf 10805813401)) (node (lf 14430036103) (lf 131955757547606) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 76974940848136) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 3293511) (lf 134154512400466) (lf 80999653353768227677749252)) (node (lf 1044928033423917192) (lf 105563317338136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 63228026216531) (lf 1044912086343999500) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 1098953083654471688) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161207443) (lf 3408249) (lf 9003074085033454960744) (lf 14161207443)) (node (lf 11289920815357025861650) (lf 9297933724652820332584) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104575551798932480008470554) (lf 11409285162) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712114409) (lf 111060607123476) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361555) (lf 1116985077504344104) (lf 10537361555) (lf 10537361555)) (node (lf 138001260044443) (lf 119858445107246) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 134155384815676) (lf 15638241477) (lf 15638241477)) (node (lf 2056383) (lf 7453367401470543560740) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3506473) (lf 9002893906963499352106) (lf 10134560903)) (node (lf 1351717) (lf 7822194185559232315408) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 860264503768612872) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 7231862342004387381256) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246853) (lf 3293523) (lf 8707908135768241799218) (lf 10537246853)) (node (lf 8633913991695816810658) (lf 9150341751067296202780) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206034056095482002) (lf 122605479264276) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306045013) (lf 7231889365801174908940) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10537312403) (lf 3408255) (lf 10537312403) (lf 10537312403)) (node (lf 16443138197) (lf 9150539916047970631720) (lf 16443138197) (lf 16443138197)) (node (lf 1567320846287716380) (lf 778300) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980598971) (lf 8560172037099036901396) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 13087653934) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658630518499585654812) (lf 105565599039546) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16577798375) (lf 909835982755938374) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 90166128148516) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 107763280150566) (lf 1138821)) (node (lf 221207) (lf 12886237248) (lf 221207) (lf 221207)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 1099000918181838922) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731907717) (lf 3522871) (lf 16375513148) (lf 9731907717)) (node (lf 127005338443943) (lf 9150539902853831098384) (lf 127005338443943) (lf 127005338443943)) (node (lf 15839346884) (lf 909832137216704520) (lf 15839346884) (lf 15839346884)) (node (lf 16175194319) (lf 107761266884616) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 3178857) (lf 909834883042984004) (lf 7600842263877932630150)) (node (lf 130303739076749) (lf 9297996768450533867548) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443416725) (lf 1004410480049553444) (lf 16443416725) (lf 16443416725)) (node (lf 8121147479) (lf 882782498953134092) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 837759151089598488) (lf 14429642887) (lf 14429642887)) (node (lf 1499289) (lf 105564659515436) (lf 1499289) (lf 1499289)) (node (lf 1925349) (lf 15570821224) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658288700) (lf 765702101975515172) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483101701) (lf 3326229) (lf 1062940778772791334) (lf 2483101701)) (node (lf 1237135) (lf 14631067738) (lf 1237135) (lf 1237135)) (node (lf 1613957) (lf 117661971955796) (lf 1613957) (lf 1613957)) (node (lf 8255266891) (lf 1099000918718709842) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403029131) (lf 3522881) (lf 13556744266) (lf 10403029131)) (node (lf 1333122667058085924) (lf 6346436649659320827928) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1071978770998051014) (lf 12818939916) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507192107241) (lf 1062924286098374664) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87970662170760) (lf 3457393) (lf 9002956972751445442630) (lf 87970662170760)) (node (lf 131403384971431) (lf 136349911810076) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761433) (lf 1004410480183771174) (lf 1761433) (lf 1761433)) (node (lf 66528440393833) (lf 91269397528596) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520954912905) (lf 1080953531236483100) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487979) (lf 131952938975276) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 108858027065404) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 7453286336677250744356) (lf 974959) (lf 974959)))) (node (node (node (lf 13221666949) (lf 3490079) (lf 115460130095146) (lf 13221666949)) (node (lf 12953329817) (lf 7084252365015470014480) (lf 12953329817) (lf 12953329817)) (node (lf 8486466157489704943750) (lf 136354072559706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 630578720796672008) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887652997285959254020) (lf 3244363) (lf 129757942218856) (lf 9887652997285959254020)) (node (lf 58827026571307) (lf 116558433779736) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410953392339) (lf 738671709124853780) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 6125057699778824273932) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 7084387486198430908456) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 1004410480452206634) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 127553281785876) (lf 2105593) (lf 2105593))) (node (node (lf 12550627475) (lf 864785697394393132) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998013082) (lf 102266795671606) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676901) (lf 909834889686761540) (lf 15906676901) (lf 15906676901)) (node (lf 1958111) (lf 8560172045895129923620) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3375405) (lf 107764085456946) (lf 13355835527)) (node (lf 10773348921001831055364) (lf 7822239221555506102288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175256455500754599946) (lf 860277697908342792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980484325) (lf 738665111853760520) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 3490135) (lf 1044942872669356092) (lf 1171471)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 1044916484390510612) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250566740) (lf 108861046964236) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537312389) (lf 3539327) (lf 10537312389) (lf 10537312389)) (node (lf 16443023509) (lf 131952670539816) (lf 16443023509) (lf 16443023509)) (node (lf 778331) (lf 14966882372) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 1098959680724140052) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 12215148598) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 113262180548666) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 108858027245638) (lf 16040911015) (lf 16040911015)) (node (lf 1157563659344281792) (lf 9002956954059747770404) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 11140825126) (lf 1138823)) (node (lf 778263) (lf 1135012670153392192) (lf 778263) (lf 778263)) (node (lf 1614019) (lf 9298276011418640646208) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 6376095824) (lf 16175145189) (lf 16175145189))) (node (node (lf 11342651529) (lf 3506491) (lf 115461874925636) (lf 11342651529)) (node (lf 127005875298439) (lf 119856431841296) (lf 127005875298439) (lf 127005875298439)) (node (lf 129755929673868) (lf 74773166686216) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040911055) (lf 115457848393736) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143082815497) (lf 3342697) (lf 1098986069003206724) (lf 18143082815497)) (node (lf 129753983303820) (lf 9150449837458353291292) (lf 129753983303820) (lf 129753983303820)) (node (lf 47834326425623) (lf 945846088077295652) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 9002920912068589207564) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 1116982327987077144) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688375) (lf 7822347323339725979692) (lf 16711688375) (lf 16711688375)) (node (lf 1925351) (lf 15838576735) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 11006345252) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3473689) (lf 882796792604295206) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 16107724912) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736550504854511682) (lf 9298140914424935563348) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 134155384815708) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3227973) (lf 14093533264) (lf 13624270987)) (node (lf 92919941079177) (lf 7084324427007554584600) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 891817738975625228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124990184) (lf 882780299929878536) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3422724115) (lf 3178869) (lf 1098993765584617552) (lf 3422724115)) (node (lf 1071961176664260774) (lf 6715389554328785485864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2039961) (lf 122606687223846) (lf 2039961) (lf 2039961)) (node (lf 1693423836756623464) (lf 93468420816916) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1253525) (lf 774711505823563816) (lf 1253525) (lf 1253525)) (node (lf 67624059232299) (lf 9298239971626505338924) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852630117) (lf 14965932092) (lf 7852630117) (lf 7852630117)) (node (lf 2105595) (lf 909817289648865316) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 134151828045866) (lf 1006706695)) (node (lf 303139) (lf 8855139796094808195088) (lf 303139) (lf 303139)) (node (lf 1908935) (lf 138555109113976) (lf 1908935) (lf 1908935)) (node (lf 13429788191944845590572) (lf 7231790284410349322248) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293049483) (lf 3539279) (lf 1062947375842558002) (lf 95118293049483)) (node (lf 102816082665643) (lf 131951596797976) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361377491) (lf 9932890132) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 738667310877016076) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 3277179) (lf 15944596496389) (lf 15944596496389)) (node (lf 133603213631667) (lf 7822284270745919422504) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126021967331803290) (lf 93464864456746) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8389615675) (lf 7453286327881157722132) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 13087637548) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 116560447045686) (lf 68723839311931) (lf 68723839311931)) (node (lf 9003074085041038983332) (lf 1004418178778546244) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2105473) (lf 891802892347424804) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3408175) (lf 11946131506) (lf 7305658333200028598407)) (node (lf 15369314469) (lf 7822284257551779889168) (lf 15369314469) (lf 15369314469)) (node (lf 14698537163) (lf 860280996443275272) (lf 14698537163) (lf 14698537163)) (node (lf 9298240007368016167084) (lf 747672308961034248) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301723147) (lf 3440987) (lf 111056043720764) (lf 5301723147)) (node (lf 33538124898317) (lf 9150359765465805717532) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045637) (lf 1099000914557960212) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662549) (lf 9395994636) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822122132367603810436) (lf 756694357259911184) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633258023) (lf 95669054717996) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 13557555274) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 6272640672762163413028) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 927848738104918074) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 119859250413626) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 1062958370959122502) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 8707908128071660404772) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p38596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424953c255026d4a960e98202a5471bcc950c42f253f230c4a34f3d827e49f279ccf391e794a76129841284af095c209529b906a251a19dc7dd067608fa94cc07d0bfa115a94bc111021a00ba217c417085d4a567aa903da12207bc77f4f3b8eda1e92275c42509d53ce679c8f3b0a0a40f279cc4fd09f23ce2949c4050212462a948c26700964984947c59505094a3613385f324120054153528b848e0f74944c1c903f54a1e28284fd2245213645c884ca50b1dbc1e9528385d60f4a798cf311fa63cac27b8fd4a5031a5434985b292a3254c4a8527f8be618aa2eec0710092028202cc5dd00b149f620b804302ce3b3c21744eb8dca13aa5cdcb9b163e2c541ed8afe81bf074406f8202a08f1fbc33987a29e7b3cf482384fb2085442667f8e3709f637aa7b5cf6b221213ec87d527ba14e3d6c27d90ce89d7055427552798aca315a2a7c1cb099a153a92cc4230c9616ca5cdd25917360f745c7527780a20c5c14252758b46009415343d588020f52939c04b00e20282938c14b09d949be00e8025014149b692e9260a4d701240bf926980420282933c57f0a8149961b2802f05d2498e0ed83d6a4c301c4153525f8afa15fc273525d8bf617dc3ee525b85be0f4a1a6c265069949661f083e717e5495e1858ed8a4ab10940a584eaa4a71dbc1ea4f31a4a63cbc2798f30a4a7140427d8ff4a3ab1fbc8ea5251884a13aa927c91d101f242c407524da2264464252911ea2e709a42f982a290fb45cc43e524b81f60cca924c25124890f5e20083d6a48f10043b783d6a48b074c10452438c960314179524184a203a409a4343880a0d0a91fc5bb0c1d48f619f923b8d421a742d9442b882e10aa91cc26301520b7291bc5bb085d48d63f1879690eb106c31d8875245d48ce01f8430a463100436b86db07a548be13180b105b910c62e084309187242c4614835921620d2916c41703e2466c8e98ecf918a20de455883680b301641424ec99d923b3c27c8ebea457167c2d0877aa2cf17f48b352298f961f3422384b6a44f172c2f991f2853b1f3c3e5829d068948963f887a6a4471a241fe80fb066124ce4b18965126548860848134a43f1fc4209440d8fca103290ec2590825486e20b85c1085947062df8037238146ce05491b2a2ef16fc8bb5219a3e61fb43ee5217884216042bf8456910b02c416d413992b62212099c139045204ca90ac10b0261484e90985c70b8644c2909cfd90b7e3f6a908cfa1055a405a907c15509dd0e1e1fd8386a41b00e421680892417203445e52098ba20a12903c039085948162108077022a115a901c38b22cd48062e891ff862247f60288284a3f715fc8b6802f039e08fa8fcc96d10f947de115823b026147d679482ad1e6d211e4b28846a3e71dac3b485b2a3e309648f7c109026d47b67d3901b055a3a72142c26705090a9613482a4a2cf09a48b351eb8b9a1d4431551e98eda1e9a8f3c42104b204dc03b810b08ad47960e585528977160408a84baa3c71dc426c855ca3c3042409951df84b204da8eec3fb05121a24199821d0711476e0279181005d47663b281cd0789475e200877723ab1a4c3ee420d8afa10043bc87dc8417082c112820ca35b164c8d6865ea3a7141409f8168a3a316f413b51cf8bd601ac22251cd818216942d1859f05ea075c01751cb855a47268ad91c78116471642e880d92ba20328e1c6990d81470612f91bf860e09e28dec92510bd46ee12f82b304ed46e6478896d107146de159915aa36b1e2c32f51b38066048406951b18ff622ea8d7c593235b24844ad890ea3571e2c28186f491a7097c01e88d2a3531ab48d3c6310cb546960a4802ea347097c17c8278a34303d40ff8201047d467e216865f233b22fc492c94b1249200e40189450de9234e184827884eb234c4ad88ba836f00fc13182fb0b9209d20d7c1b7035e08fa8cdc5c500861414218519989fa05040b451978b8e09e28cac16923272184419c92f106546460c3871703561cfc8c7c841121a255a8c6c6430b6600ac179518b8d320d0a8c4c3fb030a1c641c4873f0eab223c4b6894c8e8f16cc179877306b20f52362c0b901e919863a387550fb919762f982c5071a01e415345858cc2161432e46bf8d7e1f0c36251878c62197a8c2c77707a5460e2c4860ca303051c0a2823ea2ff22144ad893e89771a8c25d517d880a0d023d5c5810d4612fa3d4c7a90f7e1eaa8b8c07b005d0026004800322e123662c084ba919f242c467487191b221c28b9c96d1261231e4ad88d28ff71fec4634007800e00148b9517b92b621c28bcc8c911a945de3c6865e91db200c47651758012000448cc5e708851ffe3ff8918a2e70edc367834e9113200c44448c98ffe23228b8c63108f121d623c880710e923664ad8920867b101419e4807900e2362433c95b10cd45be4438873929621ca413c939104d45b60c98197005d063e0ca8191005d06360c7818d005d104e1ff8412a2d71db40ea855ca2d31b042e586c2a2cf01f4153516584a6104a8b1c89912da2582207c3f7081d4586113822f0411457e13480250b460aa28aec229046208228adc25f04e945663e387bf03a60f528abd0950d5a424a8aad0830d5a42028a9c7c70f8a3b4603a8079047d391e8a98e47006600dc7684e47a2a6396c01e8e46a2a700d401d80411c91454618083071f1d) (ReplayFast.packedGroup 6 0x4d3e0e4934d8ebe0f1a9a5c64305dd4d263f29344a68f1fd43615345881e1e649a1c92f115d4d06075930aa67f1db499ec1d525d905e6077817904094cee23784aaa6730cf41a1869d05e54cde3389310a66b3e9c999c5c926630114214932f84ee4cb643288c4a657103c994d2c503554c9e3bc8560a64b02748f8532382c2069a990c71f0316149298fc6750d7d4c7620792d3024d4c6e3b981d706c60f6298cc109262f0b7c8be531583be157a989c6752623189c35f530f8f324c364268968a61702740995309821604da983c1cd0eca0f1a982c2ad02494c0e04d92a6a60311242d952ff80e20a928d8d1b108854bf617e9004a5f717cc15252f9a5a6103a97bc18703554bd60ea855ea5e708c409852f18396159c977c75d0aa54bb623f855ea5d7170c18488d325d346f432f52d581d6094496a52e78906031a972c47f09754b8e0758134a5c311fc96fc1df0ef2157a96ec44709714b6e0b081faa5b3091c96bc7eb081d4b560858134a5a720a445a52d1821245f2187c40f061e4b3e43d88b28e0f19dc38387a0a59b072c0fe52cb82124b0237bd29f0ded24f645b893ca5931fe445d52c7908e20ea962c84111694b0e2668550a5831a648be52bf8d4645f295ec68f06654a0e2828e5c905704a441586b4a4db23b4460526585623eb292dc6cd1f51495e4618854a49701b4037823ea47b172c31552378446244a415c82b127948b634b84bca44f011c07a920d803e0282903c5c5254547964a28592a3ab172c93f49398eba24e28e9c0fd025147467d085c51f61472e27c8f4aa36b1a6419f51b39d4a170474b479b925e1e6a3a3c26b0e8d46ae13692648677101419d51a1809e46828cfc417233d0d061348340a347101491e519784d249b28c6c417241925de01b91ca8a9f15dc2a7497584d646324b9c5bf235525c62df91b492df1014941496d807248da3b5c76b23a921d6058887492d70c1c92b496587fa492a4b1c40524b5257e1349226881b0fdc2064431882e10c24aec417240d256e021922c910b18ec4424953860646ca4a5c7f50d8124e62bb91e49233106448c490d8082465a485c5c72345240e12f91d09173010c8e9427184be09c2208c3f708210cc61fe833085bb098c16e42db84c60b6a23ec41b08f910fe20c843e888b1064222438987f60e22147c261051d0a36130828c85230984148433387fa0cca196c3fd065911e620d8478870b0fec1c2432f87fa0cba13bc25f04ed09ce12f827284f3097c13c434f84ca0d3a1a5c2650695102e1fb840a88130fdc204442d882e10b2214c4170851134e20e84d28883106422044438832110a268c41d09a1154e2bb8552895715ec255454d8aee1532427c8b9109d22de45c88b6914322e445048979172225a421c8b9108520ae45c882a84472434111484b921a212a46ec90d11b922ae4868902905324344144841921a2102009c8ab002522a645588a890cb22ac432481f9156207a408c8ab10212236455888c900b242c40248e9921623a240ec90b103923be48588ee901324e44044937927224da46dc93911b5220e49c888290f724e443d486d927221b2479c95311e502ce4b280b2925f25944b148fd92ca23f244dc965113521e64b28878921f25b4487481392da204a47dc96d11f523c64b688f0913325b444c488f92da223a3b3c92f0ecd25164978944921324bc48448a7925e229a483c94b120d23964a588e491af252c46b48a59296229240cc94b10311a464ae869091c72574471485992b621623fcc95b0ff123ae4ad88ea8f7b25cc3de492d92ee1ef248ac96f0f79244e4ba87bc922325c43de490f92d61ef23b3c95f0ecd1a4649686908b2724442c94859921e164a42bc9150b25215648985928447215c111485390aa088a427c8590445205642982229027213c11140b3902602ca404c8150165004e4048012900b201400948019002004a3fec7fd00251fe63fc8012a37f097c2df91be878b0fe41e243c787f20f1a2a8c5770aa114862bc85208a4715e429145258af21492256c57b095911de20d847688f7106c23d4475883611d226ac41d09a94a4615f9290a51b0b04946528588024a12939c2bf24e549861349260a4b309ac92c52538802494a924c0eb249149c62129270a40717f4901522f8c7648ba94cc25924410a76088829ca41f1b94907519b882e466a469c5c311a547661fc91d8a39f10648e751e38afa478a8c5c405231546162009184867f101419f4345880a0d1225fc581097d0bb613582ec85e309ac17842ef84d60bba2acc57d0ab11236211848c8973160425c44b78b0212da25ec58109790e46201839089cf109427343d988020f621e9c40107a50f4620083d0854f09a415342a384d20a8a154c26905510bce13582f289df109427744e9884a13a2150c269054114c62bf8530a2cb10048b2436584da0d9217ac26b05e9115e210845689db109427645618afa15822aec57d0ab9156e2be855a8abf15f42af527788424a6293ac5d724ed497e212925ea48709ac92145b18b6249d295dc253243d1976134865ca5733ec42828fa0a56f1a6436152b5826e01d4152483d92a620f21a0c2a1054e17dc1a052b3867a044408480a090a3214411152b1808610ba957c1691d9e10ba435c95310d54ab644a88f7921a23da448c95311214aae34c86bca553)) (q (ReplayFast.packedGroup 6 0x10faa3ec6ad0cb551ee058863b08f551e6461842ea8ef515413c5475912a21040d3547390c6207406b5471928a1bc2a37c6d90e1d51b63f09188a8d7055437283648cb3249432c546984e2519ea2d80d2a8cb000c00282dd22de0d3aa31c401080a5142a30c401080a4d2aa2fc0a901ad51761db834ea8b7206442f5459a8aa09daa2bc90328ab218ca29c8c308594ab695691a4a8a302e4176544f83e205a2222c5e700c61112a26c04102ce464c13b544b8bce48faa24c52724a9511e13c86f3288b251443054438d9e1bcaa20c403080a50fe03882a0a87b1a24359543b87f21d7c4875439911e22b298ec7eb049a4c72a1bc8b7125950d60228429265b4cb48ad543384d609a419f543189c614c29b3c6e326cd50be3af8798a77f00bc94b93bea85b0104138542ba2fa0d0c17182970b6550a611488d8a84f1f043e886bca84b03ac1288208a8470234a10d1c504ed507e0308039011a482c2155171847e053c8b8541d887a1804236541b83be1de42ae5419820a041c01752d3a5a61042a0bc1c9078b1d7c1e254158e5e0e428a9c7c322a60d0aa07c4330a35469638f818b071145961a193390f8645922d8c1090b6246948f8540d830e1c5c29153e391222272992c3470dd20de2987c5c9085d4a661f2930e8b630e4c9929299017209ac084825908261efc3e183430b6247c4023807124c200bc2cf93e305e6075c9ffc35707a94f8e0769298a3b702e413591daa683159c2b28c44a67f061438c8388a66f066429853018e2e1cea5c1c185030e2e0a0a7c153029e08fa96ac17b040546968be833d0d420e941c992609d8f1d742b19234980710040e9823e9547044c34b8ec69543074c1eb4a7b83aa12142af498f8f7e1dcc3bb91690b6505e60bc8171005d07464c7933725aa1d1c0e88a43148229ec3b781d324a61e9c3d486db0f8612f446c844909021c242d94a7ba7fe4b549808aa327c64cdc96a8747267e4ffc5dc930115422a8a4c7d301266e4b543a3933f27fe2ee40878113022a2f4c344898f1482290c53d8aa1874a300a53dc2312349263e11880f7131a263c550934114f646968d29252a6830b4c198887f1136503c1d28a84a6034cdc62d52d5a5aa4c020e8c1d126034cdc9a0874798b62a8c2608c3283a34cdc9ff92bb25aa074499f8bb90e8e500462d930118062a8a980d30128031a8c08a84bca6034ddc8ae887b018a12e23a3c64f0192124c07084bb10f64ddca0041d18e8e4cdc33b866708424aec32793ff089250341778a410b660744a004c039832300c62b83db039a4c020e8c0c9089610842d781d0a5cf0bec68441d1a8264574a0a802f03a24b9aa0ac16f0415504e0778177041550467cf8ef305f641328d2c22922ba081c07791a4a81b112433b866708421dbc0e9925326ee09b443d940d0b654f7e0c593dea81f0f6c1699306a81b043c24188d90dfa502e3e187a48e8f19dc333842127fe10149ee86a3022a12ec95f81d30686120c14b8746a8130f1ca02840ea80f0f1ca02c89b115d500e05c887aa803306462d8bb917a621dc601487b8c860bc243bc68907b60b4c186887710f647e4459833104264b5a3d7c2d307b60c3443b887b23f222cc19887af081d4ffe33e80f304f60c8a9fec1d324a54fee12692230fd647e49e5c8ad08214c569ed81df262a0f5a980cc0317722f4c3b293ca8e0f10cc3b6847f25da1c1c2ac849704621364333930109714de64879378a7f3044414c8342a6f74dec09353f7808e03d29f2c6a327c94fd619e823707214fce10b83c6a7e31d743cc53cda79a07ea0b8c1cf02e208129f7c89712594fb6277851aa7d70b4495f53e9a52e0d0a9f3c4250846156a9f2c11506854f8e26093dd18654f2e169922327960f1a9f0c1d3040d4f7e38f8386a7bb12ec92192bea7b7121c0ee855ea7a711fc9e953d9a79206aa46fc84f11bd4f5e0c5871f246d4f560ec823ea7a71efc3e193d18abe4f3e11888d8a61b4c340fe53cd9096227a9e5c89b10fd4c3e0e4875f261e07f29e4c83d10294f1e2dd842ca78b013c36253c3a61a1e5a9e0c04f01e94efe170917ca77b072c2a853bb8462157a9dcc2df257f045495f53b781a64ed640f88c4a767231421653b18ffe22f2994d32908214ebe3bb82e707ad4da62009368a75b0124925802ea757111c25b53a9a49602829d3c231026d4e9641e88b108214bb63b692eca747112c25c53a19d6e40dc1568fc8a73f077c1ea531585e20bb432593149d8f112c25e4e819d8e39d41578e80a73b490c24b41f982c207e29cdc08702514e6620781fd109622d29cbc0fd024d4e5643a8552a7274cb42175391a18a0c1c7d3538f8c020204236538d89fa069a9a9d35505be104c112822926a54c5e3e59316a71708a4209538985320d7401753878fea48728fdc0e523f54d360e4934ca70b073c0e8802ea707075c11f534d87ca4d329c0c18503554dfe12c921ea6fb0754104537b904e214a9bcc9310d654dde0e99246a6eb1f043e487a6a6e7207c49553718ede1e9a9b7c6710f4d4db6169904ca6d71ca43ee53698ee60f549b3c6df0fb94d9612993638fea104a922c25324894d86307935f8ffe2172403c80710a94d763bb83d6a6b707241ee81fca6b30fac206535781f6049a12bc7f104ad4d5616f87bf0f860f5c1189316a6a74c5c9a8c7cb07ad) (q (ReplayFast.packedGroup 6 0xbf4a438d589c3309cc6b0d1bd0cb5356e15f94dd0b7a361ca2a891f10ca09cc32782bf295634ba64bc0631ac131be15f94dd0b7a097c3e7823318de325c9968d5b0922157ca7284190bce45e48ad885b10be217449287ff28ae51547028e1d0c62461c42c877d0f161b1c3698e291c32176428684e728cb14d43875457992e52346adcd2f291645e46ad8d78a2f3537415f8d2f05560acc8bc4d5ba9ba356c9968c6f057e16f48ad885d0ffe361ca2ac5e722bf1ab43064d5b9b3a32dc11d8c97091e4cb463782bf29ba16f4697948b080610148af82690466356ca208071009a0aac154915b0b3e216c43188c7103a5154063802f1a9a02a4a2f91751be23814676863b029611eca4c8478a2eb02a4697948b1af245d46bf5455a65a31bc200840505ea028c06b8d9103ea35b26add32d18de0afca6e85bd0802101464082b3292e456c431881d295e034c6ad80a3298932fe15f94dd0b7a34bca459495197d356e9968c6f057e53742de8d2f291632d46ac8c7f1ab6018c159812123914cb66eb8c969c83022c927860c9baf109c15f8d2f28aa375c7204c97992e4cb465b94559a5e0bdca4382bf05f63532996cc6f057e53742de827918de0afca6e85bd251f218c461842d1ae5325e64b8d729ba35374697948b1ba2179c15f85bd0566018c8ad885b10c621743fd880f0ffe110c045860d0982376a64bcc9718de0afca6e85bd251e0acc996831ea51f325c63782bf29ba16f46978dfd22b60aac8bcd441190137f615f94dd0b7a515264bcc6f1a5e35cc64b944105560afca6e85bd28ad325e6378d731a5e0bdca4382bf29ba16f4a45842d1176231c6fe8c9118fe0bf46558493192e327405891758c76129423c4dfd918a219463782bf29ba0acc4814c6f857e011401e8c6f1c8237f46b94e419a5e0bdca4382bf196a0bf4a6a4dfd857e01146978dd7892a1244a5594d498df0afc01b803d008a53742de8d2f18de330c468886504e60aaca208dfd092a3232661cd2f29ba0afc01b94ad007a0114000948b1986374465e84931bae35846ed4cc39a5e537415f8037295a00f4000948b092a123c65f8cc51ac2330a637cd2f29ba0afc01b94ad007a01142de800928820aac139885d0ffe32dca6f94e080130afc01b803d008a5374697948b191a31bc6488cab092232740048c969bfb52cc6374d61894a110a18fc2bf006e10b215fcd2f29b60c7c15f8dfc85830edca3242bf9ac20b04697948b29ba0afc708c49108d90afe697948b1afe35e415f831f1b0e0026252800922f245d26b0d4db1a5d0afe18f8d091ac234bc15f8dfd990200cc65b4d6180060b04697948b251e124424a8e251c2239046fe84a522ea232c46b84790c7635841889486a51f34bc15f94d6863f5364947831f29c335cca46c4951b390c7e947831f055653641608d2f2916342415f8d971af235cc640849100c653846c38d7f122e1294a46528f863e0b049478d091b2e538c6ce54e7996a529466154e39a5e0afc15594e3123a203ca728c81196e018ca4b808aa9cb34bca458d78a9c734bc155948b1af253862f394df8b6e18343568d86a92b179c306528f863e53641608d091b2e35cc2478d2f057e0aac9478cb71a5e522c64094970116202c3fd8d791b0e35fc2528918a51f34bc15f948b1902018c6bc4a91894a2a4218fd4d9063e3422644d17908f10c7e18f8401080a34bc20182a30b3e0a8400f82f51a990c7ea6e94df1a5e4a3c17b840508061004151859f0542007c17a94952882522c11d822b025e0c7ca718c91191a321c644848f29c1538e200822b0466359c6b68cb7076e08246c8949703ea2952a6fcd2f251e525416087d90f8e0c5c35e94dea9c30edc64e8c97094a21d2a6fcd670f8e1f3c3d384011b0e36746b68d910d5a0edc3c88c06a9bb0b046cb54d99a5e5364a6dc2bf1a115176367945ca9b334bc21394d78582522c23654d59a5e0bdca438d731b3a353424a82fb196d534e36c9250a9a305048cc86f50ace1352a67c78b233d0b0623282c0a99b1e44a424c7788021014a6342c19ae653342e484031a5e10148b982c1058e31dc1559458a99b100c697840522e60b046844c77808a00e463b54cb8b4e0bd2a64c039085e482c04554c786460c64a62c64305e9530ea2a915a90ab233c42a528f8806101415080150806101494782a2a90f1004201840505de521c17654c1901e52d215fc2bf288152fe4488814a97b07cc0b448db91b623d2a5dc401080605241b254b9830e4c04a1ed18f034d21f6a1e887d12c952de2828f3ca8970114a258276a96b018c04654b385865102a25c85d0ffe512aa4ac4010806101415082a300425252a58c0b905e952be05480d2a95b522c20184050bc2179c1548071192152ae3e784010fb2100c20282f72952167c32682a9003e0bb2a54c401080a0bdc17e82ef1a99529e43188c312b9529620084052947192c06282f491df23bc26954a1806e240aa4fd35f0c1952763198858a93718ec23c5499894a38742a28e1899db38740f88ceca92f04846c354958b420d92a49c8ed11994d862de9361120547168e2915aa92315ec0818222a91f23243fe548d8ff62462477c8ef10c5522e2018405291317f403e82a8a90f167c00f82a8a90b170c13c91bd230d520e2e4804528ed52060559472a7274e4c13c547f8bce) (ReplayFast.packedGroup 6 0x1ff4464942295131464064823d045a160454494ff29fa381c22c846702622a3c28c8a8929fe381ca8c84f51c56032411e822d08b2119c701813119622a2e25281211515546628c8a8929fe381c2a285150afa30e2a8ac1bf0a81544e2528c229c0f53f47048e1709ea145470380c9047a08b42338c9b0262048454a48df91be12aa0f6c03f03da047c0684843908624b26f1c57f0b0217a42f38d3724ee3752400c41b2a1e050c4004a9b8afe16046a592771c052a26544843329fd2a26a728e2f1c1a032411e822d0b022a6c6f18e2108ce11640988a889537032421384988a33146454d94fea76700fc06b881f276537e6321867e9537032424e94e3047a08b423381311bf238247068e071936544c0908a950afe133454d4df9819208f4116846702621164a7185812a2a38bc7108a89994e2a246fc5515819208f4116846702621164a7185812a261514547ce1b194637d409084a5151d544e064822d046a5454a89857d187215f42b48bb10cfa3162a8ac0c9047a08b423381310afa5454a8bc0cd153d5456064822d046a544e2be8209166554462de803d04f1146628c8ce0aa1f151466845198a3253faa86c42b29bb5374462550b92a22442544c121094a2a2c544534f80d617ac2214b258afa16042528545164920064768800951b13a492f80210b42485a545c57f0afa160454584cd15191bce36788370b8a105c45c813f0dea1bcc12181cb0da20d3c1a685670aa20f940c288ff120a2244450884f267e004c9a755098afe15d42be8581189a30b40c5940d01fe20564798814aa0f142ca7255058d9e1bd261fc5450f1630faa81c8031181540609084a515192ca6064822d046a15f40ac81f1040a151427b8b28a9eb53d40b354ff81921262a7ec50f29c90c7e181831ea9f7169c277519f8b82467aa7cc57d0b0253de062864b091953d641988c1085553ce0908a588203007c07a40ff81fe04043fc406589f20192a78c57f0afa536a94dd29b0de953be5588add0ace2b82a76d4db0a3553ae33886bca9d31f5c3e286bca9cf1fac20554e58afe15f4a6f54e38db2497aa6fc14b09d1537641b8168a9b7109490754d98c821262a6bc77903be0f5aa6ac3eb07ca2b229a2c7e50eba4d12368c6d10ebe0d3aa62d3b10c1952ee0a7850924a14bce11292f2a9670ed417954ad80d60a32a55c5f3273152a6184890ca94f163426a548d860a5232a49d49309a152668d7947ca92f0c1413c54918eda1562a46c1ef232a09e2a3cd35f22b551de0ce85409c3b38741a7545982420362069c0ab01a5515e11188b5082106d60e181b5047d23be15986cd028623bca5054238bce018c2214c978bce325a9ccc38b054d4e4e2f3860ea66f1c243d1532d818603141eb530f8e624cda950c27907e6229442f528f85ca076c1e8517982860d3c70e8278a2eb49b42174e29808a4c3a712c34f11720f9437a4e1d8272216a70cc8131159381612393989b5f17240228dae99a3050c6684dfd8b92011413c4df18b923746022939299a31b4c26a4cb5996a35b265ed491122532d66848dd1197a01142e4947705ee0be41838cb528c233426e8cd091ba235ca6f6c00f069d374602285c91ba2218c6edc8c31baf1724022842c9ba309e417b82f928c635326d7c2f7272536ae319865e9af322dc4ac4857869e223442b4d5b8272228a6acc24b082134be3f48cf98e76256445b841099db1fa42084b9187d62e42662c64f0635019695086f48027098405680650025330e2cb8cbf8b4e1c3a655c54509a932761a69479111525c64b889290cbd32462f49256991b18cc32d4c7f80c20ab4a114c6f808a51624b8c8c323352216249831a90fb0c248ad431f8c6625c2004d17900110afe055854508f5002600482bf063e21f402294d490fb0c7c6eb82bf29ba16f49478902863f002463782bf29ba16f46978403080a31fc6468e251b5609cc42d88630ff620744618cc3063e327403882a90b4252ec43e842d1bb521f624a8cc519da517a18fc009191a389415f94dd0b7a34bc139885b0ff6330c42e87ff10c6230c407917b291637c42f38c7f04be018c18f860d0c1e110c0458ddb0fce1a1c247887d110a3812646c2bf29ba16f4a728c8d006e456c42d886310ba1fec40787ff190d323600482bf29ba16f464880411956330c64688d0995731bc6978403080a36bc6558cf900e252ec2d082a8992353740048c7f057e16f48ad885b10c6231c461842d1ae6367424a848f22ea32da63fc2bf29ba16f4697948b18fe00dc8ad885b10c621743fd880f0ffe361c6bc8c878bce018c306808b0982110a63fcc7f18de34bc2008403080a167c2d382a9004201c41b28c8698ff31bc6b38d2f19021004201840500e2353415482f50b42009c1b24009857e53742de8d2f2916100c20291791ab6529400480710552167ca548d8718fe18cc6ac9455123e3236432827298ff537435682bf0b7a3862004d1791ab611bc15f8c7f00120c2417e94e68013193c8bc8d5b18fe0024a5282bf29ba16f4697948b22b621743ff8d8728aa324442e87ff10c6207415f94dd0b7a34bca4586ad28aa32fc4a98d5898ff193c00494a5057e53742de8491191a0bf46b98c7f294e240a646c64f00120afca6e85bd22b637f46e88c8c9ab70afca6e85bd1a5e522c6ad8df11bda1ab43188e1905ee)))) (q (q (ReplayFast.packedGroup 6 0x350c6a586cf03d5319e2bf857d028204fc6a094db1a652a2e021804508f63402379c4a51a7d11ce3798d39283a13c423988118afe1d4c0e2854088e71bcc6bb8811008216f437984f102b234e40f6857f0afa160428291091a96109490784e924be36c409d80270042168436385a7091a385c545834d06f60a9c155944b0e6a1504239809f196111ce2de825f0832018c8dd885b0ff61fe442c847328452a2ea29888a90231bcc4088a8b18ce345c2828d2c98cf13c40ac857f0afa33d4282910918ce352a67ac4f10afe15f469b8ddf18cf0af4274925f004216846334a8b902213c4a7183731a41204637984fb09fa345c1b98dea8de7119c69c8a8b1afa36e437984f71a42328c70d85bd056600dc0318cf5101620443fd891f284651542528e35091e3822379cdb91a4a329c71085bd056600dc6e78811123e51543794dcf994e018c67accf5011936e66dc8e3f09fa38ba6dcc50309ee38da6bec4f10afe15f42c094e309d2497c01385a7091a36e42818d2d1962385c6be8e2a9b7334946538e211c1a35f615984a529423336a118c95919e218a545c37309e2325471f84fd1c5e2a2c6a14c9589e2140c27b8d4b1c6e2a2e64a925e8de708f41168ca71c5e38f424a848f199a38347108131151507ae45c92a324fa0d340f481eb0de6542264ac5a119292a362bf857d151933d60ce8cf49a7334e46be4da9a93e09da69cc5810afe49dc6984cff8272099442c834f0c5a52ca67ac57f0a261d4c2a041ed8bce07b46f184591af9325615e857f0afa141c274802118cf0a9c1cb8a9b873215020f6c5e70bd238040f684f10a0a13ec54d94e319fd07b670085e70bd217942c1858b0afe16040f68a9b0ea6319c93b8461192a36e41b58d3298cf380402185830bce17a40f68a9b0ea610bc45d81390bca162c2f08d3918ce33d464a8db906d636a26dcc043085e22ec47581390afe04fc93e834d033a067c1c48541112a142447b8cff0a4a134a633c37b071636a409f834c83db38040218dcf03da179c2f485e50bc6160c2c592a30e7234c4021842f1182251437a92a318ce15fc2ba858124ee36e448888911c0e0d9c6d44e07808610bc45d8139027e0d3499f927c9b7316042bf92770f0236e2633c57f0b02319c93b8c649b9f160c2c58dce9c03179c2f485830b1611ec67081ed2a0e318c0228cff153613e46e7d2a3085e18149974d65a88a09da695c04102cd346e45f8d05924a195a67fc57f0b02350493b8df4992b15fc2c08c9524ee31f267ec2b3294133d6161926099d70abc1598c7c99d30da467041ed8afe16040f64ce381720bc2631c75318c5334640888d098c706fc28b926697670dd46704a8f8afa1604544c0bb0919254e48b87fb239d210e13185b729391ff67228e3f0f22373a267c78b0f1e373223dc37119c10c7e70a85451c690c0e28494e280d301a4181848f108615f42c08641091a028c24794f91b3635dc9e388c5103e1ff406b8d7103ea3652181cce1099e11ec03483711b3653e46828d25063e345c31983030b6e3474a3e8929103a254c544431f8c660c0c05485b7082e00fc18f8d2d2a0e348427992331176231445f88eb103e24941b780d70cbe343c2b38cd08a334ec491f431f882e13fc18f919d2465133e23d8cfd06e234aa23dc06929f2366c2de803d151e338c67484cf19fa11ec28c8e3529fa37a42168c63118911ee2bf85810bd2179c23d4519a9f2338c01e8bb3195e1464159854910c6203c04581211c4d2ece2be85810b7a53e46718bb30ff600f4675915b10c6217440e88c30ffe52bc216860d1bd211747138e01098210cc21f8c2d19df13346124ceb807a0aac1578d490376177408c94af103a218ca884bb3a9f2338c01e85bd102e216c8ad854905560abc6578d490376177408c94ae899f133c670497787160a82288c06112ed133e674863300d253e45478ce3007a366c2de826f01921f5c3e286bd063a133c6c794fd29ca35dc2888d95299e3692267c25f0b7a18cc2bf8581176635f493b8d310bd2133a5d9c6330bce133e6c5841d0afe15f43569499175a133c5d94ce980d253e46a84ce386120bec6b24a8f80d253e454782fb1aa12a3e01e8d9b0b7a338c462842d151d338e6cd8c6390ca5442547c069091e35da544c46718f5210e01f8d768ffb35c417f8d508c6b050c1a74591894a4d3a146c5e900c20ac414645498b7a46da28cc57f0b02018c030847b9c0249dc6a444718c860bca147c63b10b107b62f485e71a0249dc68d4189883a13e44b640699b3615fc2ba85810a322a2467a8ceb18c633fc20d80ab0b721ff4673803f09fe10bc45d88c5117a219c4638811103e1ffc547806908f6164431a863708e233a493b846119b631d403081ed05621fe491f808d051e062439b87391086069a238ccff19ea339c27f85b9007e10bc45d88c7015601a423b84a519dd01a654784ff0b7200fc21788c1128a22ec3fd841b18c615fc2ba857d0a8a15246788425241e338c13286cf28861cdc39c88590c6a11c448988f71c0e148429180690885381e2bf858118552a3e2bf85810bd2179c66d927719d11ff66cd87fd19e2151467780c9047a08b42be858108b2119c6748c75026254023fec41f0156106c2bf857d241e141c671925f09d209942d0813b0042119c90b8c7519d233bc01984a500c6) (q (ReplayFast.packedGroup 6 0x26542d949df93c627942d947ad93ba277c2d9435f86be0f523a0c26b04d24cba39ec7410f5a1cf2a9bc70b0f4954d604d8132aa6702f417855318ac208bc298479b8fc20fa4125879b2a614cae0c3932aaa630fa4206552f82820c7aa96c3eb15f554ae30f9524aa53187c35f52b5a5fe4ad2963d2c70345549ea1e873aaa4b19bc35f552383320e42a90c18b0a454e669cc9338aa3f0204167551d8066022a668c24914d5022e031844519a2022aa8dc073097121a6434949ca5c70944971551986a20de2a89c4cd0a4546e68dc81aaaa170d44929550986a2494ca83c22f072154060c28386a9fb157c2ac81d924a153ce38b8524a3cb479437a54e9a4ee11b2a67c159068e0de2a62c5e726c1493e031924f2929530e8c0819aa977039c0c754b38fb21f5c3e88391079208faa56c4470d494f269e481a6a8971c34a25479b8f3622baa54c1df03ae13b2a53c1ab231e1ceaa50c04504ed527e02294c28cb3196442f549d8bd652b2a4cc88f071123f647e88aea91b00f406a945b22b551f60e5930d27e1516601b8061284350840454e1d8d9e38720d6c04122b506a60d682110351515610b81faa8a714146f85389a4ee481419e5221a4424e22a27c7e926554e269c48134a657092c995544b8872177aa24c07d0549482e9058090a82f01e4a0b544580c24d629ccc10d27314f1e3f4824b278d50e61259435881e50c66bc873e9017202c045542b8e32061491b541d80e201bc1c84101802a0402434c869119e473aa0bc38d054d500e01c919ea7ab018ca6453c7a67e50e420753bf806a39ba64ec6cf027e32729d8c633233d4e6605c833c825f08dc097538982161a92927d24f01154d6e01380f481b31c6439f40d581b2000c06a53598072022c905895ca6af074c1ea5337aa161cfa49ac95112694cbe084833ca62b0cdc3524b4196862d3c1ef8b40a56304241288136900302ac40052ad84a2080a951cb6307c62d5a933c0430a0a1b3c903525f8d9e04fc1a7523fa98a10b2919c5e90c19485e5b183ed15d1483e1b383d4801f05a400780d6a37704fc59451b781820bc28d4c413044a0f528cbc7cb0f864cda8cac5990b2a0e2c9cc802106c920061328800a2f31b4c8bc4303860652ea8b5d433277d457e91d942a931f1f2c4c7515384da4e22884c5b722bd3e3601f842c9e4f00cca2c4e458b9250d271fc779262938f6a209196999317b4664487d807a21f2717c04104ed2a2e27b8a8a9c4f16ec9584e2184be52a270ac5b728a938362db91a89c0304448a94de3849a4d5a2a7c5650a9d152601b85489ba31ca4a184dcf87ca505a6dcc50b289136c6123935892df1ddc4b7496d882e25b2486c25f121936b618a94029b1f056423d4d8b821648b26a3c57d22d507ae0f58d469afb089411881349a97352c6be8a0b07ba26ea6bec3df07d626a26a5c9fd143e0f944d54d499f1a3c9c2828f849a8716ec4ae4d418b9214046e84d3f8b8a10ba69dd33905d934ce241810f097134962f685ef0fb90e1e38c83869a3b02e405a917c9a27135c67a4d018d7e12540994cf583aa1572674c7d10f961b9c9404cd58ee2075426f855c999318f42e585b2996701dc11f4cb184a2041c11f4caf87320eb41514cab86d2081a653c009055a3202651c581021608fa650c24b034d326e13484210bfa47ca639c247049a092c5264c518af2314234dc69b0b6512b607e84c10d0e12b2633c0b905e531963e187cb0f4130fe2be93d4985f091c9ad4b298d9e0d32545c1411955141e0a0813f1b5911ce8be82a4863f01048ca827680d32a2c6bb87d70f8a18042898bb308e601a432786bb187e362a034c513176601a401a847308ce0dcc181831f1c36347471381410b7a1254664948d1b7d0c7e23981591a7208f41168235063e04c459484a51b0608142478cd50a0e38f2594c58118490c7e2be85810922125471e8e15063e544a034c467060634e42be85810c02328c594806918e6125424894e9195e329c64d8ca10d5a12942a28c2e96530c0c2338ca30a2611cc6508601165232bca748c3f8d5a3102594c495091e31cc6538b29193530869808bdd91e22532545ca8b0606363a545cbb30b7611cc0218141085e231441b81691b2a07cc6b846f39a4a07cc68941eb83d63384a838d410de6318c6a584f51a851bce30081eb19c201a4659847b1a02541c6a085bd04be34e420c81ed0de6352c3668bdd1a6e2a2c21788bb11d621646a1862d151e34ec674950f1a652f766a595071a821f343e2857d0a2a124424a8d3b1a8635243d08c3e8de72ecc0f5cd4308e634e45ee8d37151616ec21788bb11d6231c0f58d4118ce308469d854509aa16343798474984311cc5ee8d37151616ec21788c5106e308445f892509262a3c69f8d490c5a1ab432b87911a693086633944f19650afe2a294a7057d2f7621981eb1a8211cc69c857d0b02119c69f8bdd1a76129461185451a852f7669f8c7d02b208f411682350922350c1028cb30262141e0f894f283d711cc69c82390afe1f4c2be8581084a132c907839103d634dc2838d3f24be13a42d38027091a34ec2528c2117ba1c7c0c592ad0a4507ae2bf8c6708e634e420c85bb151607aca71925f1a961b1c951927d0e6a51da0f5c42f118225144628837117604e42bf857d084a483c69982650996319c63285750a12) (ReplayFast.packedGroup 6 0xabc9b051978072481a651c7d9274e555409b8ca30212554ca9c4e619cc2465c24984950c7a095499c95532a7256d422f940b0e161c0ca5655498a1656eaa9cc63d2ae21a94ae08cc92a914ce612a8229044e089406e87cb0f861f4435087412672494c3d2957f13ca1c2c38185b32a721502730c49501ba58442fb91970c5255eca2486a31cc155ee2fb846d0c564746381940a9ccb47442e385c9214d39862fb82690f961f44210938922ce48ec29383552af5397eb178e5f1cc213e4732562fac5e141427d8ecaac5f3b1427e8ebcac5b13ec7fb5459855a5162b15c6ad1d4949962988540a32f19dc8cb4e7da4ca3a8c73e8e6aa4cb58ac9328f80ac570acc1569020a7ab3e8c9ea8fa09d2349ec27e8505213d39f615982af1cf939ee74882af1cf558a64a296278d9a1bd2b12d6251d6a39b41578e7eac4b58947e382b11f05589615682b32069588e13a8478ac433f4c79584fd1fb5587e7528e6b05fa3a1ab0ed0c505fa4152b0dc1df24a5586630495dcac2f0acca105615a0b6424c17c8facac27428c6f88faca08b05fc1bc4ff18e123fc2808c7cb0f861e8c8cb8ff18dfa4a027c3cb6115da0f745ad4e819f0e3a027cdcf9b05620acc7bf4f9b9f360ab48084f879fe20ac41598f869fe33fc41569044ac230cdcacc560f8b86508601b9420a417257401c920aac1b010c2829206ac1717149ac560980c6018480c46298c525542974c30925d1573e37295cea8d302a417d9468ac0f010472f56058b82484aafed5fd1635580e7d383091df557feaf095feac03413c17e8fa0abc3454482e82f91f5d5696af095a4abff413484a82fd1f3d57f65f783e1172d57ee133827d005d57763f495dd08212e365c68afd07b62c4aaf9c24b133518a6afd81090e8219dc3e8809d254e04ccaaa84952bfe18a4afe8425084214c4af98540abff11b421095fdaafe48eaafdc3ab0ce218f404e955302661254afd95712b8233241d695f3295957eeafd809d072a04cc249810b0972112cac9845f059d51162e49444abf70dcca0555f98fd610421c2c719070957de3f586b2a397472c7a955f5829205faaf9c70b28150cbe1c48893065d07e612181f8926b24d435855f1807a4d82af4d5e916220f6c57d55ef8fd61ac2af6c47f097157ae3f586b1127a4b5a5c6c3e707ba2e32af4c3e707ba2e2aaf3d5bb0dcd33e63f4871919f152b623694ad0a8152ee06e94baaac34a14ab09252abcb0f9c1ee8abcabc7157c27745218e2e1482af0c24b048e2ac2aefd5df07be0fac58855df980a0f7459c4c0981da126a2a8c75d0396159c2a84b3d85be0c6a58acb3d07be0fac58a4b3d967a0f7460454ad8bea52b2543ca55150d56b63ec87d70c8a0bd4ad680bd047d57766bc873c863b19d418e55db84d6099c18c55d982f6082a96dc56925b529e62bc8717246d295e0ac81a694ab295452b83e514f1458e8b1934cabaf1bf41bc55c58fd25712449c88311255756113841294ab0f7c1f58a54a60335e498055d38cf216caae8c67d2449411e3e590470ce6465c94055cf82aa13b2ae6c7192869527e2e4949e88ab115403f51c5a38a0232ae5c44b00fd57261aa86e68c6b1b3c31a55c782de080aa98c7cb0fa254c2ae2c7e11835570e1a8928eab5b0304ad655c18b4a16ac35255bf8fd2103aaa9c4212aa556f658d8bef07ca306aaddc14b02fd56e6293846cab6f17d422b55538846554cadac10b097156ce3f48c16a86b1fa4a1a55b1820e01faad7c7cb07aa56b28e4c037239150e63f49438ab030d6cac051c7806e471c1384be9982e4f1c5f455ad8c8a0bd2ad5c565182904be113812eab53041c0ca807eab4f307458e83e517e1411e37e9046aaab089caaa55a5959e090c58d431d84d6099c18e55a3862e04caad0c0ed0265567e60991a517b556763e587d10b5a1b9c26e802eaaa7168caa955938fb21f2c3eb87c32b2502d605b80b5047d566e02980f4ab331914178559788da14dc22b5595818208faac9d25d05515646013817ea74f08949d3555f844e557aac7c46b0d7d55ceab98838a2c7458ca17558d83020e42ac5c1df23c528ee212941b147551561f381610aca5152a1ed43d0e7d56263f0824302c2561e376956ca647090c991558580a21b12ac1c467092d560611382250f961f44373837502ad55fe37e940aaafb0d649ab557b8dfa1b9a937d26f08d94fd6135826904da4fd2abcc7d1033255e49878421247609a41368390aaf31a7435087d1084a279491d826907211d563aa80d8aaef137c3735575848e0fac2068d792a7d55ce0e58812aae316842d386a4a8ab090ca2a840eaadf058412583eb0ad21034a2ac8b1116a20f44259454aadb061438c9526aad7356c1f955698db6494a9cfc359273d559e8fe8285009604caab2c67118c9558e1e991b7a36e0f52ab0c1db05e105c60758133026a35f40b8820500925062aafc237026955762a4955b992a1112aacc2250825555e33886beaaab08dc09b55538b521a92aa8c7cb0f861e9aaa7c4d908fe1562aa6c1612a4d552e31e867eaa9317d4236554783a655161a883d4aa871914671540b8f96502aa2ad455034d17b62f6862a8d371a7c34d554186b20f52a9fc7e10dda1ceaa9ec1992a7a4c3a8c7d18f194154f63728390aa77013c0bf5539884214c24f2c26d084a1b942d949959326))) (q (ReplayFast.packedGroup 6 0x2434358893b105204941828dca835f31b42ce859b0af615dc2ba8049029600bc05184771c2602ec06180c5017e334c6b181af036e0aac0504c6b8af615e402e8073088237fa2b6cd191bae22ec3fd88c510ca02042bd85791b8a33dc2b6805d00e611046fd456d8b6a01146938e31029601246358dd71182242445d88c70b3a166c2bd85770aea00bc71c80a308ee383c06180bf09fe15b40d781e32a91390e1558c6e9b8b1eec10a82210f622434358893b105204941828dc49a4f13e49364d19ada6390c2eb8d2680030464000805d00e615ec2bc96bb098a23843fd8441199f37ec2e88d18800304642cc857b0af25b5c28284f92d725aec26288e111c61fec45e921b0002333c22085d11a32335c6dc8d1ead7304642da857b2daa5ae421656d7823216d4b68526d885e49b4268c5770af21b3426856d5808a333cb69c5cb0ba234a2b68c57b098a5aa42144ccf808600fc018859d0b3615d46358ccf19ee04b4095918101ba00bab67c0bb005d5b3602285772d9210c446089091bee5b2e3c5856aad9313fc6fb56c78af615dc3188474a8ff15ec2bc947ead8b02ac23b56c38d5a130ab60c14b005d5afe3fd8444ad7b018c22056bb8af6375cb5cd6a909895ab62bd96acad6f1b4c1a6461d862621ea30ac61d0c2a16cab5ac7c309793b4676882a8ad5f1a648c596af067d511e2e39446a79b07249e6934c8dc3007c08682a723151b7637086dd0fb95ace39487dd0dc214c27e9c4f51fa55ac627f8ff589f23fd2b57c10d05e55ab66eb96a909855aae2f982a6ad53239445f56a78dae1b543ee5301849a1fa49808410aa9f1dc4aa756a58eba158c3c956a3849a0fa420756a18c4a1aeab4fc16f02ee4a5ab4ec7f32385574e1ea81570ef21dcc27352bd82064af2204c1fb108e22bc20447218e461c842d946698cd2574a359c68709821aca094c24d02515a6e12680fd0fd61a1c260882aad331c5c39f52d3849a021c094d2d3025153ce0c394f2a58b4b14afc56978c3218848f956958fda1e82b49c447280102462c2937301a9023e0488001011d241e281919b120e15c2b48c64109195a3e2fc87dca29313cc27f9148ad1b50cc017929700e20d0ab45c26906895a26126840ead0f158c266914684ef010413b9193a326058ab42c24d2bb94be612692f9024932fe2e98cbf0cfd5a0e211841f0b52166c33f8496ad03427486085011ea159fe344890e8ae7241c2b94f359e6a44baabcd579214243542828f54acfb140484f567b8b2a167c33f531d89824c72b3cd0cb214613ec7ab5431a8621042b3bd0a1219213ec7aa56758cfa1ea2b39c24507da0334a3e5671845208c407492ad2b8e05dca0c566f8c7e19fab36c7cb0f7e1af2b35c6170c3e47cab34c70b0f515026079820a8427455c846420f8f961efc360416b87b60b4c3f5868902d60cc41098219281105ae43f91f9113622b41e3820f25ad01a60348d9a82cb05ac0028164accf172c2cf863f0cc218aab32c0f301d64682573c3df15cd598e0f881f51e912d8e06294a327fe00ba5abcae916c60f945ab55df87be2ceaaded5df2b79598619b8eeeacbf315462e8567166959765ba8b7b0ace2bb2b2dcf012cb30bec82d526385ca498a98ac64526293ffe2e48ffeac0b193cb0255b38fce56caa9ec7312a794e7e3bc939e90fb170c43e557d8ee655f2a24c76d25e937462fe94488327064c6e84a7b8eea29ea8b8c42122e1237e2bd88de90af099442b565788463022b2ac6572ca746742145651809659225c0cb8105122df2b16c2af18dd06ce0d9823ea4f7206444350679f4e37c484e4f119e220bec8334f7da4861262777c0712a71241e48388be9613030c2ab81e096072c241448b0298df17246374ed79dae0bfc7bf4edd9dde3b7279ad14909f63df2777c2f9060a3bba797cf2f2c5a3cd2797c4f90a0a3cba8e5d0291f760abc87b46f78b8a010c28286f69d233a448e5927aac9f3c041578ee6a093412484956498bae0a12abcd5791eb613fc7a555798a06140485351d19f4e430c157901aa0933e7c15790148c5347443144ca38aca2dd2314c62919464dfc0499049038a1f44b24940aa09307143e587d70f8638f4a9c839928161c2437e870b2af215027fcc81f12561612741ce831ff20acc1569048ac9b17dc1515641ac8257e2b24c70b06d65922b1dd63b2bf1592e9878540ac930ecca918540a62b17dc98a56478b7a018ca105645a1ae590e75282b31f5d57f62938156abd357a4afe5641927a57bab1fcb6115da0f9c5a5563da5ae58ee49e95f6a93702c4a4d5639971a2e6276ecf9305fe3b72772cb9315ee0f745c44ecd860a0be47724e4d85f23932765c4ff09e63b2a741ce831cee0abc76656378fb21f5c0a792509947328c0994eeb9dc20ab47754e7b89fe481a37bc6f70859396672c8e4905fe39a272cce4b05f639ea725ce4b055e3962b1acee105623b5a7fccff905623e22b19c26b04ce0c6ab18d57f076540062e29000aa531d642364ca381da328cb1886292a5247f434c95430d2a1a4c63286fd2bfe1eb2964c0b1259158c63388ca381da328ab17c14109f649f2ae0cdf11d2d55fe1c58378aaf7171c86d4ca3994655427ffc5c10b763ffaaa9c5bd0b86172489655398bee0a92730d0db0a0a3d62651c4951cc2328aa56c7fb0b2146362e2918ca673) (q (ReplayFast.packedGroup 6 0x25344ac91f9111e22dc8ee8b752bf231c61d28c14824b108c092490d8846174c66948238c4a1b0a2b0c1d9005d12c611884b10ac115be1289214824b12042d94001824a15ec2bb85790ade00046268c2d121a149c25b84b90f861a5c1148c550a6a315c4118413182924362b7857b0aee00046168579189a31e4473c4b709721f442b5c2370a6100062b7856b11aa00040928da308be11646f284ff1c71235625b84b90f964eea410c5590ab61f2c9e7456b8002368c2bd8579185615ac61a86ed11a91eee0ef93268ad700042b781250af651245938579185614dc2bc857b18562b540b08535104230ca000c56f000215ac2bd85770a6630945158c39145e111c473953109be1a6a2b5c56f024a00046d1857b0aee15e45198c4d185628c461b87bb0f961a6c26c856b0ac208c425c47bb8af230dc518857b185615dc6268a330ade04940008da311b212dc1188459089215ac3dd84d90abe18fc2d948e7896e23642938453046215843bac7710eea16ca472c69711b123262e384f50f1e589a2b7c57b0af215bc23f8c2b119215bc23f857b11ab14d461948c98ade11fc0928da3119238e42bd8533184a1bb427f88d5186923262b7847f024a368c2bd85330a6e11946128ad5104214142818de090431ee410a821f0f6250f22b7c125119238e42bb856f18ae20846d1853318721bb427f8c5911ab379424787a8919315dc41084c50af615dc61684830ade315c51b8423024a368c3768c5908be232433887ef2cd61e82464c5770af630b4a008bcf18aa208c60a87f10f521e9433e887b0ede2ec45ff82d31a9d208e3dc82150f621cfc6bc95f88b17042c25e456f8a6a20822b5c45908c2117c6548de51c6200e42e28d2689a31f442578530898b14cc61c447d802e56420d7c5ef0e5216ca092c47d1b4604940d78d7488fb11646d18125035e1ab42bd84c508fa374a262c1250d5a24346d1857b0aee130c47088e70ff62424a3f8df71bde1e2c248856f198207d46db447da8fe11de465847591ca130a0d7c6ad0b7211dc48688e111c61fec45e947f0852486c4ae84ff006200fc6568e0b085213e427f96c91c5a02ec211842909fe25748cd858b19e63294133814b00e600ba092cda3024a06bc6f3847509fe38ea23ac5b91bce10a445d87fb11d651fc2688822835f049426281af1ae909d602880f4835f124c6c0857b1b4616e40d78429117a238c26186a71182242445d88c7000215dc667847508fa18b467b867f1abe1df42b541af8b7213fc28284f91c1633cc7168ccf035e51fc6fb8db90b4e118467b8ca51abe257413a847c835f15ec2bb81ae898b04946d185b9098a232421488bb0ff651fc6bd8da3197216e4b68812108c2320a464c1251ae913166ba85b909fe332c01f842d117622f43fd88e328fe34642308df6824b367c24a848f098a23843fd88c71192049463848c988ce15e467d8c98898b119c68588d5119231c4262845928fe324a638c4670af231c422284591981342e2338d0a9a33332c2628ca49a1732e42628125193133ee22284591bdd13162bd84c499ef15ec2bb8c6719c64b7c25d8c2c99bf18fc320855899a719042d944c582421312667c5b9199e0c5c18a8cd3085a22ec463847d1a9d334e0228d0a999f16e465c803f024a09d42164cad99821184638447d8af615dc058863b08f931e62bd85770af231342238c2c98db149c2734c6b90ca33f249dc5890cad24362bd96c7098623b647188d4888300840bf4001886a35d46d185b5000211044868043127613fc21488bb11da23ac268493b8b3216d471d8cf308ee238447187fb117a51fc2148df709f236e4716490d888216d4693842d11db22ec45e87fb11c651fc23b88239c6637fc29388210f77125c23f856c88ef15ecb6144418bae16d42bd85770b1622ec46288bd0ff6231c43288e328fe130c220846f08ee11d400180a3016216343dd8825104635ea412c2f71bf9208e2da8d271b1a165c293882125be0bcc6af84ff18de182490348218aee15e462647bb8bae342a2c5cdd7085213fc69144419af616d42eb8d810b161eecb5884411a3d1eee0228d271b19162e2bb85790a4e15b423f8c4c8adb15ec2bc8c2a8883134447688c1085106be46587fb11ae22ec23b8003085904962bd85772d8900066d180011b32172c2e88125035d06de46288650ad906be2da895d195a31e4022921a824b23044848125195a329427f81b6824b22ec3fd85990b6a15ec2bc80391a4e049427f85051c5a33cc6dc96bd1bed049646089091b3e06dc6c940019b4636640d785b50af615e4000805d00e6049421488bb11821fec4848441036e37da092c00100e601742e881af0af615e427f812511761fec22096cd199d04966eb8d22800317440d78001024a22ec6eb921b233600c42c58cd6824b000409280490b1706f431180a0824b17440928d0a836f15dcb654125835e5aecb5680451bae231443291bf118224244a2883710ce02042da87bb0aee086c10a8221036e04944128821104621ac44891f9108e15b4198890d0caa31bc66f85050dee15ac37a81fd0b161b3c0b481652a02003414882b8921b375c4628865121a337a2b6c2fd1bf906de7108cde835f000404085b50f76085411087b11a32011469396bb1bae5ab445d88c5118e21943fd856d0b9638cc63581af19f6) (ReplayFast.packedGroup 6 0x4241a148e5821623926e2c643062a319a46dc7f30c4a4ada291c6710fde4aaa255c717030e130434380fd0956236c291493392661ac24b5c96b1f5e0c147814dc38e62548a28cc5191a8536e6a4984449b6f176c1424db3854e45cc03a917c9b4715241598d9fa982218a6ccd10b0a0a43d26c9c3dd25b121c6180865f10e248ba6c6c1c907ca07f26c0c56728f935ee17d94829af30c146f84d758b4e13b26b2c8b511ba130434380fd267603f426088b5116620a449b81270d660324327849c9ac715fc9b54d5f87260a9a6a9c10925c5353e9b383649a531304b1e46bd8fde189c35e455b83b2136c2ad4d278b8e525a691c0492d81347e1fd8185109d34663f281cb0ace381268ac0fd2639344e3958355072134461ee92d90392501a685c7732a81340eb3d923c99f701c41a04cf7813a5682679c06119cb16eca64421d85120872196d64d22e61b0a10ec3e30ebe0b4c1968219043a0f1c9f1838890ff0bb405e9594865b0f8c169875f065a220443f889111364fcc1c4434b8d9e0edc1a54cd78f961f5c3e18d2523d5334eae7930e999f182415c4ccb8352092c9d24cc182865ada65cc5bd04e532b6a61823e81a34ed40684ca989325a442504ca58b8216ec2e2914e993316ec8004c93807a09e4a2d80ce9907167c2cb862a98e312942b54c518b46166c3154c4f8b4a16743154c4d84d65a2a619c7cb07a930c63f48187231e5a625fec03b03de035a5e7c5c31ac221f256dc24b049a293a108c94d042252623dad6631da607cc77947b1862659223d7c26301521fe22bad3b712b915aeb118dd68ac3171c6b296268a1b07640ab44d78b7a0acc2a4935f2725122e2b293bc887f55cc0d3440f880a1a843ee436fa5021b0a110d6712481085636c850d0e1d00062bd848b04422c9c10a800083bb07742b0429d808e5b3a10ac5790af630ac37487b9042a087c3d885330a6a14dc6128c332a9a2b52110c001091615ec2bb8c2d0af230ac2b582210f72085410f87b10a6e2b5414e86e90a6a30cc10581592a4d0a7662781d5092251242ad84d728c908861108001091615ec2bb8c2d09420a745fb820b0ef207541b783d4853b15e42bd848b1856288c0008577185a313c2b58a2514f616cc396864f03aa1ed42ba82090456094c605829d186a1e7c3b686710cfa1f746188ba1247605ac5e3429d80021ba43da82150f620f7c207879484430004245857b01e62e84110864f092e0a7417e8307087e490c6a9443f8af215ec6158a2514460384077916d0aee30b453d85750ef2506c68984e1184a10fc6e18db30a02339214ec5790af630ac5118577185a289453d80e101de45b407981d50aea0a743bc941b1a261384612843f0f5e0db41ea47af9a4634542808cd6887f100407780f301c2599494b953315410a762bd8ba124860dcc68183011a2108862bd848b144600042bb8c2d189e15ac5128a7b0b6608841b9857b01e62e8407780e10aee30b453d81d5144a288c2bc8c2b1a52124c97a855b25be13845fb82f3005e340c14e82d3178d08860648001091615ec2bb8c2d189e07542b58a25144615e46158215044229ec07080f301de16cc5d0843f0926512497a855b25be135c2708bf705e61c3c01783a9053a302c3d78bc6887f122c6f385e10af215ec6158dd7089a22ec6ff87fb087d15ae00085d31b3e00042e68bcf091600042e985cd0af61afc61844c5a61a1e5a258c7f30fde1c3a245c4b127a6122a259c4b30a8112c626287350962122c00086e90f7215dc10a821f0f6215e462684470a661cec64c89590e1e22dc20887f11829131624580010aee1d2c62b44b18962000436c848b0f861f042bb8579189a12ce22384b28963000436c848b0f861efc23f84b0881f4d0c20744b1896e12c446c44b38ad612f2245c48b15b615dc25984c495b7122c23f844711a9208623f93d0891712cc2bc8c37146228cc2bb8c4d00022b6caa7847f1042143424b85d30d364f3c2454adb8aee15e4626847f0aee15e4626844911a9122e3ba85b30916157a259cadb0e6a12cc27880010aee15e46268c5117fa2cc4627870f0bb2174c634c47f092d313e36b86d919e92ff62bc8c5309e215d42b48c6917fa1a5cb538c930e1d2ff62bc8577189a1ed410d8215189e314c374847f25c220845fe86d907ca1c3c63885d929fd2b760ef87bb09d62b72638d30d2469314625980010aee15e4626876d09e211fca7e86d910412f960ef8add8ef20f5256dc57909662b7456d83af18a12b762598c5115ba00025e7c6ad1b312b762bc8add166228c45198577189a1c1437d869b146228cc23f933d096e11243ba4add8af228c45198577189a1ba43da821b042a1ec438287030df6314c34d8c8307ca0fb45fe8bab29ae0b9c390820c896712cc56e85770a6a315a56ec577179e12cc0858a9f0a6e000437487b90aee085410f87b115ba32945f294a7010e2dd467c8c70994b1ba41ca94a7010e2dd264cc6e90bb2173423685370102529c56e4c938ba6173435d44b3896611fc9d544b3979e12d425988d4979f2f3c22395ec990715a49e192da979f4b745e780010dd21ee42bb8215043e1ec421185370a6a111c51b8c5715ba12f434d85d90b9a11b404094a698f317343874bcf80021ba43dc8577042a1ec436c8535088e315ca00922d261e2f3c62a8be50e76))))) (q (q (q (ReplayFast.packedGroup 6 0x291c0f180d32982007401644158af632f2016c0d3145d00760f185ad0b36034c245870f005a107c00e8425082a05fc748441581a616b42cd848b0e1e290c20a841f07ca1bb42128f6a882b1d7c52187e107ca1bb43cb896710960564945841489175244245449f883e108c33e849e8ecb092cafc47619d9a3b5a245c48b0ce2107c2118496891728fc2458a388d67243c3b087632359122e8b283f91486034c21084250aee1d940ad8a2f2cca243c48987bd126222ac4418a791ab227e49878a33099a122c3594d598aee4594b328a4302b6244c47b890f126220e40698a2f195628cc3598537133a061499146b3936a289420f84232ab2125c4c5864f0d6532ae266952094f316b42cd85a9083e168c21194932aa627bc4c5922305a61eb433e849692fb3ddc27c8f6c81a7034c52149798cfa59a24b4c6291ba524e612b8a188d1f16ec71385e724ad034e069853314650e1e4c596630aee5a0c447881312fa0e1c0e6834727fa2812069c53d133a034ca488a39127225e44b4868f030e29e441c81aa94f31a3c0c3857912fb26d4b41898b0396598c409496992f225a40c387e904964ca24bcc93912f220f4458897d12d21fa46ac497d8d1e33b453c497981a6061c4be897914f328644c58087074a272a4bcc70b083e10944bc497d81a61c2c0c3841f084a25a44bccca102b2146a4b4d54101a524e6069841f084a1c2ca4c468f848609244be454788461094487943b0eba59c220ac3a71431034e29e80d3136a1054a328a38882b267452180d3136a15dc0ad817b148e1f849f99683083e108c212851b0dd2126420a80eb1316598c124853314661cec4ab88f70446151ca0644158eba15dc3f093f32d0616b42cd85a9083e168c2118499092e03ac079864f13161eb43c9966304921e6c4b4884f1432071c9e1415b8842109438b8719272d034e523899d148632ac4c580d313de554c51281030d1e29e2069ccab13161f8412193f312f210542108423084a524c4248a2507d636c42bd944f116222d445688af010220f442588ab113224bc650815b02be4b3451f966514f2086407f881701a628e43dd8559140a4f9c3e4943b045e14c438b8a3281a7159c49c93f103fa195406952cd90920fac0f18423084a4b2c1688133269a032450287bb29864b3451c4caba7e6107c210966314f21edcb328a3f28fa289434789ef10920faca1c938f289d29e63f0824327e65a0c2108423084a32ac51c93e70ab2071c11787c90eb614c453c8a3299571f8412193f32d06108421285770eba072c111942b122627e438b8caaacc703f407d9662ad531824b4c528987ca4a22b50c7bb141932f63478cbc9a531a1c694568b87d634620a1c6d302855a0e1fb83fd109227bab38ca390f762812b32c6870d12598e512949313dd595e2de9178ac7b0f9c3d65635855a3a4ab14c247039607eab11c75d0fca1e5aa02d4051b9d528611a87dca2eb01142e491752a1d45be2e494a08287050c1db834f22de48baaf6d5030851577eb148926aba3074c1e855b5806e170c6b0915aab4f5afc45d55958b92456aac8c5c5299155ce2a2947aaab35244015841f01d632a2aa9c421084656d2a3ec421084651f2aa6c0ed0631212642485b11431530ea618a46aa834dfc50c5531883e595a98cc62926314e6e124939a90571f9c07e84c10d0e18244155523871e0a9aa7fc7d1067d53f61f68d809dd758d41598eeaa7e710842128185030e4e5e4fc8caba61e28ca424c98b143232ac424516594861f9c51f4d8d81e60c8a6afc5330e6532ae1d280250b46357c6c6802b22ca08c412985a9253a32ac3e1915905e60cfa6c6c3a501e64a743e180250b4645746c648499432524c015801d27e6032407a9353136a0e94a7f94fd1092291c01285a30fe2574420987cb045236366af83429093530c12288491b1a2812424c2451092209c9cb8a24a9ff107c21184970cea28fc2608a24a9fb108c21293e70ab20894728c7bf082539367288e4d1c9153763f8955924a5530e4da8567147153064da8569145d52660bd851aa92f1fccb50549188461094a4854938d4610842118115097d51fe1178227040d127e079849ea8fb1a5c25b546583aa4f9aa2dc0f32d051eae08a87aaa87b456494e5407849e05d410353f3883e108c24c53cf839e05bc10353c384a6081a9ded16727c94eee1278c02a76f174c96c53b587ca458a9d5d6a9098d4e9636e84eca7070f7ca17536b97022d1a9a1c0c309194cee2aa851aa64f18f431f87dca63b1b641bc5001a002104a986c67b0cd616ca970c335270611c296cd23b0b66190c8be44b18db212c2957c55709314aae1b88318980f18f432192d09627569c9558b1307d6301a955c3dd2bbd49b61cb80a09fff05bc1bc4fd985c60c6a380d5531ffe3f642db8fd68df31be438085b2a483101408680c3047d485617882ed0c920f528eec4570b3e12328dcd6530b09463e0f780d48e4f1c9c1c8514f8fe60dba707c6431c1d442e2e294b6a00308a41a14e3b808610b271cc04b04f60282719c5bb0bd248fa718c0ed23f938b61888ce283cf079c09e81689c431f043e886c29c2719cc18d4ded876e37b416e4e0f88e20bbc05e83429c17190c18a867e9bff07bc7854dfb808614049574df7827e53726f7c7f5256d379e0c391b929e5379634b95b69ba7) (ReplayFast.packedGroup 6 0x280cae889b2876309a41bf826d0c1246447428a310512370c4fb439d93922624011826900361d044ee80d3147a0f641ce8e7f01420ec45208c4f0c1240d21ecc9c90b3a1694040808707b2266c1d8862a873b27241bf802300360a244fb89ed073a02824f6c59d0b4a0f641cf862a937b0ab474a40d384ce09ac0694741948a1d0451e82f70052006c9b280f513391d0617b859d0b561a9c32a867f21290f6613382691cf90dfe4f689bd144628944e48a33147a1a1c2bd826d04d209ac3a09433067a262451087d10f9603dc11893f507b227dc501837f074a285a1bfc3fb04da09a413587eb049a41ec82a901b07820df61e1837d06fe48da519c26904d646d2512c9ed04d209ac8da8a24945f10cc24d4a2b8e220e42513c7e52d4528964f68741055626f4133826904d6006c5118a3d131228848f68fa72036474404092b3055e313c1d8969b142d28864c489ed137a1304511493dabde24f4a734a19946e26cc2b28a2a941f0f7c4ea4a0d941a26941ee89d4941b0f6c1f389a8940b275c50f83e313f928064f08a1b07b6281a4ffc4c1141d27e67758e4b1c9127be1268d2893970f7cb4449bd822a1a8c62649b59df60bec7d349b188b6125a4cec26704d650424c5c26704d60c6c18c864f0192360218ec0f3063925f621984a0927303ccaed48ff8ace588a424c26d04d65742411c67d0641205607495da8f7b099c135867d06351ed6a8093e31b9d1eb613690748eef09a480a474b8fc619543ca474384ce09acaa647258492021c0d1460f84864b1c94445ad87a2089472883d28b5340e47e582ad1d7100960ef80248b470d741ec4221803a08822cdc719030a20f44488951034e540439d81592649152e2e494588a8f17cc16392608a730f541e8864919c512a6b4c8bdd29e5129e3a1874b0fb9127e2c48d1a887f17a42de82af0c1d10962e485bb1f59108e39185fe884300743b987770c29107e3f98822870f15942b48c5883171ed494a415b9e1e440c0f88f648057091c1228a80804b09b4135877907b100760158025003a056c1d48399143227e412592c52701040e12592c5194100ae015899c804b00741d689cb02b6040c51f802514320ea400e4025804a168c1538421070e362c94989f913de0a240c54387803a189420f8421005649ba0c5c01d0842109451292bd110220f444891a5146614e43928531133a060412581aa82b7020400e841f084254a2081c3990039034e33a831a805b1c7c655402b8a7e007601684a701a628bcb4193f3292228e4081898b0492598c0ad818b1092007450284a7005616a44da849f11fd062e081898b2cc600b412484a7292228e400e8a050ede4fcc521968301a628bc3f4815b136a551c4fc83872795056e2bb843e8207129ca488a390aee00b49f99683003a28140698a2f148616b42cd85a90b46554c9248a25136a090c0b081cb02b64f2408189ef0fd2515498c87ac82b7129ca488a39003a281492489b5039600b40698a2f02c2090caa98a250aee4fccb41884913de040c9e4402d894e290c06985ad0b3616a420f85a30842524401695532ab228bc4ce89b51472062c04d89390396091c23687e90c02056c3138a3f2cca108c327867d0f5a0f9caf544238b5a166c2d4841f0b46108c604849b0f5a03241f38e0482b700b4210841f133a026c2368601094e24e4aa99559136a091c521815b0b5a166c2d485a318a219c4a98963d286900b600e8a05005a074ca03899c831726d42b28a38805b129ca488a43005a5a0c0ad899d131626d451c96630952072c1228577072e27e4655818b102912a63de899c887f058421f44a7948e00b452186ed0fc2152c2bd84a70b5a166c069870f0842108cb41815b2a7e253489d91330952151a3dec5371465152e01684a70b5a166c069870f083e10942a5911f227e13ec4be8a2501a61084211842511ce54522a5ca790059129e0698a2f136235642d6859b01a61c3c00e8a43083e1084211854b094a129c3768a0d144e126424b947d097212dc705823126a1129e25385ad0b36034c38789bd084a1ef48a349bd803a034c211842529865304b5047bd936216b42cd80d30e1e13cc3de454b884210942a584ff09f244d22a5c421084a44dc2799138894f291c53c94651ab216b42cd80d30e1e290c20f842108461094b418a39092e158cb43864f228e28cc25388e71449129e253854b148e00043f096a512c2056c48749b1936235642d6859b01a61c3c20f842108461094a328a7922564934892854514421264a3e945a936335642d6859b01a61c3c521841f0842108c21289ff140226c437689bd147615948909111099a129451a88e7144d26c620f8425225644942a289b10ad228ea500c5ad0b36034c387801d1486107c5068a010dda158c89549ff8b5a166c069870f003a290c20f8421084610943dd88d5141a27fc376924c9ab316b42cd80d30e1e108c85e8a7994861bb452349318e321cea47fc2f126ed1ef620f842521aa432427c90a08f2f1f243d2448b8c521b0200ec48b003a26d2245c79701a651945178a390ac61e5c52186ed0ebe16b42cd80d309161c3c1fc842102b628e42bb81cd11fe4bbc4988a3f28fa28943de84a9094e44ca3dec7e10ebe0fe43de493182b61f84b3287bd8f7a244247fc15b11fe1ef64a8953e8f2f122c523401d8916)) (q (ReplayFast.packedGroup 6 0x3a401282d304d60ca48264025940609b413583d103a60094193839d073e26ca1cec26d04d60f440e986eb01920e7419387e5038e0ca470289b2873b0e7450b46eb865226740744329864e03a417b839d04da09ac1f483ed140a57444d5432781d20e74136826b143e0c9c1ed83e7141657444dd432781d20dfc135832713a21ddc14489fb14464db45054327873a287c133839507560eb4375425d916624dc45a882906fe099c13595f70e82378a074c39d04da09ac12e80e913d20c9c4fb83eb07a2074c4d2432781d227a412e83270b5e16742d585a506520eac4ca4329872a092c20688b1075a278c3f282670b36274a074c25d01d20c9a10dc2671f3d03a6133826b0636576c1ce837f07fa09b41ca83ab075a086c19487e507d603a449c8d4b132226e44d3802507a60f440c28719092626bc3ad87cb038e08c42bb8cbd11b226b2194c26713f62684525824b0fd20ca4208421b84ce086c375c9fb1342292c12587e92b7e0ca62cd88b08437099c135831b0c9e576c3f2821b01d2103445888af0dd624bc19487948dd709b4133826b0eb61d7c1e9899713e2166c5044329abb6086c19480e9849a092c4bd80e913210ca610d83291272269a194c40d116220f413682670dd20de40ac893913220614650421b8fca099c135831b0c9e576c064837f07fa09b41238db1116a22b4457884b125e0ca43ca86e906f205640fb821b038e07241e889f1141219d438c967f140d0ca6136826b0eb61d7c1e98a0284bb0c9c1ce8a1f13ae0ca412e89fd004a212450a89ab07560eb44cc8a1d04861f844c5425d873a287c12e87e1075a287212ec39d143e097450a89391356262c12183ab1331097612e839d072a27ca12ec3ad073a28741ce95db0756266412e82490486261c07489aa84bb0e74aed89f5030a150c1ce8a1f06fe03ec12e893906fe0ff44d581c904460a2e0008dbc84bb1c643f0875f04ce09ac18d864f2bb60dfc136825d112a227c4b383890f2a0a2c37486ed0dd60de4508817b1356124c403908a86530e744eb95db073a27d41ce8a1f138e099c135831b2bb609b401283d307a221242498a150f9608c44d586750ace236450d89ff21810c9e1ce837f0046099c135801b1266266c19389c513ae27f4aed83291a9603a43a1828913e625fc1db8f8f055a49b4743497f84da008c133801b1f3a49b4b1a474384da09a41359005076e404a194c39d13822712193c9c90e860dfc4bf8933073a16bc136859d0b5609a42d2826b13d227544fb87e5202a35bc82682890652274c2058dc3116a22b44ec83272876092c38b8995075e277a4e4c97f133624cc1ce89c913d227544c089f70fca0934b448d6f13d927261ce95db138203cc6a549c184ce09ac18d95db04d240547cf904d20920ab431d80b11d2a1254231908d210e31c4844497f92660dfc1fe826d04d209ac4e889bf138627243f2874312fe40546b7904d20ea03ec12689cb06520f0445a88ad044650ec0c083810e220e444e048d791ae526a403c41b0ebe373c9a687950d9e18ec403947a941f57cc50b49f7941e275a4cdc99b13b927b645a88ad064f0dfc1fe826d04d209ac80a904d20ea0a2419483270782274ca1d82230e2256324e4c9d107be270a4e3c9391a95266e4cd95db01e626ca4d4c0f31351266e499899b0392280a4cdc39d148a266c45a89c693370e74522899b113222b44e3cdb1142d266e1ce893303c6352c5228a1713ba280c6d888af125e4d343af87e5109627244cd89ed0f29266e4cd85690f161ba4123837f04da099c135837902b207dc06483210cea271c51e8289065257ac4fb8609073229024e3c26704d23e0c816848f1be240a24cdcdb1115e24bc3f281c904ce09ac9c187411c0924ce522826d04d60f440e989331365001e003890a92670dfc1ce826d04d60f440e989331336288c4e38289004a0fac50a856704d2407a4fac0ed130d27b6135826719890b0636982c122f1271e4f983eb134d266e4e283eb134524ce1ce837f133624cc14489c7137d266e136826b07a2074c1e9875b1446009413389f313a627d44d382470ace266a4e3c26d04d60f440e98025138a271c4d187e5048e262a4cdcd190e824d22499c26d04d60f440e989b304d240cc012839f8ace28da1cec26d04d60e749c38743074a28941cf89ed13d21f8c4cd83d30eb624ca4cdca25073a1d0c4f689e90fc60e7c1d2938713aa1d7c499c37f137e0a2434483fd04d20ea41d38c4f13c6264c3048719267e35149f7439f86fe289434483a50b3a16ac1ce93870e8619fc136826704d209ac1cf80252ba2288c4fa89a7138227ec4e9856707da1f8c32a90371f920abc499439f8b3a16ac1ce93870e8619fc4cd837f144a1a241d2839d0e860ff413682691b8627b44df89e913aa27643f1875f0af20e7c4f1871712222544b5449ed8b3a16ac1ce93870e8619fc4f64a258b3a16ac1ce93870e8619fc133826b2bfe2782511c26d04d209ac1e983d10f92541a510c0eb133927b6133826b2bfd266e133826b2bfe274a1cec3a5073924ce49993f09313094c9be47418c9e032419043d9844a4d8a1d8c9a9019a26121ceca45131227241ce83a713360f6404389dd01a60ec21ecc26d04d60fb41f183d8876329141d48a4113922624011801b147a1f8c1d380a11336092462783b087b3) (q (ReplayFast.packedGroup 6 0x28c63e687c52a6d28ae3e687c502b22ecc3d24a25921215c2511c6e70b6528862dc85bd1a59287e27686d90ed21e9250ec24b278e57340c282870c02547ca274a1b8c1224f23b0c76120123ba417d8f82942f535455683df155d28564cd89c494271c7ca904a118cca19bc2d941c18cce19dc39041b3802e007c06080a1038206ca507c4c1188126a638286fb0b6519ce3f7867313521b02506c3ff0fea1b72505c6cf0b7e1e3431986f5127e45ec09c8dec94130b2c02c4a07828213ec26940658b9201140324a058b8a13fc3c595030861280e76c93051dcd28061e1881293ff1fa499549fd8fd604a24fdc47f093927de0b08cca93eb172c33f49f380f632ca4f8c5672ce527b60ef87792a8927a60ef8779283613ac1ea49e38fe254da4f0c9bb0409277e062864b05e10606aa38351031e06024edc357005d2766143925d0be601a217ed0611f660bf486f49d7822600ba4eac1d5280d274ea54925293a31304535485590aa110a309c14109a916962d285f30be201fc01746118eea0f3c0f045838c26160c30849cf8bea5a3a00ec01d229d273600e8b629397007496c49c9803a4eda37cc01d0df1271e00e930c8cd3007433449c5803a4fa24e1c01d1a450a7600e829c8eeb00743ba41af803a06ba0eec01d03b90dbe00e836e93830074b4649bf803a47ea4ddc01d270926e600e96968e43007439049b7803a5a7a4dac01d2cd5185600e8614936700747f849af803a40424d6c01d297526ae00e95fa93530074823469b803a1a6a0b8c01d02e1269e00e8ce8934b007466449a3803a45aa4d0c01d2831267e00e915e82f300740bc499d803a476a4cdc01d2475263e00e898e8e0f00743834999803a454a4cbc01d2759265600e9280932700748d54991803a468a4afc01d12bd263600e9218931700748f9418f803a063a0c6c01d0319261e00e916c805f007401745b3803a16ca4c2cd7d018d260e3c585849303416c4bfc2af200925ee6e185409273157465449338f961b0a47fc23329411c9e13682690e4d21263f289ca90470fac47f481589e645d2403c03f08551ef63ec8cd68f5b02e4ad745a383ae168a3bbc0452b291d0e6538d088e831db42af46eb807a349a2d7c5c9193115de3fa91c28ad70934afc43c3800236221e0c001193d0ef60008e228763000470f439f800234f21cec001198d0df60008df2865f0074192837f252d0c9e1fd942a863b16bcace4303807a51a216bc24325b50b5636c830285a70accb23425d839e571a12bc1132b95086e95f938883031f241c840e9ac3a3e9a014c9b520a900962e0865680370dfc135801b04364db41cf8029004a20544ee801b004a288401440258052009495d826704d603a400d87ad04ae086c1bf83fd04da09a4135898113c2275c07d8689049a1fac96b904d202a35bc45683c10786204c1be890f030228ac4e942578436006c1bf826b26d9086e00d826d04d60094942837f04ce09744c2825713aa0c7450382d313fa086caff899d209a0934327849509260b5c16a8d29210e15ac845431d84da09ac0129285064d0976014826d04d60094942826701d6097441189d484bb00a4075899d003700a400d80eb003600a4069cd7d2849008e08588d880370974197839d0036008c1ed831d0aee0734069824d06fe03ec1fe826d04d226fc1d583ad1326278c3f48411116a088c0c2818713a6370c4ec431d865e008c1ed825d004a1fbc014831d0ce247a44ed402385a6285a00dc2d3065e0dfc1d8801b0dd627ca00dc26d04d2370c1cb83b105a6284c2bc82ab06fe0e7407d832f07fa008c00d899901420924043818727b209b413583bd07723a22375c2890e850ec612e832f07b60e7e014831d13b90e76169832f004a0974133826b130e0f6c7098980865f09b41358025250a0974193c267064e275433895fe86533bb417c8ed8864f00a40f1826d04d6009494282670ce626a4190425d8052009495d825c85a7009495d802884bb285c014826d04d60094942837f05a60c9c1d583ad133e07444c68a491412092434483db13c60974afc432785a60c9c136826b004a4a1419789c3139e0f6c3819675137d0b4e193826d04d6009494282d3065e273419489c2865f008c1338269003639f40e280a0865300a41ed83290c1224e44df42d38fd2099c1d58a3d05a625ec12595f91162166c1ca898285a728f4014826d04d60094942837f04ce4fec50182d313ba03cc411432984da09ac84083b720b50c9e3ac860106fe099c1358c4f0756283c1938a17065209b41358025250a59d45004327942e1ba462783ab141e180419343298d125904327915106362772193d5dd148103a618d867d004900a601480250cfa58cc014c9dd005209b41358025250a0dfc1698a0280530094014801b01d20c9c9bf825701ea2694135904d1dda07d482c432781d209b41358025250a095c19389d684af1ef401240e984da09ac012928501d2095c19489fc84af0bdc136826b004a4a14014801b04ae03d41d88eec81d309ac07483e12099095e9bf802481d30e74012837f073e26dc34480e907b626ac12b83a9074a0e4c4c889b91346269c14481850e320cba1cfc2f704da09ac0129285270e0c9c4d5439d85ee00a400d80f513660f844ce432985ee09b41358025250a0c9e506904c81d309ac826402586fe) (ReplayFast.packedGroup 6 0x7ae16294aa836f009c1794167918e23ac15f406b860e37f2034c16703d60dcc034850903da2a3a034c22d02ce14ec035828703d601a416285cd24fe14243e687db0f8a2764219826909e2010437f836b142216cc28384970c5a1224a7c823508562a340f98dcd036e355211ac7cd046a0f546ef8da71b6a37a46ab8a790b8608f61db82c0845b07b467041eb82ce07ac219857f0b0201ac93b822d08d908e6a7d848c845b07b40b3940f29e214ec219806b0fae08f42be8581058a17cc1168499195253e400f8472845b17cc3008269045a125c91e927514221b1c6868da519c20a1c6bb85c702ce13c48cd960d1176230409c89451ad246ec37a94b70f124622116c7d70f8a15f42c080bb091a124c3608c8283db07ac0b3853b086601ac3eb87c50afa160428b850b03da08b416286c1092e12846418a88845b01ac0b3843303d615fc2c094e883db15fc2c0927708da09a43e687d3058a17cc91e87fd142107ae035828708d601a40b3843303d6146c161853d0bba01240388269047a08b409a80dd146907ae035828708d6366c69c806900e20b0c0b3853d086609a43eb823d0afa1604a78850b19c207ac02380a101ba03b4017813b03da125ca7c848d22fa167c97f41ed883207b40b3843309e249d42498a211a1a097c6d28d771ad2360c8cd86cf11761a3c67f863b1aa107ae11e822d0afa16046548017026a0282035c06b03d6366c0b3843308f608e41ba836b19c21074157850905b110760b384f11a2e343c37985bb0852010c6fb42d982ce10cc2788a8f0a0e16f4998831f03e636d2035c46b08be11ec0b385090a2e10cc11c84f1045a08d41b58207151e097c5568ce71a6e377c6da8da71baa323c6ee80410a0e10740f986d300d62c9415681691bb220b4a7c886702721fe46ab949d05b20d3a556c16709e2375c0229333118a20dc5568aaf0a0e52f2557cd35055a322a556ccdb055a31d2547c167086613c466c8d171a421bcc0a08a8d8086543253cc2f7060e0be46f484711aad292e01e944694931d640df83b2948f171c9984a4586d20e42520c50b0ffb0da4373447b8ffa11ec23582391a62343464282ad02ce13c47328d0d266235da51cc5c72a0928d60b9802e94631b3c5024a27860e09cc430885f128a249450cc6f50b1a45da23dc23903d61ff46cd8a2102ce13c46868d77055e4cc211cc3730ffa08e46d2847b1b1e059c28d94f1197635dc4ad8d68847308e416582c906e61ff46c781670a361f5c11e87c5045a04dc3618a2714622862513c57f0afa160424b8a8f0176169c277802123ba11b250cc0510afe08b411a857d0bae0c5c33f82070b4e03d401384ee8ffb10cc0b342398fa608e41b383910ffa059c408c53b0a7a0eca3fec7c5045a104a0b3c7fd06e61ff4408816700d20a1c6cd8a41059e2912267c61b0b65059e0b38a450ffa1d442bf83ab0a81059e3fe8a19147228d43eb823d047208d43e98167050e289c33e866706d6494c1c8837506e6133c24c8c67068a2e046b88d0d05f23542267ca39099e124c51dc18b1655289e51a87cd0f8a1e9a0b3c46b02ce31f415587fd0b9a28d43e687c514764dbc93f416785561ff43a88a350f9a1f143d3867106ea1f6c91e89d919b60aac01a8a470ffa17343a8836b144e286451c8a350f9a1f140b388330f4e2304338842b24fe34da523c7fd0ea215fca3b4a4594722daa507ca0f184929061438ceb056231ea50cc7fd08b21f5c23287d300d20a1c2ff85d9146a15f42678a190f9a1f143d38667147f1bf42d94a3b8ffa1c0c51a4a398f9a28d43e287a7099e28fc3fe94e3147228ec6ef848f1c12386c25284591be928ee3fe94e3147214046318cf0947313dc5d987fd946a1f343e2857f0afa16043d08a3b2d22123c01384e914721ff471b84f31bd51ff627a87fc946b133c5208a35188929062be83871482158c59c4a418afa28f61c38b329477133c51c8a3b147a290451f4a438ac6159459c8671166928fe51f8565148528f670b84f51479290e2be8581185929062528a4109ea13cc70184591bd528f670494e51479290652084ff147a53946fa84591bbd290671b8a8d1c0528fe2c08b26947728ec70d94e51c5628f62818ce0947713d47154a398f9a1f1451a87a5188928d62678b2b0afa159c61c4a2b80824ce2513c57f0afa04ec274850693630fdc07e8a27049a38623fec4ff1bbd133e2678235045a082407987fd145626c46df4a2b8afe15f45d58bb1099a2e924d8ca2b0ffa28d41168235040e1f341f189b10a8a158c51d8bf929f22a824d8c7cd046a15f45ff836907a91ff6267822d046a081ca728e1a899f28ac1168235040e53940ac820901e650942678dc114721ff44d88c44947315f462c89b18f1e0dd471b47fd8b02158c61a8bbb154a130462e87fd1c1212946fa89b1092a377c27f8bb31c6d26c63eb87c513621aea3fed4f9092635741808e34899f15fc2be8581099e30b46778c2a899f28ac11a9425146a08b410480e1040e15f451c8c39152a15145078a3b0926133c3fe4a3b846a08b41038dbb0f1e0dd470b4a39946a05642be856309ea13cc54f84c118aa1ff451c8495176637aa51cc7d70f8a1aec51bc465092d1ff63eb857d0b02124c246949719861ff251ac57f0afa314c62c84cd188928ae11682351456081a519c4c11849)))) (q (q (ReplayFast.packedGroup 6 0x55ea89ccfa72662427289bc465093144d60c29475267d197611b865d068544ce17996af0be61b8271ecaaf1c7944ae06082f2a24b137437351118b9640d287eca7923d541862e891fca08f1f9c39f50398fc23172801c5c50b925814801503789c616ca074cce301d105e608281789cff4c6c017478988021a3c3c48e7ea0671f248195035980619fa4dfc0db137d40ce326872ea05b51ac28d501198061dea0d9c87b0c8654cc0d945ab8cee199c397459d8b56167433f45a39b5a03742d1500989062362787c4951e1d24ce3df89329fe311b421985409f931e641504f3d9e7a0b3a2d1c5a3005d3dae38c95749e7b52242364aada90e08a4a99859f155909de2de82769b2b1cbc347469d880a1a7419c81b305e5363e00f8d8e81cb03946ca4f0f88da14d4adb4ee9864a0dfc202868f06861cbc2fd82a69daf1a64192837f080a1fcc390868e99e317246784ed1848a29aa767c50912713b364e1817324c93ae612d83b3071a08fa744c157005d3a1631f8e7f8ee616ca6c7c0151b1d358e6b1872d0b65394622685fe9c97158c60a44e389ba138c2a04e4981de016a720c52b047d38f636e851a9c6f086c2364e358eea55da717c157135538b6adc85409c57496424b4e23a80253da397c72f0e5616ca70fc7751c3707742af4e198a5a49da70bcd6324b12fa656f8be918b52ece192837f066a0ba45d94e139c1e0cfa704c6430b653816192837f080a190c19b87c49c07055c1974df7818211c26fac231046e0cbcafe92049be71d243ab868e9bd738b42cb91fc9bd31a744cd957d05e5378e314954a9bbf08ac11d813697e302f408b4b1d963a0f845f84ddd849e080a6edc0350115376694d81689a0b341448d4db98a8a36e26eac7a50f9217fc4c54dcd8a5e11b26e0d2f3255936fe05c8dbd8a720bb26ddc419083643f24dac01b0fde26d43d14db78bae37e26dac5fb2a451f163e2867e9b4f14d410d4da5980616ca6cdc7032d2908d600d827f0469365615389bb031e08fa6c7c021138136262e093ab12b9360e1188d778452081a6b4c01b021235a44e54d718a664fb26b7c78f0ae135766ae83e907ce2cba6b4c69925964e9c3ee8dc49abb30441f68b189ab3124c25d93a72aaa0374073846d00fa49dc017852706ae055a6abc2c524fd34de05c8d372781302634c8d1d008e2704202801b1b8a30240eb818f029a151c1ea87bf0d85355605c864b2486506c2464d51a42e0f9c1f48af09a9f0f549214d4b84b608fa6a2cd0b142134f60ef91e313d134e627d93329a6f02e43eb820100f2265a69ac19b047d0d8e1b185b29a63039c24a89991a5b459c23647c58e421f125d9c18d176534a63f890009a4f1e7c5574c6ba92a31ac48f498f8036263a692caaf0b65348e16192fe9a433404687846c9a3716ec91f4d198b7a18346ed891c99df172c00d86170fea1adc6774d1787165222687c3952911343603085e91c812696ab889a499e31404998435d808e01c467180b90b3e0d74176498f931e0f5a677c7dd0b650d7600d802f0552075c1ae853899d726ec11f4ce9829200ba673d5670ba2549230ac66f0cca185400e4ce18f161e4484b44c583961d742624cdb80da546a323c7750c8d33662008357016a00ba66bd6032189003e00788628abb07742ae4cc99f4e3bec182908c998f00842774cc58e4218a43e24cbd845608ec09a4cbb9342031c0174cb38eea1562658c7c10fa21b024cfc1d90a1a478c11b899e801f00ec41a881d001d09c6a398270995b171c7174cab924a232a653c3f5114e206a650c0dd005d07b634981ec993f478c24646478c8e1232438c63310e132663ba855e991f16fc3c595df1305322e318841b0b7e1b348d791a688431004210868e990b04d46be8c7f82ae26820edc1db18fb075c01741918322055a472c49311c931d6a6b95ce90a30ba40ed935122f91e6603c8075047d0d3628280411a7e23044a288bb027204fc3678c75147251b41a641e585664cca033c5c5007e1b3c20c813f0a0a466c88588b911762304121920703ca04e44a291bb069e1bd40c2875f0fc21e648b1892f0f5e019c4284c7b80de024c03687d698eb172479e4c71809636da45cc50511723b3c69f4c638ede1e9262cc1152459314e12992a498a33ec486c82b31d4d28362e1827280d301a450649f380d227ca626c0692751273e03489ce836701a40d944a780d2129a615c0692481302603492e0980701a49934bdd80d24e925d9c06927752e060348cac836b01a40da487f80d221fa5b1c0691a9d103e034840e964b01a4b5940b580d202d236ec0690db92abe03496a6955b01a47684a8f80d2599a544c069196129e60348d24944301a49b349d980d245c24cec0691805265e034899c829f01a40a7498d80d2265a3eec06926d11f6e034924a867701a419d47d780d246823b5c0690ed51f4e034925c8f9b01a471e466180d219823e2c06913191e2603491d68de701a48c0468f80d21f7211fc069047d05c612881708b030584ab6457f80d209a43ce879f0cce49742d9413d827a07940b444798b1211e22bec03f240d0b1e03882c725f5141ea339510891317ac42c40658d9a019223dc2ad18dd11ce42e87ff292910762cc862a85b300dc9b042c182420b4a15fc03718fd08d668585b2845b49fc1c8406980d236520f6c6650d81) (q (ReplayFast.packedGroup 6 0x16cc4ba83530c8232ea47fc1d511fd458e1cc8893a70e08d44498b96937f065c4df51338ede11c2210c67109150cb63f98269065a4b2c34c969d180e4adc8b484212265224e155840707661fcc11a862511b61b0c29a869711252e1e1f28b86a02337442364b9187ba2e42562c76d0d1d224e5bf8bab170a2e84144889323492af656283df15792ebea968bba95f32be41f58bae9cff05bc0bb802e8fcb1fa43f28bc0955757945554d69958a0fac55548ff846623fc0e990109a6339b4a418eae88171fa42054c098b82594c32d4507807a141a449c89325792c8623085fe8fa700243e9498f9b863744987461597762e5c5c28afb17723dac5d244c797762b045d2956f15f50b1e2b18bb0846b0bdc11a8ce7058d118e2dc8d0c858f2c8433882c686bb1cbca8442c79642185416393a70d72172c26393870c2e35a46d6898f22ca2c8426386150b960b1c35c86171ad236b411a86a7023241348468c091d2a3e7c22d8dd122c60ab480a42c78c2a0d7496582c7098e2c8402393870036024c30b84630926336407580dd142239fc5864cd9a09a423480a908917ea422a30ac615098e2c8411a82f712664e9c66c86431b5a319c05c92931a620f5266cc615274e24cc2639387046a1a9c08c92cb2c2a0f5c66c916581d62c3266ccf9f1d2a45942de80371ba2343480a46158c2a0d76263812d16420bdc6d6835d2525185630a8093098e24cc0968047270e03ac00d8b0d07ae0f4c1178cd88c2b585496584c7164208d43538119209a423430a8dd11813124c84488ed211518567cf85bd098e423459086a7202a41242f4860d122e1fec30a90890926164484546158d4e117460444c78266468c2638b210652190c9c3801b05ee35f430a85cb0d721adc30b85b323f61f7458646159afa557ca9a84c716420ca43219387046a0bdc4998e2123f62c341ea86152cc21b0c3f98351076518569c3801b164208d41ac8615247745c41d9499987aa0ba44cc44c788d6131a6a7c4a52115131ea9a8b211afa451c9c382350d4e0464499846108ce424c844908d1f3e0ca417b90871bae362445e901511c659842638df3094a0ecc845838b1a9d47ee6a9953325c53e6e7c88fc11f7a23b47df48078036082410580491375031e11780c7031d034601f80d1100d3bae1a885389cb3589472c8f9b05fe3baa3a2c74523f50f361e6815106c94866201818f005e08fc0a883909e230abc788417986f24a941b24131a03e430482c90b717ea42aa097c0eb04a247dc09792f302622a240bc52179e6e405cb069024843b30dc6228bf917be2f2438f821ca3f7300c4d44d358de605fa521c7db1a6928f68fd8a43147947ee6228c390ace290c59551f3803e115a8eecaaf0e1d1cb639685fe9ca31cb472851db8b5e57b24adc6991ddd1c8677d909d218e3d4483d895b2181108639084208a9742847508fab0a96407a8ebd4211f4146de9088e96a36b3bd47d082fb209d468e3388b2196421afa37cc01b0df21e8a74cc3670721362e97e8f809b1301142f482af1a3507762de803703b906360c7818d076534361588d0c85db46dc1764d3d8b2a168438741dd8566493a061c0c303ba1232590c62508be2c82476c4a5098e23b4a4d4b21964242bc6c5846516420bdc11a91a320c23ebc862861f0c2e1a9c08c90a51bae22f447184c7094a42ec6c492cb248649646aa94f709be34f26c4c2f7046a468c83089df2bfd2c8622f8e9908ca0bdc8d18d8b0c3e185c6c482f723462c8411a90611f4e1a9c08c91d708d639aa590cb211d3308d417b91a320c257fa590c46505ee468c6c5861f0c2e2c846c4c9df1aaa53dc92192590212562c26f93030a812c8608c86a7060e46d42358b212112422c6c4908696433a6c74c8b211d2d390e4c3818f1c8546be07391aea3af3e847d18d891f4946d68d182f7046a418458b51af81ba06344d683b297eb18ec5fa4c898b8213fc3c5965497eb02c42528c890b212c8625293ab1bad2c5e7d3908d060e4312586cbf5162e2c341f18b20a057018c030902a80cf256c0334d89894a36228d5c6490d1d468e2358132a3430f2c6f95191996e36741848d08a21f0d9c6e14f69a21e43e47b4910b21bd0bb617782ed0b2e005c1425181a1263a541589014a2f3580485251659f3e424c74a82b322c945d67cf909305663a528b8c3510721390e2f7873291cb030417982f103ae1a644e0423591ca4c2c04e93a72622199431389331c860f5c11a8dad052e4a4a721d30b01d64e1c72182f72bd12c5e1ed83e9162d2ad650b8ab497eb0f9c1f683e117e945b68528301209d45ae78082ff20b5390e47281190d4e189c04e93110266125474a90930556421c01c85bb1a1a0af480a48e5813a189c68086270d7e4c2c472809d0c4e11b41678e432596343a721c09d0c4e11b416792770a4e14cc49993a71c861afc98593871b8a36b41ea92b10a460da41b58e911ab9390e313809d1a02421c7218f9ea2cb3e7c8498e95211216f401b924ea2c73e7c80a8e95288a421a68ccf9f202a424c7a48a2b8bd228aa604cf9f1a32421a1aecc0906b9457e6a682f91a11454e5578a2106f145467d382f920a90ca6a088329060a0bfc7c7514f9f3e4cc4843514785ee51848a3496b92d63e7c77983092129122e3f7848aa28f35349738cb6a27f010c794513b8b86) (ReplayFast.packedGroup 6 0x2152102c04901420da4a0e41dfab1e3e4c0b68b95040a21ec19a81df08c248b20efd58f1f9e05b403880a1003211ac49994411c42256c34787f3172a3e4c102887b066a11c49a385dd2d22077ca0d902d0536082c12d8e41148540b6b4886650cde006c3718c9f205934de113820298f7521c69b49b1803e31ea2c0c2430b0115fe33b857e85b30acc16c457b8af626c281cc7e12b0d272e00d89ca9393006c4e44aad866a2ab26f1c16d1bc5269635b89a49173010c45c413d807604f2498c7e912612716a1989c49323006c4c8448b8ee6122a6f5c3112b0936de3f3903898c70c446f54851862636da086c10d10a128463f88c628dc7006c50843cd8dc60f3291fc099012a488600d802e8cdb19b4331920d803616ca3e9c2870fa547ee2bc93d68aeb00e42ba441587fa10528dac1d72ba5468e0b69220979f0c245e74cf587ca4f32547c63d151d26be00d89ae840b05b42ee958f1f26594467a92bf1ba248b41188229040a45a6194818b15f533d6ac78fcf02da01c4050843708d6256c36187f3268e17743388f932ca22e54b48952b12660ca4b188cf5258208c449c8f9b8a1251ba67ac2a50b421c3c2788509283633d47cd51658716003c79494831e95003e8b18fa11dea003c13c51639be22a3409f8f9ca05b137c2a04fe3897637427e7c16d00e2028421b8498930346d4637964f05f626027e6c64712713e4e33a958e831b006c1d9872f03193e161178d0a831b0ecc5ca801b009649cc0c68e98972b005c9064af995f22e5208bc117047d3d967d090a506123bd2787c0b929623bae017836383ae0d8a604c6331811362602194f49b0304fc8414d63a8d60b9c4f24d4f9f9e3e147e68fd117ea3e4a6a2cfa31f4a3e047d38bf51f1d348685090a7214a323c84f4d0192961a4c4ca936306460c6c1128d0b2961339e88390f10a0a3d925abd0891a9e42324c2c02f134226121b1c01b06c60f5a574c151047d122e1ac83d282db05b4235848a95cf2b9c5ab83eb07ba2d72573caf115ce2ba25e0c35707a12ebe86c8fb1204a36248534b8f848e4d22590cb7b15762dac5b0956f15d92afe8ee8378957b31145fc83df181d1846379861086c70b9c1b183d4955740b41bc49dd87960de24ded4a31a1649624d6d489059d25d606082f48fcb3a8480f82ad1f5518560a78bdc82db56840b6448ba63e05b21afc3471b9d08d66b1868e82db05b4134835f05864c4409993a7046a4b2c14b8d451b8908d60b682c5058634820b6c16d07560d7a0b6c23502da1f9430a8627091523965e083df171d224e55e8abe8917189424546158c2a05b411a87e5872a2d2a30ad5570c2a05b411a8133274e1afc49980c90c9e224c120825904a22d2c1d684930abe2e5c5dd8afb08422ec43f28d80912718540998ddf2aaa4e9c09b80b5020e224c16783ad06ce0e944d5837102ae1afc2eb82670266124c0648933274e08d4075855f0d7e193cad284e306de1f7c5dd8afb084236045d84893826e041c98486bf0266122c3f98f0f0d85185604e835e89633ee47f68fe31f2e050c7e0448ba70e0eca1afc235169605b61af839702d90e8e8178fc1055a3ac2196cf9f137a40520b6c3a306be0aac0b690612a6905b60b6835f074e0d7ca9a832d046a122c075853d0c2910865d78b9682db0e8c30b835f08424a9c08381330e86555412a80b50d721adc2e580e70cca006c2d9802f02da454a1d1c42106be4aa425882ab1ba210844ba432d8556224c1af83a30659224e31284b188420aac4728e7c8843026c1afc42111260e4c1af8699096204ccaaa93a7046a458c44982ab135a09a4a9c80eb1ba200540108ce712ea1194a95899506aa2774299930f02fe4c724eec7cb0d32550c1eb9164935b1a5434987d107223a64689826d1cfa168e30f85b28963224c11a84b12abe27744d644b186be1a641558eef0fa2224c689839104da54ac4ca435f91260e4c2d184651556083c44985a31642185c30f93a709624b2c1af849689632aac44991630b462c841558ce70266039c11a89dd1a02187c07593a725f600841558dd10d8212c47759164896314cc987817f096255fa8b2c54109e23e6eade8998993f327c2d94aab9126458c2d18b210556339c099823513ba340430b861f01d6180420186a702321ae45088493092a1cac55786dd08be1e249878dc50a8255fc2788159172e2aac7cd4d018c2e04cc07380dd2aaa344c22f95a9142200bc658835307210d7e921835f24b12aae5cd8aab18622be24ccc9991f3d2c8623585a291cb1afc93a81328b47168c47289759a0211b2472c2ab0b461afc09992751cfa224c1c593a7126637449658d1d07aa11c22d1c6bf11ca08d49a3801b05565944710893322c6224c20186a70232024c04b8b21053617f44ba812d0256124c6d680eb135a125406e85a3047e00bc0a9930f0a8213c4ade8f9b9f3626666f8908692eb224c14d8235023235f4403846705561afcb2889330932277c1eb95bd0a0f424c7798f9f209a02a428340d1ab7a3bcc843818b01a1201e0498251100d131e2638b9691cb006c49986bf11260aac04b897525fe4b2c60388e51332371415592ff25961afc4498933012e301c4728999248635a62338498997735a455f49758d7e025c0498e21112654944ba812d0256037490c4975aabe35f468991710722))) (q (ReplayFast.packedGroup 6 0xf9459a477b96a62dc457587b516b10fbe5ad83ef15d9151e33d89c70d3612f42ff82290f82104a102c20516ed0fbe1f28b7a840b27445b2400f88d6119c2a382050cf603445ca877b1602006c00e8461001e01241ba8369014201b41f78baf298e50f40bf84990a16506ca7b8c538d3612f25d7c99b06850fbe036804907de363c25e94c7273e32a21f7c7d10f861f2c373929d2a91003e17b85ab1c8219f433d83930036101c00785a1175e1d1ca0094c71a16089411896b50825003e67d83ef06d6003a1f7ccfb22ca0de47328365076a314c77a8fa11e9654440f78861114e0fba629d483085a3b6479488c503de22a41f74baf8cf6190c4e38baf0dfe1b6436a8c530a8250044738531045e26f25d7c2f7175e33ee67d8d239dea00ec7a54cfba906348a629c9c70dfe1b5c36c86d50a8214c41178938975f0bdc8b2867b06f20d644f28e91175e2aac5b54baf9cca39043048fcf175e520c2168ed91e523ea446281ef106e46622d5cfa7290642722a3c2050cfa19ec17b80d107262c042ee80710a8e50fc93080a126a61684018804d06ca39041bc800f8e1e13c4007420581a22e543bd83931602006c43d847119f616ac33b87f1040a53748008359133516ae5ca847110f60074681967b1bf249842ea93e5003a314c7208bb9130a16aa629c01d1992314c3a34cfb80920da44e087c30f9646a2629d02d18a633ea816cf011f5a0c148494d23807e3b6267dccfb14d6453c6918ed9019a2bb2691c30518de3bd267dd0490c122d1476c8f2903de2cd25a2c3052c9d2bf63f8938a8ef711ac23380d1168a0ca400e831907260ffc3f88413045233ec3bd8bb91c82261457e804906ea02843d280730f9612f25a2c0d107260c6400e967b24c20ca45a2867f0c82119c230895a968b0c6400e8d0306522ee42ea8e41176e18245a54985976e18244e88b448ef700a42d5d1d1169508163f88b950f9a44cc3f88b0107fe1774a1f96610f9a4d4c5b1879d06f1019e1e18ef31ad642247a4909720ea019c84341df9df63d440f7835c81a30814b28804b0f620d9c0ef83b31afa0f4413382212abe024c230846706e20dcc2eb801d0cd619f439787f71d32034469185a10fa61dec2aa930f0322150499d89848aab155424c40d19afa0f4408c92d10f96266c37384e3005e028cabc80d08a0f4fe44d142058766141c10283190c860bdc00d81df08ce459433e85aa95eb0d441ea87c922e116aeaaf82210cf61cbc8b895bc840b141c00d83b303be0074233846b1afa557c102950b15ea0da42d5839095eb18a47078cca840b557c6be801b0766046410283691b860e443e487d115ea0f54707902c840b35f41d992ad199637e42e9837906a248ec7209165040a2d2a91dcb0d2092453e7cf8c6f210d332e1948afd1c81141e283867d0a0e0c64b30846707660e341c5838f00e2006c0ef801d08c2025c33d914f199545967cf9483210d453e24c80c5229d332e6be801b080655fc66591638fee4772665c50903221264403c0c5005d141e1d9880703be119c08c801d010211ac6be80d32a16126492183290a0e39045cd8afd2b660564b1c86091686332c55b480788ce0ecc1c6838b071e01c400d81df02320074681967b25fe301c33f85d32afe01242308d7d100e40b47be82e9229f3b34017502d86520f442838b4b1c8208161028b9a984f3e8c2c88fa495eb05c42a0400f95ea520c2de8ef51e9642840f8800e95eb3b647948fa11f5607c48b141df83be59442eb866b03190d7684e907b218e22e47a842058c122c4a0efc1df0766100c230846708d62e5400d835d0cf619ac33e872f040a2bd41b58dc3072208bc113823705aa40b43878c270dae500449c502d8dfe271c2ff869f15ff1f2c49c435d83be0ecc233846b003600741ae83291c822bf41b482051b861f241e983750b5639942a084f12bb256f45794afd8416062c57e8aff0c122b924adcd452906426484d9017213a2fd4827435d87662e5400d864308e2256c2e9835d0cfd3f3e80b82af1f413e161bc8ed789d63a42720d0a329063eb20efc071014200c41d9838b0bba119c2358b951c820bdc33d867d1dae348c2d0957f298e1c3c1da84f10a12584c0ef818b0b76459276bc01d1c8219f43fb83b30bba100c00d829b138e0c64b3091529c830ecc2ee8403003a390469185a12cf615fcabf4e418bba007472083b305360e2c00d86670cee575c2d94e4187660e3c20187f7180619fc2e9957e86835104038943f02120d02613c72b0b424bfca638f8507212a5e3048a970982309a6b4d0ad2042430c82d8bf521712c0600c926895eb006c397957f06f20d441aa94c70b661a842ff4af3a092453a4adcb952ca20ecc20181b308e20d441bc8049040a02843e893f887b31b3c7ce41df9f4241dcb2b909e803b05b45ca958f1f2611ac3378665126638840ef895b1f2611acac7965103be35a424783d9003619bc00e86c708c21a9c39a8753175e290c76c8fab1f4200fc73d4a4390aa426485190171dea179c15795f0930355e49b5921687b3563c6b4846b126605b45ca898107664d1c34a869707b2123c816893893030e4c7c9846b03be563c71089332ca219c40b682050652082c0c58b0115ca2bd482483df15e60d441e9495b90f611c434c8ed723164d1c11b923a90ab2604a4147f38c76) (q (ReplayFast.packedGroup 6 0x3ca47ab8e29117a1ffc21f8f369aeb35d42464d23a3d61fc43ce8a7886c30d841c8403f9a46010c01f8ed29d9b10fc2de94789cf742747d390c728a63d4219dc40f282e0cea71cc4b9096e500411482372b59129e3248645094d1a7605080711b1e4acc34e83510af9301e2cf8c0725fd36563f687a49afb100c6ca4d7ba2063c840f78f74992b0d44b0d4b7d992a473a537ca0b209d27f65be8b9314de2e9c07d89fc99f737c476c4ce7a77a5002665cae719cd32f688d84f5223d321686c90931416416a3dad6390f692fde1e494cb06c902463c881f501212ef640f918e93bb19244ee82f2975b3d4428190c69733435c7ac8faf1456408a5a2c6ad176d27fe4ff94a296071efc4e6400f88ce003a561cb95014201b469d4a4b8fa21f2c373869a9487425c7a48505210d003e00784a093ff2f94a7b49c19f5e520c85247b597322ef456189ff175917764c287468afb2c045ca80a113821f44a0e441d8b421072211c23122f90f663a3898508d63902110c3df16b5025e5ac8b5f07be2dc2025cb5f16e20fac57540498b7a523200ec02f06b6271a007c00f0ea6007400783a900921cd4025826706e20d9c189846700ce35f411083d107b1019e84390971e92499c83a404b88d6007404b8093001e0ea41cc804905ee14ec29a846708c21d243ab8cbd1afa300c033826b04424594025836908fa19f42be943f05ea342c1ea89c70f96108a2bec2df2b79012e02482f722ca09ac2d58e65001e0ea41cc873519f63e1402586c70afa19ec4e38b6b0846309c3e5899b139a2fda2bed43f05be0f62033c1190682019a1ecc67d2b790b96135815528d60b94017401d88d60072025c04b1db23ec42be8fa08097520c77a8a4b214d0076024867d16022e5400d8049001e007402585950b3e16841ec885108c2177421187cb13361a6c17a853b0a6a119c3a99251190a0da49ab926a8bbb2c041cc85dd287e0b7c1b2875306f10f6600e804b0b2a003c2d08b01003611841ec84230f6a1a6c1b9837106ce14ec29a846724a21c844f4ce9110a91d165878b2f07be2c621ecc04924e60c62025cb950036003c1cc804905ee1cd400e92610096190c42889a90a7614d423385ab22ca271c3a28f8524d655f4a6393e507b2081461394831f621e3c7d547458d8e012417b8e410b562e540078735003a1d14935957d298e4f9442a474599f6485c3a28fb1240e3e82025c00f073249845808049003a1ed40258e3906e64acc039806d08ce0d9c1b8801b07321cd4390853b0a6a1d2433589c70d8e485c4f487cb0d4a1b9c25c847f09d127a625e820528122c0a42acc4114662a523dac31900911d162f482af14564d8401e8ed2809311ac02441358e9a1d12068c5990cfd01260078049073204d43da8cbd0c520344707876f1be503460078049073204d406887b5801e01243818399026a1df4b288735003a1ed4a3081b327ca119c1ecc3d9040a33242d543d99cca309c8248b451db23ec47c686f711823ca44a2836907b21bc23dac00f00921c0c1cc81350efa5944233800f0e6a118473287b514863b647c78fa10a7600fc7c686f7118a3ca440f926b0652078ca2f41358fda49842fe943f0f9a50043b7876d08ce1264654924306822e52024c049003a59ecb28800f07320ea493088550c8637e42da85d513d2453c09a91a304a214ec59041359ba654cc09a825115ff35445a549e9801e0e64930965123a2309c29d853508c241245a28ed9007e2fdc92189df018a4f944f48ca890ab0074b3d800f0732498402480d182325944233806780ce034477a8fa1209e3f3c18140d1884a215476c8f8f007e3e34462881f065252ba024cb01172a0074b3d859d2ca2003c1cc926101a2190c43d84711bf226a49f285990baa14ec29a9251190a012493589c503a62bfa642c37907960f2449c4c279f9e428a5fbc42d11761fec5a28c271f012d165a294828fb7081489c40d1803a59ec007839924c22c04b28873508c2119c521853b0a6a1d243ab87531a123b647d08fb1180600fc33f8fab0b3239ec928925a801f11ac06887db2ca2003c90e87c30f820d9c1b885d70096099c2d8839304b2557c09a8c850cd62684a1f84610bfe40da3edc0d1001e09649bf85b1003a1f6c6278d03012e35f409a921d134204143df93ff298d2c2e5a38b4f156e2d3459f958915c91f6e068800f04b216c43ed921d0f7e006c6be8135020a531c1ea8357012e26823edc0d1001e16c412c8135020a21ec1ff8d7d2abe1f6c9bf801d0b3a025c23384611342104c66587c11d992c1e2608bf68f6b3ec482f8f051af6429a3d8c2311931151e37f890d0931019e7808fad2cb23902007cb07001e594471c806d00e603441b3837106e6193c00e854708ce019c0ef8205097a1f0c94e818b2af22baa2a3cb0701a2003cb28836700961ec42d68e3900e649cc959867d06e20dcc1c9801b0c9e0074585846b08ce019c0ef87b50e8e151c36392171607062cabc8b028f6b1ed47808f5703de2d4a585c00f2ca20dc4a044b0781a2003cb2883671c7201cc1b8837307265764219965100961ec4939864f00ce11ac583818b15d92c1e21992b30036007489985470d8e062c5a991a9242e2c1c1448b0aa353182459a51338866077c00e874703162cd43048b53a146420486c88b91ead1ed63048c0118ba) (ReplayFast.packedGroup 6 0x25cabe8baf0261025e68c80c9196a2d8c1b2940b0d8e025c4c092172bc2585415784931a8901c6007804700e202840768181029d0d069298e0a8303003c023807101421d4c3ab8399287e0d0494887cd030202e44ee414f88ce053a1a5ccd30a810606095812d080a265c2f5414f829e003c0c0812b025a024c023801b0afe0ecc1ff834a8aff053c00d800f030204ac0968093008e100c1a5c6f319410bce0a6802e829f060400780ed029d063686b8c852101053e0c0818d0b620e4ca1f83ff001e04ac0968093008e006c20987c105e60d2c1b980dd005e053ca0785410afb261c23085308697006c007812b025a05b402380dd005e05341a58dbf03ae5142179c01b025604b4049804724ea36b406e8493005e053c0a68461102905360a68ae8831b060400780ed03190ad65c68b1d2c7106360c080930306003c095812d02da011c04083b30806006c06e91af005e08fc0a781d903ae06342be82b5243234ec3e882f32ace165c23083be85e757fc2bf42b58766100c0078181025a04ac0238093003605b40c180dd005e053c2be91af031a08fc0eb81d90232020414385dd04de559c2ca859725fe0bcc9ee92d104361234314863917362c4c5868af915ce1f9c15a886d12aa5aa231cd08d21124134845915711d917760c080930766100c007812d0256011c00d816d03060374017814f0afa46bc0c6823f03ae02042bf85b5a73a57fa2bfce41138216ac35687b48afb1184987418d808e006c06e802f06a604ac201812d047e075c0a79275092637141bc85d31bc6008c8be818d1b86505422b8814831b174c0b68c0725fe19fc2d0857e830703ac00741818302060c007804701420ffc4d8818d24d613c428b850b06e20bdc72085ab052227043568d2129063eac7d88c8f1f510f6610285aa8307060c00783d906220bdc1b3927506e63e4c819957903ce429c83b90a514de421a0f3d579194a10a445d88bf027224942be85b503ce3d5c7aa8f510bba3d6a0f3c69d0c72079c5a9469d86ba07cc86046398d5a323459a81f320b1177635689828b6b3d6484190db20ba04fca2e457da11a455c84a8c8d20991056858902520be2fd485e43d98302003c0c1927507fe011c050806d00de01cc5ca93f7050a4a7412985970f8608fc0ea83bf892e12f49a1418383020efc17b8393001e011c050806d00e201cc5808b951f2640cc72091650b560a444e0831b0d5a0f6420a82250afa500425e869f0f5a060c4de457d840a2cd461394831e5207cc7d5441587fe01b40378073047e104c3e18d8f097a2fdc4ff43d98b563904038807319b6081461394831f463e047d28e0d195616421dfc181001e011c050806d00e201bc5ca93f726ca094c4ce8ac3026304c4249834babfe27047208b450b5504c6038807319b235a44ad81311a8a0be42de904f1e7e14044bf429189263d4a0c0c181001e011c050807100de006c1b88369076615f4a0e94150806344c4d8818d24d6271ca25831b0e5e0b9c442418d808e07fc1008c4c83070dac2ef4181831a060c0c041e783e643420c1c00f01e6096a0c0c183001e011c050806f00e20ecc6898073172a006c04093f70d3a06045d78ac30a82443c6e1930f06d6573c732957915e625fc249847f2bfe0f644fe4183801e063412d80f3001e011c050807100360ecc5ca818d00e6096c0c081e30a6613c40378d1306f6090402e8b0101022b0c5d7898506e63a6493a8367050a146c38887c906ba2d4c2da84ef267a08142ee87470a8656cc3048adf206e24648b68429117623144608291027220dc0c18f5b1e8e0d2c79f418380862a340f38183027e1054a53908320961dfc31c83bf0d961d9a81bcf49210e425c45c9074930b003c02380a100e601c403783b31a262e545d7801b031a096c0c08ac309e240dc1b585090e1a5074a0a88150e5e24342408984a06f003c02380a100e601c403783b31a262ebc29984f11602399428d8af309de25fc23f84930fb657fc1ec91d092ff01c40398cdb1a8a256c6b487db05f225fa5d7c6bf1c421b8c34a85fe90ff1fec8e7851d0a8106360078047014201b403783b3080608fc0c6887f175e1502819c0f3001d2ebe0388073221e370c98795cf0aae3d4a43fc00f008e0284036806f0766100c11f80711a2606340398b01172a4fdc0ea84ed2c950a0e99a909c831b003c02380a100da01bc1d98403047e01c4689853316022e5400d887f01ea2ebc6f582831d320c5c1b3818d0fa240cc8c2848503c12ebe0078047014214cc1d9806f00e2344c43f8b9501ea01b400d8baf110a0d448b8941506f21f244e3870d1c560f4a442c00f008e02845ca80f51ea6528c4424f5385ee01c40399583062a256a5d7c343067a2ebca598dc5289521fe0078047014201b40378403047e13c4038807316022e5400d818103aa13bc28d836b06e615f4a0e87d11c4212f4a04887f102a124c4c2d5ff177216ac4c29612902b256c66c81311a8a0be4827905320ae20548254d6f8ede29e2512d4c707920c62484cf4b09e63d4a2f5c341265d15c62f49018852322ec4608867121215c41488a250bd642b22b8d023203e1e442b84a258bd20a4248ccd6f0852426485090a512321e4451288cc9adf22ec46087fb121224648588d6f21553f3e7cf8e45210d3e363308c82958b1fc4562443f9e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c1f58ab29ce70afc79c4b2d94f248f2591d0f11c8a3f02434c68910d12c665968b1914b227bc5914e4b831e0e42720c541152a31042238a3287bf111c2bf83df16651e562d785c70b7a44ba0c1cdf10f2a060a6d4cfc11be243c25b7cfcb293e43ea5acce4b1b5239ca3c9cec91c960acc720440b86d20d1c1d9879306a22d7c5b8804b15d62dbc5ac940508153b1676d81211f813af636e92549cd345247344143a1c641b48908143222d39ce7e98fda9cd3448c27a912e9c973ff47fa8fd49c83453489384f9228908b6397822c9c2f3b2c75e84f51d8935866128bc908fe3582706cc0f16560fac622422196f608845b04e0b9cee048476f4d999e76287a65ecd991ecd040e5aa8abb16ee2d840c2810287bf158c1ef8a9f185a27bc62a43df87be158c5ff4b339c96306a4bdc97b076527f659c8563166523fe00d848b07a2266c4fe479582423c323c9d5192afe1d14b124441802a11022fdcfdb1d8a0ab482143cd85463f24150964d0bf60f342d088ff0bbb00540109044887f177421f8cbc8e7b1d1c2bf8db70dda2d9c39e894f125e1e543c981f5164d36ce3e487d104692c2624c84af195115562aa834a879b0a8c7e483cd0fa5054e0a98b089b5313fc2798ff68ef71dec5b74d8fa0d6438488a81432235362e1d7800e9ad30994648c63b19212c9e59a8a5d09822c9a3eac7c90fa21f5411a4b13a802459c5894d619626459c3d54c7598ea51aa69bd5cf263a13b24d2cb7914d62aec5aa8b7b049240e23b8c9a519521dc43474c07818a0f2c17a465b980e196a690cf35250e3de427c8f6e9a332cac0668a94836f19241e581b716c5336e2b48aec884308c41e843ed87da1082669c79115e10fb66698c1b07da2c6a669c3e907ce2ce2655ca7b19aa16ca650d46b0ef2573a647c98b0f4526be3f789af0d813236779908d02423a52642c6170dc531f66b98c6f1a1128362c291bd141931c600c935a836306c4537c0b5278114b62968a6e96cf3b8ca418f1a94d32dbc5348b5f26022d9a602cbbb18360f6c6024455a12e42543c59090832f065c22a4c639cd63a1c17d8e4e98b751c44934025804a10c262bce9d1f4e430c0f2909c989b35448a74c3598de3b62536d09d18de3e9a22ac11308a9299e5338a5107d629b2613d4632356319a60fc17b1c79301e8ce842c818f08dc0634bfb817e08fa5f9caed07da2dea5f6c7c90bfd127e216849f1a350f3e4de94a3079e529470b4ae981e625f2012d19d00492b4e2b38c568c8f192c062864704692b265748ad307c62b225d7d26313b60f4a5cdc02f045e08c403f4b998b86358413c45078d32141a58ac0f100b52b3634c89c4956b18c4ada46598cb2456a50bca17156a2b4c1ee8acc83032c540c04b9580aa59225c6c9950d812d4e7d3949f21392d167398bf51cd12c7eae08e6a963b29e42d945cf8b9e49fa589c6a3022a0d12580d3331cd52bce2f98db295d30fa41ed8acc9587175c81a4a6f8d1e273c3994a3581de00ba2edc5db23f928ae33385b293fb08c41a249f1829a0d924eec43701ce016a4e0cfe324ed26c632a87e313e126760be8a348a3317a428c49938d36008a4c2c79925f52606084953292ff1a6c25b491987a60f541748c7c8f6b2b9c58987b50c120602476cb2b181e0f745fc4885abf21044ad98c5a830306045f983e5183d2056ae18c7d07a11f6e05590708f9b490c25d47c583324c3c11f92af09d91d9ea008ca881a3169c06847458ece1d1460883e517d91ed65738b130c122c523d6cf31290643d47b184f721e51d9e3a283eb07ba2fea34ecf2f2c4118e62f48da88bd741bc88c904317ea444a2eed11d29063fba2bfcc5d154a130461a4487890e00ba254c7fb269d10fea418fed09f23fca148c5cb0c321f120c1c29103064ccc788876086073ef47c88f8317ea3efa148d483030508760a6899283cf23fc101418d97260fac57b4183a396418c1818f0c83032c5458f414f8c1212a2098c3552bad04b63cf879d1af904962248124812f08bc69b4073897649da038c49312b5003e235800e80db362c811400f829e0ea4233800e808f002466e8d9714563422007c06d001e03b402340678d5a434a023c071001e01b4095812d029e011c03383710a7605fc37994631ae635b48af94831a11019e0a78071001e1cd4039927518e20d9c033853b0eae55e404987a30ede57a2049cd5d174901ce0a7806d001e04ac0968093008e1d4c06e80c9196a006c017814d06f101c60c1806c80df1ab47ac406d80da053c29d800f008e2c0403780f302fd01be0a7875300da3e4c29d846705ee003c819806f24ea37ac1b3957903ce063462090a50d5a4272037c00f008e02840a7807100da3e4c3a9853b08ce0bdc39a8e7b05222e6472086ad2af23102036c14f0a6a14ec233800f008e01c458087530732025c1b8828506ce16649288e91001e49d45b58b01008e0a142cc9251014201b45ca93f700de01cc3d495830262318ca008d5482630cf40c0822507a204c20c0c99d026308745d24097829e01c4007804708ce14ec29a80a1012e26c40048d971ae658b468440978ea6003c02380a1075239941cc8757172a4fdc0f1807316021cd40648cb506f23e14275809715862774abe8df3175e550c35187db184e10fc54681411f52432c157901c812f0de40368073067a) (ReplayFast.packedGroup 6 0x16b6224846c87df2b4c62f435d803a0ea41d2897506e60d9c1b8835d2812062c59b435d862616b433e8db7281211b421e83ef144a14cc0c5835d029e308c09080871e0a3bc4769910b1de92896a048a2487df50241f74a25831655e45954575810e379a0a7ca5b149a053c52f43ef87de15d24bacbaf003a0e4c1d28975144a39f41d4801b05ee11b42d58205088e11242a38540944b39f402d83190cd6006c1bc846d09320834062820519ce112c6038a25139925d65d78319003a0e4c1d2866b07fe0dd41b48d2d253a50f4129816f02ee1f0c4e294c712ea007c05e823f1b9a2e02696c67d1cfa0bdc7018aed16f6332e5b39164975f00741c983a51a592c8e55592df1d912a7e5528563153d26b66218b370ad2317a4d2c9a516d50e6e1cd89ac8bbb0ffc3cb8ac48553271c15483590bb92afea4183de83bf0c5419b81de8fbb0b7c170899d15551eb65ac949f0e93427c85384f5214101ce039846c825b04b41d94611acee17d627b967c887f00e40218e5a803b568400e414d933a454a00ec46d029a10fc00e86430bea1a9425787ac8a330da410d443f803a0c4c0a683371cfa0b3c3518205041b0bdc2d5414d8cfa0074321831304d611b40a6853b0fee083455f94a30cf6146416788111afa27b421f45198c8609ac2fe94891d0a35f21d0d5192b79083633e814d0a761fdc299846d003a0c54189826b05ee101416f82e1041a1124225899d06c3454c4e3420d89e249dc1678e7d06860814118822925aa2b9c591414d88da19f400e826b029a0d84a5294a30cf60e843ab87491be6083421fce85089253da1d0c67b003a0c4c3fb83a123ba10fa1b0c14d08da19f400e8315062609ac30887350eae0d846e88e7d0a32081422488d9138e08c405e87dd298d0d861b082ce8c2319ec00e83130fee0e846e88e7d087e31f48ee443f9ba2086c1b48da8874300741898d0f059d0d861d09488829b11b433e801d0c860c5418982f7157e19ec5d7814d0ea61d5c29a840507320d848b38ce71cfa081421f8b6a829b10143fb91dd05be053473e93e50686086c102915d06d2332c5b5414d880a1fdc8ee82e105be09ac03e85fd066a459c0ef8ee9029a55fc12d86111d712ebe202846d059e0a5c1d6826b0fee0eac2a084470c8d2afe00e87ad862a12620efc1df04150f7e7d090a305663a5a1b0c4eb1d7a0de20a6c397075e06fc0e187f7029a2afa19dcfb105e7520c853421b86f206fc4bd41df82de05dc4d14143850e00241358335052a0b84179401d83be03b433e81df00360c5c17b801d059e39f4236867b01e603c42d59165040a2b9c224844b1d0a2eba00ec67d03be006c18b82f7050e00240a1846d0bfa01f46878da7257e38dc3fb849306c23864acb8c03003a174c1b585b301e6122c10d82ab1d52363a10dcecb0f5a1ed4b3c401d8bfa01f400d831706f2038c078801c8287077c33e801b062e0bdc327804f037e0dd41b480f304b6552433d80e3092611b42fe807d1a1e271c10d8da7196600bc71b848b0fee051c19d82ab1b1e2d6421f948307be050c87a4d8f9c82363a19dcd0f0bfa086c0ef801b138e1ca424592bf050e002418b82f722ce3b2c19d8205087d3b2e3a289989cd30de463a8e909a1f343c6e84da39f3e3a5401b8da2999b3e7c8498e95211233342a44da39f3e424c74a8da32111077e0998ecb03bd385e25c84b7022654e26d3cda708d91e4e92a94df0b42326219dc33b0f2536a66d48e910a4e13aa6d4cb6b240639f23ccd49f21311b767d8949f214d045e3cc838d022d0cee73e833b05361f2c4e386dd1cd2385c1598b5886c3149c93b41df86320dc41b0846d0aea55e418c827b06ce0dc4140867d03be006c5b588550892112c4e3848b0e8a078c4dd8c231b522a540438ad69b772b1c0438b508fe736ec3f94519a13a430c74e851920351fce84b90931d2a413483a90152112422c2dc902b04c61b3c2f487f286c30d84765c373063115d6646857486c30c64140837106ce09ec2eb84f1003614ec29e83b306f60d8401f8c9d0cfa19acaec872f1d963d4cade4c9da12e3d24849908720ea16e464e4361863209ec29d853d07660a042eb8361053638da7b1ced91c8a3bd27a9d28f1c953cee14982ce9c6f14cc71b4e039e323c6a2ddc451005d15d617b8ef321263a548269087015216ec2ba4c239cba3a5c74988b91d4d303619e8231046e380a549c2310452080a1b0d4ff06c127be6118a93181a27bc61d4f359f4e430c1598e9c9e630cbc8be4f2f9c8a3e9a78dcfab293e428278ccfab21a20acc7504f11a02a3a54a0f908686c3264419e823706c20cba5b3c1f50f1e2d9a5b7c5a916dd12fe6e882a12c9a01d425f4ee38ace315460a8c2d13de2a7a605c53324ed108600d847f18a610849154adf8982302a56aca4f15aa130456f4ee183ea2ce276fd33b1d91275e344891282f309740bc410f821e275a76dd029055a3aba765d27f20212d8e4fc8ee126663c620a6c14d16c53b26a7683789d8b1f0c2ff47978f821e5a639d41507651cb6639963a88a7114c3964ea9ab7a1eb26eec0a917f936a60df8ddc99e73aa481382ad1f6929fe7e8903b055a3aea49ac7e7126a411a0c1cda91a62060c7628f831f8e33cc7dd4a5994fe2a641f58a589b1f36a42588e451b1d2b8e156902895a30ab47454ab395a2)) (q (ReplayFast.packedGroup 6 0xb8416482ab1e36026404a867b013a19f40a3957905ee2d4c36e801b0c6a0cf62bf878f1f9d051e24c8099012a027c16487cb0036169491f89c3067a051c34d89388b4b031418c44dd85863bba170c01d038a19ec1b0801d0036266c35189a5001e0b0c2d287dd0db21b6c37d800f05860b8401380990cf6006c2a08517133e137418a8ca8867b05bc19e47dd803a003c16182e1004e026404a867b06c2006c4cd87dd06b60c723eec9a5003a003c161867b06c2006c4cd85a514b615023e4c31f1f410d8600e81c5001e0e9400e81c5001e0b0c16489a505ee01c400e8a5b0cfa0d843fb81c5001e0e5404c809505860b2400d89a50cd612644d18319018a52940a689c70bfe1f244e693e51d9e1f72581d5bd22c9268e11884bd01850d8600e867d038a003c16482c31346296c1558c7d00361fdc2a08e5106c1268e00e81c5001e026404a82c30592006c4d2836913462c0c079816f09320c64598c0c5247d268e0b9899d1346038c947849929460c62581d54900360bdc0bf847d028e2c0c038c31500e12c0e33d849906322c0ca0089bd17da2732581c49912722fb47e6457d8fee15043ea857c953f1bb442a4a9d8fee15046d9853094b70eb46c54a53821e12f24d6c4f11cd12696230801c90ff3ca46378f4a8f0b13ec84e47779f563914850433d8f961f441b495e685c3026491f82e106791dc6017810f20111d9e8538df11f611cf68518f5721b2442c8404647a146527c7d646358f961a7c18c8b31097238e41b1810e8b4b026454f819305c248fa2aac1c5001e0b0c16482ab213a406c8548fa70aaa1ddc278887f10b515d61db86348aab0aac1648f2e813b027404d800e879f3ca46f88f4a8743255c4a68841111e069ca679500867f117c3b342e59a16498c1b18b9a84bb2dbc6468d312056471cb058fba841b2a1c52a8c311539065e7d89025055a3a9a06fd0c7213a019485f401d803a1d6406f8493062a0c5c00e82f708be065c8ea895a832f007422f80df09260c5418b82f7058a256a06fd5a1007d025e52d8a5f14a61c5c3448934807f025c278833f0cfa00741d383a9074a576406f837106e60d9c14085330e4200fc0bcc18b164d00fe8ea923d0be2178420e801b0b96128c629810f027600fc0c58c230aea582422188d10ff620dc45d816908563d2a06fc01d067e0ea41d2923d0be2025c20e85cb0bda4754278801b05ee0c6406f83d90b5605e47239165236e520c2158f291cd63b644628121177905e61b4817302fa44dc4e289fe81bf0c649f2897f1a66314c089823104522674209805b1605025e0bc801d06e20e843ac923d067e19f4140819704a6097454980df012e16920cbd23d147634f4abc4179803a1d6433e83a1247a34f420e91d508be0cfc00d83930632065c129825d02f205dc3234197867e0c6400e8759074e15041c9867d074248f469e91d5041a47b41e783791476016c17b8e9105ca065c3a3857f0dda0cea1e7c2f7003a0cfc33e83a10eb2475491e8d3d041a47b41d385ef083a172c2f68555165644dc3f283cf199615fa2aac33f074e0bdc00e867d07421d648ea923d1a7a08348f685ef083a172c2f686010c9e44dc3f289ad079e15fc39e86ed0f0a16a21e7c4b308fe49c2106c33f063200743ac83a70a820e4c33e83a1247a34f420e91d508be006c2e5855500b60de41e787bf041a08149f2897f032e47344e643cf8bde0ffc53c841319420f3a2aac759072605644d243cf844e14c21d0c3a5067f04cc00e87590aaa47542e585ed00360f3c4088c830e5e0cfc33e87f71afa48f41d0837106e60d9c14080c71ea64cec91543a1abb213c400d82f706322664599805b07420dac3b84b3386d205f43b8c4991ea6528a2aac2f7079e007416582ab0c36006c33e8547067613c47b191652bb23c6c3c78ee088433e8474b82bf202d0f3e00e85cb0eb219f43fb801b08be0f3c64191d50bda155429b8759083a172c2f687f70036320c8ea8555038648f42f781bf03ce34f417b877106260d9c2108a518e4255e442a48079d2a421c64690972c124632210c97f18a6108411d8a788ee3086c8b284eb1d2238322aac541076625ec98785551af90f3e00e82cb0cfa172c17b83190c86294430d801b0b96190c2d982cb058a0aac22f8759075615041e7957d100e1a06a518e38879f190c2e581af18fa45942d987f70c02193cad284991e3603141e794a3137a1dc4340939f045e1344a37833b0f1e3174b208b33182129461658319058a0bdc9f282df100f186c00d85b30596117c3ac83ab22ca16ac2a08abd0e8e15fc0d781930dda56f419d8cd506ea294226ec4dd1819191e8b0849922ba01fc40343cf879e4f9432340c786263a6414080c6867f0cfc32e831307220da41a9805b1389317ea4f8d08980f1bb455e4baf83e607d476a4b818f3a43f2598c01b294603147754ad38f3a1e7c87e4a9790220d4ca0a45198eb20dd40bd851894a3025c69b8530932335cc3a18e451a110d7654b8c40803b568400e83a706ba11b424980e3062e006c00e82f707520e941c991671cfa16ac10284470892112c2a089c7133a1bfc591435d803a0e9c1ae4575966e36dc0a78ab104922cc42ba8aec829f053c52844dd9322137419e4a9f9322064c19ec32f0679293680d90c305623a72512c20524ee39f24baca9f1529) (q (ReplayFast.packedGroup 6 0x384a3f81cf24ea0de47648b23001e0d541c5815525be29eca2481d5005e37144fa822904ae01fc73e8a2513460f620e7d5d901e605ec0e78493281e10cc27881e30036081c333867728923b24a6d93fd057a0b241658dc51846297c363828f86c22b0c01a8b1904ca04fc45c81692136428c80b904f105a106c2dc85e9051d2c6684090792096404c83b85b91c4e106c1318c9095873d2c7a38f371e7e3d3c7ab84170b8a35a46a143619eb6421409f836094bf512427881e31ae216cc09d85e106c210a401a8a8d02d2426c851901720ee413c416841b0b720984367828e88533d2c7a38f371e7e3d3c20b85c5085200e4132806125910d867ad8a8d214d081e0bd967b01a21fdc0ea822b072a2c8c3998ac2839f094c24a8207281e073c52f836101a12bc693880d10fe2287a577d0f118de3f02559c9bb04112aa65ac8a8798de1d22542c61b195211242368a83858617fa53ec32915f61dde3bb8fcf03ea3d8a533ca650931134626884bc94cb490c06289df28365a44017844b2801298610580ef040e26ec227846c94bf094c0ea45dd892631c4af1415b82b635ea0eac207039e0754277436187fe502c2ee87f106c11f260f180ef01c200bc09d8a8d0f911ca639486e70a621efcaea4145828a14c252cc1250979037e06f8fa694ab29945a68ab7167e092489a49ef8c8655849a542e185c211b24e3c379076655fc1a893e52695270e7d582f920b11cb65d38b9f17261a1c39641b7836e1a3a4d2c55513474544846499f9f62425c1828f0492731a747398e5e902b05547484339867254ca400d2cf06191fce6648e7a8fbb1f043ea47b59d0a0f5a3c9c12107bb2a1c52a8a7d07ba298a335d103220e43fc88084f50a8a27ba205d5bb18ea0de2063c4490d3e12da024c01d092a01240c580c70eb2502433e848f14b60e641d685d505ee10cc22c840b06260d9c2e78b2709461e543f9801b12fe122cade45cf8fba4232205c4dd15da1f7473e85cf164d0b868b38e80818f031c0e28049003a502433e8495091e102c2ea866b06320d9c0c58465003610cc22c8b2b02862c9c251879512fe0b843f9848b0f6919ae00e849500921754063867d091e0674189818b28120bdc1bc8465003610cc22c8b2b1b46050cade8b2706b225fa2e7d1670f5612fa205c3ab018d050e5d690c0818f00742ea866b0036050c1d9872f0092502433e8495091e193c219843708160c4c1b380c70b9e062c3ca881510021e4a40ac48b102a0a7c2d948018f6a1d148688f570a0643623eecf51218e43042d78503165d1e5625d8dd11c2d102e1d995192afe0de40c5846508151e4e84b8f492122140c58c440b801e102c73e8af115ce2bbc37690968d4b043c31ac69b11b116be863878f2181169625b84b900ea564a0a1c27b003a050c23283cb88ce0b3a160ceff21a23eac75082c121550aa686c8fb121623a9c1608f0482870af40248379072a007424a831928120bdc24782c30b4a0b1426e8437086619f400d87f7028656f415483cb0fa5169622c801c8a4b1c5c0c38c210a490b8685c902120b62fd485642a19eee3cb42b08f72841b450c89e85611fdd056e5d7815a828709ec024820b04b60de40a1831882cf3a840908efe820710cc00e4049803a10cc0df801d08ca012204bd23d23aa31ca024c64f003a17540248371092a123c33e866b012e040c007801b08b214d40ef836902cd077ea6f81d50f25059e8ae84b905ee13740b382050afe3c643c78c5082cf15f42d241038c9e00742ea804906e21254247867d0cd6025c007801b05ee4aac1d9836902de100c397915d22c20e4408184b9262a13747f887f7153a14745ee86dd17ca08143a3857f157a1bb462841039ba201f40ef4097801e015c0ac817f2b761104afa813b028a0c6404b839904b60b840b38e7d0205059e19a82a0812f0c64007801b05ee0ecc39784590a62137410683b505be059c2be86f30b5e299c78c86350d4a025c0fa8f008c6b18d455946f39d4e3a8427a8e9e8d4b299c3048a5f15060fac553420d8e8a1ed40c08a170afa3a8c78081210419012600e8465003a119c1b483ab075a0dc4155801d00ae006c2ea82f7059e0a1c00484590a2a123c24a867d0cd60c6426e86a503c63ffc8ae91610fee3fc425c8a9d0a3a4c545ee8be50dba1d1c2bf8c071d4e43647828fb10242012236ece9d1f4e42a4aae90c28d4b0a1c004801b02fe55240a28a9c8c6b2a14530956f1551059e52c85a50b5e39ac7538ea11d3e393c74d88c902ce24fa2d7c1211e0a3bc47808ed91c3a33f22d2ce9d1f4e42a4860907b21663bec85f803700c620022bed0c7218213d485f44dd96ae333200ec01d00e20b340a343619c7a13ba19ec7950b5e3f6c2dc8fd6863b43d49998fc485c305fc23e8c770de501c6038801d05c20e9c00742e1874a01c600e8147003a01c41b9836105c219ec31e809d0036269433e82f705562d4c78d8375063a13c400d82f728121bfc8b283cf0d3607cc593431d8ea6026404f8d3d28de1a94699857c80e300740388147838a003a038c01d05ee26941b082c901320254155867b0c7a1f2c04e801b0cfa3c6c36e8b5300e213c40a3851b067a34cc34f869b13ca0c720a3c2c902e648fc0718d3327b61264a7b831880e30b841b0801d05ee269416484dd00e20bdc00e89a506c2) (ReplayFast.packedGroup 6 0xfb466c40bf8116124c24a81cf017e15040248c712a760de40d78d37072a0aa20d7c2ab05b629b205fc08b0926125429980bf0a160e5459140bf8a660aac045849518fa073c12d940f02e601240808a6f072a066a045c1cf04121504045827b0bae09f405f845908ca123c0d795490286081c25b8178840f502caa54143828628ea0d7c01b11ce0dc41b382bd040e062c59385ce817f022c10485410676022c2eb827b0932190433f8797281609f41048541039e096c00d84b3035e113c226852f0186262c7e687a5017e1f1c11f433b8a4e06be16482cb08d9022e1048541039e01240d7846708b2119421b848f072a022caa483792b9e0aa696f946a81170b3c14383950a3a0aacad288e706760b04154833f205a2ccc0458ef71dfa393c77c84f50d9a36e219fcafb163205640c5433b8a3a097666486dc835f073c10480490a820aac00d84990c820cec2e5861b08d6117c16289f5035e16cca0583cd13ca137c1bc847d067e277cab083292bd209721e6c5310cba0f3219dc2090a820e5402482ab07b20b3c2368287088e149c536833b00b605641b48b5912690f6600d81cf041212641ca809501320cecaa4840b06f203140aa802e8677006c0e7804905560cec24c832916b2299c1ab9242879b277c194833b95f61eb43bb42db91ce27a210ec2ab14d908260e7825b003614cc219821d04f6175c13e839506e20d9c16482bd05963fc424c940f04121904a058797065e271416d956102a50cbe219802709b6138c54285b285b70b6c2d08451090e13ba16dd40b13161e943e389f30ee2115a138c01b08c249cc103421d886614cc27882ab039e096c00d801d072a126410e850b02fa05cc5328a7c843b10cc24c83791556503c7648edf02aa10041ac932d0aae38fc91f805b065e08744ec823f1c023fc472187a52221084657d887f1f9e07bc7b142098bae59ec06887f72a9659bc399868f1ae633746d08d67031622e2103c6670cee502c3cb85ff1316288a0e7c271039e081c1d29274840f073c26e833b0aa9073e138825307fe13740e7854100360cec103849501de03849e78987005e113c007846d0b962a3c68181af0fe236642984207867609c412983ff09ba073c2a081e30c9e006c1c982090baa119c22c8465086e123c4c49245041645748b093cf156601fc578815906d24b7400f82870a6211c438887c10f2e0f343ea83250c5a08440148747040a15fc6db82070dda54fc4a7892f2d4a425c1f18bfe840f081c3a3421194aa2e9416d8bb90afe2c64a9f821117090b6e25882db1caa0acc79142db85b602a43ed42db807a035c40b881d22f6218c16d951120e5082613881cf0a821374129801b28262624105915d22c212649e78ab304122bc4320844f09a24d0a19dc3a504e313740e7801b04e20f6419d8555972a082a1ecc541076606640078495092603bc070819108da025c6819449069506462278527137600bc1a9816f03210cee138800f09ba073c2a0851d03c60cec22c8465091e457496e83d9199240b410287470c121554182c2b31c9e0c1474a45559db239ac7d28fa302422a421ecc6dd040a2ee41548bb70c122e9485c8fad1d463c0437780ab0242324a19dc1cf0a821374138800f0766066400d9413041612640b78369012e2d4c23684470a4e29941948abf07b109c626e81cf0a82006c138849501de03844c3833b06e20d9c16482cb14c211b4112844f0a4e38ba19dc0e10926125419d8461247e05bc9e7837904520d5c0aa92dd1b8a3a4442a89a48677006c07780e1130e124c24a839505560cec2aa85cb0c36117c1628cab0dbe272c6d68d4519b231bc17c904e8dbf12542e58e6501de03844c383792af221fcae787c90a62008403f86df0f2e06bc1b282311bf24d722aace65003603bc070898705560b3c2368d0f089e149c4e58e910f9221fa19dc493092a006c19d85cb0c36117c1628b6f0cce16ccabe8dc512b50cee00d80ef01c2261c15582cf08da0cf4687844f0a4e272c74887c9079d09c61388371041509c626e81cf0aaa119c23582710652082c24c816f166109c615581e3041605bc1b4923f01462e9478d833b16a613fc1388ef48aab15541ca82ab09ba073c2a0851d10d21164232848f0416457425c82cf02b20a1c49a902d1666022c77b8ac31c9d022e182803d191a42240458e9496673e8c76c8b331cd524d658c8adb172d21a626e81cf0a82006c43483292826082c24c816f06d2277c9218a65018a5a4c5f28d7490d315541ca84dd039e150400d941304160564434845f089e111c1678ab3050e090458c4869839e150426e855509321904105815922c24574a098bb9072a0aac28e864f003611b430082c513ea01fca058ab3097a09045db8f1b06762c645c28ba50e3213fc49a886921312dbe23685cb058a37e44ad455599922dbc23384610aa92dbe66482ab039e150428e8a6d08b2119436e4271807a09c25accb5318de2d5e84383051de92d4e7cf8fa11f623eac7ce878f09fe1b3c8ed4b338242547258ccb850e8e44d456a4ac3aab633f252fc35b0b65272e202801b136e1f5a4d1d67b01a2272a26ec1cf0a82147417b867d01e60074233845908ca123ca04915d25ba0dc40ea420795ae0d748c48bde83ab1b7426e82c10afe1e3c15441cf803657640bd85330866503c24980f301de)))) (q (q (ReplayFast.packedGroup 6 0x1f0476241038cea040a295c5dd06e619d400e848f0ba6144c3a9846508ce116424a83190daa0e541d282cf0a560a1c98a800922c51b561ba94090da91b7e16090c08dab1d4c38786d728de15641b983190daa39f4b2e816714d51b563a9870f0daa51bc69e8287282e1e540048531262a15048ee83a70fed1a7e3a9897a8d0b144c23645dd8cea177233dc541076601a4394466b8b7218320b3c16721810e6e9a38699073517762ee803f074e012231dca6b15ce32322ffd0c909f243522eec675075201222e7c20b147516ae2bf8b272b7a3b8c84845a5866a2fc2006c80f001a02322ccc599293e382a2cccebf02423c5a2aac9bb02ad0f6613583d887431e341d0423d85f208f2295c7ab0b49137e3b983d489bb03045fb44db8602282a268c1132745114e34f8452898b0ffc56244bfa28e4642258c2311559121e04e95a08673191419c440b84da33a2204c26b1c11094624a8d5881cb094407243ef84d63c3a1f1c26b1399091e1238408836751840d943d99bd256621e6c56709890e862df8a2686bb0fec8fd433f8fda1be219dc9fd16550c16341868510b10b965dd8bb10ace2bea170c5cb099d022e045877085532d5c7d042a1a5be1db49ed847083bf077c2cc925484bb0fbc59b42118c36118454141d58c3611b42fe82ce839f03cca9d41a99aba453a0c9ccbb15f206a438b8839108223c44ab940d2a7e13345da415b97522bdc5d18b9302b6159c5c7418d86f2016c4ed415b9aba0632045c44b14a500fe00d81cf0116025c2eb803f0cfa1fc41d28b9500b2104c1b3927504521c840c584990f4a502c593876914b100fe04b85d701160e9493a803f02b5053e5f98c8c807f025c0e7808b007e0e9493a801b03262c9c1b8818a807f025c2eb814f24ea00fc0adc67f00b2536201fc097029e49d400781cf06e200fc0ad84330b9d05e60bc908c8327175c140801d08661164247854112fe12e40c9810e835f0d9c3904143976e29c42608ba0812f022c1ff81cf029e003c0d7839303aa025c21985d5092a11642328541040e147412e8205164e1d1c73e828702860ca481682c11bf218241ae85650f2e2b1462a4143976e2b5430487e723122e1204bc1d501160e4c0d7814f001e073c1088097040a09c42e5927f08be340c2f68a111c1e0ca4249814284e311b48b38e7c812f073c0a7800f035e022c1c981d50422025c8f691d505c108462d58205164e1d1c5db8ad50c121f9c5c2824301b206141d041d5835e053c00782f70cfa0074219849508b2119424785410a3a07520d7c14f0116073c00d8393035e08442ea8459091e081c25b421180360e4c0d7821119ce003c236820d088e11245a58541229e2fcc33b898b13c508462e5841d08be340c57e8c52841b11b46878e7c841316ac8468cc91b5a45420d7cce7001e19ec00e8433092a116421b848f097e150418c897f245238e42d082e4829f0e9404540bf97b22c1c53a409795de2fcc57683e114222d6a045c1cf0116025c21e845908c2012405f9275172a0d9c39081af18462c9c59b84472b66053c558808715d906be5ca9275031505e677d82ff20a902fe0458049012e117c2308459039e096c19e83b3080602fc249817906f22d4c02793c514de55241c68e7d18de426c827908720ee427c17c863b047905e61d9801b06d2480c1a895791cfa3714536820516d6111c76493d30e0e2d2c6a896151f3e421c0f28e94817f025c22f846108b205e405f81790092025c22f846108b2073c57d91651c062d4c0fa94831de905e60458049012e117c2308459039e0da490187f31cfa081422389c70a820ca42788210812f022c0e7801b012e175c93a8049172a0164b28846d0c5649fc20e85ef07660d9c74c8721046e062c6298b26816f59bc1e98b0c812f022c0e7801b012e125424980b7244e11b42e5862b24fe107468185ef12fe050c6e295090765050e6a2895b19b2454417c8205200a0ab474340b78926125417b867b062a003c236927f12b5025e04581cf001e02dc2a0814307660da40cc930f012e552421b846c828702dc2a0808b001e073c12d801b06f20ecc1a9835502f217542478143031625fc59341798806006c02d87f30f8a043c0bc40b78116012400781cf003613c421980b70a1605f40b9846d14ce172c93f832914fa266457d87e5236e07d467d40bf96a62d64182902c816f10cc045800f039e006c1bc805b10220d4c23687f30b9617b452981788117073c12d801b0116125424980bf035e09ec2eb827504fa04046388207016e1dc410485412a76149c2978e910551082613d853308ae1684b3d874109de08220d7c0bf0116124c24a82ab039e569412d8c7d00920e5463881af0a8254ec223844d0a4e14bc74880b501ea00c41068c0f18821d1cafc87eb141e22c4527859b14ed0836638953b092a3a441bc84930c9e006c3968271196619ac6ae877d0cce0a8410685b3181e07cc1ac82db87b62c3a138c4930c9e166433b83651aba506c33541af8a662c8c0808173033629ba05fc08b092a073c12d80bf04f609d469982710a8211f40d7852b2af20aa605a88551b0d06be04580bf04f60d9c16581ae84e3022c05f827b039e09d405b8c710202096c2998271072a066c05a87c70f9e1e9406885dc84e302fc104c371281d06be0e78deb09261254236927304e2) (q (ReplayFast.packedGroup 6 0x265437f83750db61b6435b86950d2e1ba4236820d1a1e453c0ca8191074e14dcacb8a69003e21ec9188b41138617d443f41918d6e1a64106914f0f961f0c1d98191253a124caa18b0b0ab259744e141958fa2370c1c881951bc9064635b8699041a26543e183b3253a4d8c585958103220ca20c9cfe71f123e645fa8fde8323016c533403180622d3a034c02900d21fbc37e86c30c2e19b2034c14700d1060e48c8e1280d300a41b980690c2e1ae43718aaf01471d0c63e406980520dac1ba83730ba61ba49a380691cfa028ca37869f0a6e29a40c0c61110fd05f674b81211de9028e9a389331c420dac1ba837310220e44117947f07aa0dba034c6c30f8e4d1c499846d00520dac1ba83730ba61a9c295801b1a1e459c2fe839702b61b1c36c86ff0a8201a42498d1d1966028c07781908147028c5b5965d2ced028e51e8f1880d3150428e916706f617f403e801b00b637d448c917d08e203040518eb903c601a45358221191901a6723817d055240b4212842d117604e44758069056639745038e9e82fb0f7c212948327663b620adc5d3081238dc38740298ce200a20a6c1bb001d00a60a380290a6e14ac014814d0b96185c35c86b703020e5c0df817d02b6006c1bc84eb030651847488d6d22be26420c1d1530e6636920bec029029a06fc0c0817d0d6e1ae430b837909d63a443718b6b0e8628820bec01b0a5600a41cb814d0c2e1ae435b81bf02fa117c1d3819d0a5649d41f6880682fb172c143817d251a00248a985b283030e5c1d38810829b00a429b853d072e06fc1d3819d029a11b48b3852b02b60cf4138837909d624e45a38b7116be0fa4788415ba82659220a7cb43167e2b945a78f6b1699053601485370a7a0e5c2369167037e0e9c0ce852b029a0cf4138837916d613ac49c414d8cca592493a8367002e05349f296af17ca32a20a6c93305da0f4c31d83ed230101a67ce8cc11f5100a6014845f003600a430b86b90d6e01a40a685330dc654f433d83b307fe28820a6c5cb050e505c0be80090b66117c59240698052117c0a680290d6e1ae430b852b00d24d941d984030dc60d54a09897b1c7a482428c4069829a00a435b86b90c2e172c295801b0cca1b8c03483b308061cbc6be8d130f1208dc707922d054a0dc40a7849319b22c344ad414f86520fb48b240698052185c0a686e30cca1adc35c852b07264d8c0349001048208946778e0f029e49d4249815b16962fcc66c415b8fca256c66c91ed1a8a46dc20a878f00ca0be482b414f9c1e15040a7851b02b20dc419491e30fca2dfca778afb1706069c41f882714e2323407d81f51405053e535814f16950536014845f0052172c30b801b0d721adc0be85b3050e00240a68c1f0a81053601485cb0c2e006c35c86b702fa16cc29582870012505c0c18c5904a60ecc1c78d7d05321e241528371029a34749e0414d82b2006c2e587750eb614ac327814d08fa11c4194815b0c7645941ee8a170302021c0c9414d8036053412d8c2b226d0a9600d87750a56454cb249275002e32a2129c6b90d6e05f430b839326c61b84579822519de11c20c1c2870012185c00d9173054a0e4c1c78d7d003e008403a87890eea078475c417d850e00243218c03071e2bca018cab7169a2d243f08524805311b4295801b00520ecc201803102fa0da40b7817702f625ec2a0838d1ba201f42938699136e26ec11f820114ce3cc20bec029076611b40be85410e621134293857b0dc6480c129417d806200a41d9846d0036146c332866f2bb2504c93a80e106f20d4c2dd89e4806300a41d9852b003600c40c1836908fa4f0423e846d0a821cc4226866f02fa1b8a0c1c031005211b40c1857b876615044bd844d06aa1b8a0c1c01b00520ecc33786650e5e00c4236852b240617f4abf86e32c9249d400b854102fb111c71a8ca8806300a412d83b3080611b4295801b00620dc41b4850b02fa05cc332866f0e5e269c0458c0b072208bc11b819503060f441b74183932e299a018c53300520ecc295851b0cca19bc0c1803106ce0d444f285ad07da58945a58a6b16c22dcc5768abb16f62d945ad8187039215ea1b7ce7d15ce453a018c4f106f600c41bc418380520ecc278837b08da14ac901957f00635924018818284a724cc373418387da3272014c7ad072614ac00d802906d2060c1298a610eee15020c1c34708da459c3fa83ff0306124c1b78541089a149c3718e9106b239f431f436f8a662c8a0c1c66f0cca11b424c81830a821134371836f22a5060e2368533281e3b7c4e789e480534d943d6866f072611b4295801b005204043d5402986f219bc236801b0ef60de423691670d4e14ac00d84f10a1605f40b98a6700521f145358aed067a060c3b080cd1c9a2d8c2f4860d123a247c46188651a8633f476e8fba83072d3c0c18b670b311f1674189f92c4a39640fa8afa8ef71fd49a3929d08821dea1b7c69906de39f41ac8b4b26960ca23d6c66f08da14ac00d964906ce00543d5d3470ef7269c2938de48eef05ec9f08aaa8c7f1dec56b40299d0200a45a5452d8c7e14b4601477187fe348c681472d8ba632fcb3d80d11abe40d2394ce4f05623b9a390ca9f0afd1c4602d8f308e0f336c5bd46f98cea00722d6c6170b5914ae33e852a8ddf116425c4363804e0d8c17a46d5a10e3d2428090908bbb) (ReplayFast.packedGroup 6 0x16c1d982f709e20c6c4cc81172afe54645738a1707ba46dc0438df11cd5025e014803115d232c400d8673041e187c22f86010a7614f429982f70d4e13c41b8828106ce027c1d98097094203dc18883d315ce421c84a8c09209903de29e802915d2569412d853b076609bc1e18cb1041e006c250831101c60f4c0c78e99050e045415b92c1238621b407b87df1166104456795bd1d2a35ac81b8f492122067c0f48852822f290471541158806045c28d8153092d027e4a593630d2e26544d3822509c6478c24b84a101c608e204bcaa3245a045411b92fb1d31016e2bb8d0080631afc014c12d00b600a4018809f0a56118429a8533012e32fc1b582c31b861e7c3ce85d30dd2147416482cd0556006c1d286fd0412199c63e914f0b6608d422986a1028606043a3956307b62b6c6978719017d025e02d85350062025c096c02900620b3416481d90586016c353851d0556118409641d9884a3e842de90a2825b0834096916f10b621743fd87ff03b242b48e79020825b04b47d6420da132405c8e788cf123a52548514209a03642747d390a916fa45ba0f3d65b1f5904b67d1812d1f0106ee7d69333214506be85393331f6104b64a9949480b700a41d6805b005200c404f854080b700a41d6805a813327bc194405b80b61c2c0dd405b80520eb401480310592026404a82c30a56193c00d8461035e0344b3d81bb0ba6145c284890d2cde552c6fc83a506d6016c4bf8e1f025a0f4c2d58208837706bc018809780520b2404f8096835f06bc0dd41d98c1a52542b841af803600a401882cd1c421bfc0d741bb805200c41668e2112660b240dd8a4106f21b9428d41bb805200c41668e21003606be33786e3132a08420d4d15f1ad9065633382e0831b5824a64415b888e25fa018c195031a00c40ad80290dfa1e743cf85d30036199c17085b30fa60b3a0cdcc351de90656295803100520eb40c6815b072a0e9400d87f701a259ec4868499019232d4396418d806200a40c1c3ad075600fa0c0ca8115be305a0adc02901870eb41d58373007d016eaec941328fe038407a403180520eb4014862700b60b3c4998e2108da0eac1b383730062150422685270dce1b8a018c0290c4e016c167837306ce09f44998e2108da006c01884490d2e022c89286e2806300a4313853300b60b3c1b9852b06e20d9c23689332a56199400d940f0186265434c86952b6e1364ab180312696056a061c52b0052189c02d82cf06e20dcca95846d04fa0d9ca07853309e224cc71086650d4e0aac00d86c3025a1f1cab18e0f0186124c0ad84571c3616842f084ef027631c40f18c2306c210a401a8169151a20bc85187ff0cd5056e249852b09e211b422881010dc6078c363828f1845030e1b9940f0a660eac1ca83a500361264105832f04b6054c4f989ab03362fea02dc0290c4e11b402d86991a1d016e014862708da17f4371807d057a0e6ca4589331c4254ac33286710d4e0aac29583ab1a1e060c29984471b9a149c0ad801b031a0dac0c0849300b6082c0618df51a95060624c8d1d01ea03bc0c0819183522e9207ac01b005e155407a418d8dce3a441ad8359031a124c9218710831b006c24c8cb31a3a00bc0778745147a0c720c1c46d00fa14ac00d927700e615049ee849309061bfc4ce818c82b70dd43fe412d868604440c1407780ee4282051cb011d2d01de9998faa8063126458484af23e500a6014875900521d4c01483af006101a627f84f3219d00c60148399001e14ec23685350eae459c01880691cfa2dacabc8d9528161f3c75e8aa880d300a4295801b0bae49d4b248d95002e1db44c58449195100c62958029001e14ec23685350732459c018806901a239f45b5957906d249545438b5280d314ac01483990752003c29d846d0a6a1d5c0189167001e24cc3618e7d0fb21a646f2801f00f601dc43d8b6b2af211043eb832915422d048b2403186e249d4abc85ce8053051c034802900621e7c0968b8106e6028a096c069025a00c400d846d0f3e1e742e983730dfa0e5c138815b0b6618f463e852c82b731f44e7412d806201a42e980290a56006c0ad8c830f7a1dc4096415b88da01a4018879f0f3a174c00d836b0e161bf451585fd139e0ffc4bd4031805201a41b9852b1a0611b421e8cbf0a66034400d967b121a270428b853d0ba6552c374815b1cfa08248a78031144a2fcc22588d9282626ec6bb4069828e00a40c8852b035e01a40df853d0a6e065427583790bae081a0d7c1910a5600a4aa585d701a21f0c3e587d9165a11b40348397037e14f429b81c304e22dac53682051d2212d4b1b4191828e00a4295819100d214f40df8537032a13ac0d7841d24a2139c00c802703b2275407a92ed14a106be034839708da459c29b853d0322065427583a70a56086cb2480150032494427485a10ed22084acb4195872e067429e81bf1d222dac748877d005219dc0ca923d083a117c0d792750926037c0638854835f06ec0d787f28377006c42a8c53152628ea0cac52b08da09c48b3927506ce29348c0873d174a215439493e505fe27bc8258f3f209e442c82f4191805214acb3d8d0301a201a41d38397037e14f429b81c30fee1cccabc846d22ce14ac0688b6b04e2175c93a836710a22e940f380b7230101a601f8029828e00a41b980690d3214ac2e9801b1366))) (q (ReplayFast.packedGroup 6 0x3ac069452596ee1f9c5bc451987ca4dfc5bd44f389e639b47e58f831f760184ac844f3a66643ec2e381d489d3026c273c00f0265138e4dc969489b32a3c4fa40e981d2335a263c5bf110e222409c89250b2624fc32b86030de112d63838b6a895f1fbc10787a289170b340a6447185860532227c03d22b50bc619a8c7a85cf00dc8e242678b6635bc63340c38626030c02c8267056b05b401442678626030c02c80290626030cb24801708e20d9c2eb8df924a6594493a92f28187099c16482cb06e20dcc1b3848b0185099e15e82cb0c860c4c8c596af046224cc9074239a1023a4c1598f9c841308c4104418d876646841b241719db2393c1598f0082ab398485240b7875a05540398239026603ac06e804f274e5684162837101360da41d28171031a56ec09980eb092a05b424985cb0482555404d845f0a8214c43cb895b016e33620c6c01b2aaa063211cc07302aa04cc06e9555274e5684162837106d20e9400d81711b7e188c30d818d0266013c04d80eb2b7657fc00d955508be150429887c1191e131a0c6c99d08be56c20b8c1091ba630cc9cc4073a61605540c68371092a124c075804f013605c4afa95bb072a3cf416782ab00e614745a98c6f0e9241dc84f8e97214e23bc851417186e205c20c6d30b074a4e9c06e80ed02aa013c155809b072a0da41b8801b059e0634aff8dbf052a00bc4ce814b04721504b498d55092d08e607693a72bfe36fc14380eb04da10d400d9555013605b408c845908fa2a7411c896f04ce2c343568be8831b0dc4076818c82e30b3c06e804f02e106de32482f0831b0e94227417182e60c7428a846c82ab05c40aa930b058a05b42e580ed040e374c6d693a7092a03ac16582ab072a0e940c69247094d06361bc85cb02da0b9ca358aab1d221d148a74155a61605c416582c5055655541bc80e701ba006c08c846508be0cf4ad8802f02aa06dc0519609031a475a136c4950f51075615a8fba832312543d041718266064406e80e70f5212543338677091605c4236826d059e075452f831c894f57a48a741b79e72397c03081b683230644228c0eb1b810b9eb3d8df905cd0bb61768ba4856b40a4a2c8eae836f1a74a108e5e8323568424583a5075a0e540b882ab0136046416781911a1e3fc428e83ed08a106460b687f70266039c06e82cf2b4209b41558295005e0d5c9ee82b508b2386493b8533036e0cdc7348190836f06dc96842b58266026c0b681191fe211b428e849508fa114411c82b50d5a099a23ec47d2185122e0b88378890b2f846238a1d15b1099e1338fae88fb3e9c74e82d3215108e675190ad00c608e2227c395013605b45c28ac1089e092c5cb444f977256cc2cd8b9711622212220c0e7063906ee0dd80a327aa4ccc169909884fb1e2cb1342679d4a0b4c85741718556099c15e813308820c5c2eb83a506ce378c2278171092a13c46e993a70a720464af4827c88a71d04b3d8c98889f04cc2208367075a01441338495089d114674a90931e92376c8444441826609ec1b393a708a214e41d282bd023203acaf4844088a309ec15e81091ba64e643e5920e889f4e9caaa809b01ba11b42a08e2d089e3a22220d08d202a3a5484b90931e92455c01a846288531e3c67090da884b434c3c690d488432e1c5ce44158b1e161c32f43dd998e115a1cdc5c325d221f21c6c5d90e9a129c692436f92d637dc1944361a20a40bc1588eb08137121c04d425b86ae46d207bc63304b5026e04d80f686b71f3458940f78a7e03da12ace91168d03de1d5813304aa04dc083810b01ee01648fe90610b2a565a07bc255075603dc09b810723de06fc29e835b08ca4bec5a591b7174a520c79485010fc90d6e12a83ab01ee4e9c8f78ddf169639f41cb8fc881ef04cc0738255026e041c8f78ddf037e0eac29e819d02da0d6c23292fb1906313ca9989a102760e5c1b089ad16d646dc6c480f686c3107463c8ad32bfd0d6e9d3825523de377c1d5819d02320e5c7e48e7d06c207641ad842086c304cc07393a704aa47bc09b8495003657fc4d08dbf06ae51421adcc6f241639aa1a9c5b70d5a341470a433da006484a197c655182d0c76134807d005d0bb65dd856915f50b9e00d87b4855356ac58d42a58fba14c2147cca5051e44bc2df912c851f16dc2dc913084fb3a5480a8061210e3a54672909284234614108425b8b7e25c2129cf9f210e0cb4999424193de37e211ec5c52a0508e675190d72c1e3eb2112d13b1f5e16dc7d6421b8c6608f2108c48b0b65027e56d809f04922a02106d0a526663eba104c23702ae043a0f4c56716e9063e84890d521a641fc26d9058822f0b9c18d40f7a3ea3972018c029262200c204fcadb159d016e1ed83e916b900c604f8031005214cc02d86bf2a56185c830817b0a360de47648a7b13c9027e014897c806314cc02d80290036027c3df87c30062189c30b861f01ee418408084970176267428d8ec91042155c2428c9e813f00a400d809f0a160da408b861f134e00a4360411786e2509cb3686bb0bbe29044ca409f8a66016c01480310c4e187c07b9061013e204400d837906aa2e3208ac3a3055a0c0a04fd0610aee0e4c107809f1d9103de01484a0813f4f6c2508e3f04ea2aaa04bcae31f75016e014958f262614ec29e8029003600c430b861f041e19cc6588ae9012e) (q (ReplayFast.packedGroup 6 0xd9c7a38f4b0d9e074c0a38e5c83a700e45028f5480e70dcc1b8830b099e0bdc1b383ad057a0b2c13f82c919ba3b4c03980b91bd60f646c18d3b0686074c29c44cf86e23d241808f3e88f33abc1808e8a86671a2419941a796220ea404d83ad07322b2c121816d18022fbcafc88b1107a2f5c0c28243034e05844088bf886a7018c23c408f8c620d4a044c5b31316300c3d3400b8066058c418882f1032203404780890556002c02c82f7019d086e2e1821a893f001413c400d808232b4a26800d10c506ce04981b28813146495a41b1832206c21f7c5650ae10efe39595c8854319f4150434183ae2f0219bc0750b4905460a884dc812705b4049431584620efa134c5130a8d039613480e484e30aac13842918b6e127a135c625052109761f78ce281230c2c048402388fe008a128c16d0646024c18c40a38c46133a00bc0172c91024e2fc84050812027405b826b0bf2101404984131b8a02e424a809d274e1dbc05180e704ba0cdc18a846d04a201f42058340862b19848ea425d8bf225a404940a38cee024e2fc8093062a02748f0409390a2190c4fa8df90baa024c86890a11f56375c4628865013a33f475040939bf217540498dc51ef9024e6fc85d52cf6034432189f510a217e420286730812046404e846d026602dc8f8849309764b7cb2f83dd00d2024c4e084571cfa028a049c49325be14d4299825d096a024c304909287bb149c1ee46739aa617e66d6841288130274339879f0f3a10242e9864304d619f42fc46738ba6121c6fc45f9a8c229e451f44098ba619cc6fc826b081204cc6d68dc5274e55a44cd44098ce6174c6fc87030f3e1e74a30809b0c8609ac693868f046a10242fc8ff08ce70c5409940078e16001a30cc619198919b675181212185144642a857f0ac625d461684c118a9135e50495a30a5512a601b915b0a22216c26084a888f302ac019812108f2202a173c2b300c600dc173915b2392135c239824910b61f9ca5c96be8cd316f43569183179d18ae09091c88bd7018ca4784448bbb048423145a9841645a22c9d42913c116461058afa88f3231c3fd8063094a11e4221457582f614549e080bb0052125a22ac987054910a65a7842588aa10a421243a39592224a181d09120fe0edc82c42f9859a003a0c8c1911ae60dd417c83711a1236846c884ff148d0be61b882e1855605343a1423b88020ffc6b6859315cd064617c8191047608ac296419185c20dd42488da1084e1f3c3ec823b0f8e0644a708d8711b236443c5857e85f30dc42328009050e0f2a170c7d90f8e1b0c313840307fe2922163c4950051099e7d58eff0612434a0eac2c71775064e243852a82e704fc098c1f31bf504be3ec87c30fa21adc88841158036022c102407980920c8a038c4b7067212e2032d37f000e02740b68ddf016e49d403280710cf2502c00d881108b21454abf81311baa17743344065813a377c05b92752aaa4e9c9bf940b0f2e006c003816d086619dc2498533102211b4011845324ee291476440078cfa027409980070f86124c06e87f1013a006c09787ed0b9605b49d3806523aa18ac6e985f110f6491caf48cd880cb027400387c7016d001e33685cb09e21df404e81190866199c339801b025e104c06e80e70926117c29986830f4a1da43b682e104ce418476481730a1626741b488112b6201e403281151a9e29fc2f58cf3147224fc4a4813910ca001c568900a822b04540ea8039085622ec3fd8139118e23ac0c98f9720a63e542c88f7e8327064c7db8feb0aea3f920c9d49b03263ee47f6950f1fdd064e0c984a52ae63f720eace671ce22d1473a4115a906375c17c88bb20a61fec4758115055a3a3c2c88e8c822b401c806950f201d01961d185a90606171c0ea80651d6604548184683813a377a33dc5c50de919ce04e816d0266555406e80e70ce619ec29d923d0be256c49bf8a97005d19ee3938c4e8ce7100c05b466d92be1e92051c05d1cca028ca1093591f41168601e82af1d990a9e15385a113e1016e02d8b408cd74c5c4b146638fd250c232dc0c9064519663f583f70e3250dc2b546498d0645da31fc67500b118f6161800e89574e4ca4a9423088a12aca5a454987f209941a4933f0e32216444b8763125906e63c88b4e836306e40d844738b7a0acc2398548835b16f423981ac8363026c0d84017802e1876061861c8c7704cc295460d8b82196a2ffc2c9016d04b60b684650259139e04d80eb09cd17d62e086ad2371173e13d800e8b771ab455a44e38036138a2d6c52b064516ae2d580f32cea0ddc10545ab8cfa36322cdc5c30cb101a63a480690bfd166600d89bf22c1113e01e9481089d165601e80371c9d046e10c811b03f9164e3e387cf0f49161e3f785cd0f3a198c35b8d27163900c60b680308af73e74b1a90128af3022c0a1457183964b0a2abc5d7003615c470987c30f96266c2ab86fd0f4915c62eb8367018623fa2abc6992a9515561628db48a631aa43594519821214b2279c6cf027e3762209c09b2616139a117c15904b2026c0b6811907260ea41ba85b106e2034c007937f08261f7c5a88b5516ee2aec5768b7916f60ff434481850e32090cac495270b3644d45b582870a6614542798b730f0215e448840798036037401785b1023208bc03c853909e62bb428c8b5a8a5b026c007813681a7) (ReplayFast.packedGroup 6 0x46ec37881850e72515a1cec01721a5047600b8f03073a0f641b38f091e42395c3568005006a4244264808308c6047417b8059057a3b9a08ec78d0d5a04742c244d7861618c4055917726e62ff2264c01706e603dc059828f000a0d9c842813f0992429c09890968247257485340b3802e0dcc86d80050166048c0f984c986e64352091c373212d02ce1b9909706e643541b980f7002e0dc43c887a9099202cc10586bf09ae2cea059c01706e61ea405980f707b20dc435f84d7167611440798059074a0eb41ca812289af1ab486c4123954e30746308beb024633e2264c373218d02ce1b983d91d4d021635680350192020c2dc878d09e6140c042813924be0ed41db80b3023b24a447484c88167161432b82f70c5a319c83640858d5a23842644083827e1ab43c680350b720474091808502c6067c04380830166245c490893b221102ce367813f04ca1e342dc813924be46ec1fc83b70772088c42988950166195c4938923128a1ffc3789233267d02ce2c7863110121fe2042c11d0d9e04fc13286ad0f1a00d42dc882d106220bc41a8139124a1ffc4a3925f0cae1bc41fc83bb076e0ee42c4858f0c6218bc39b87392212245404280b30ff1133e3568ff91e4d11e6757893f128624942c2865705ee0c2c23c85890b1e394c05c8cfe898700046a188bd11c6010c1f084c30992381c07e94be8143423400285051a8623044a288c5106e22ec09c8367014241ea1f0c2b11c650f4e28280a086271e3436786f5127e0c4c4a1434f800a07cc1ec8ebf000a07cc00b9129000a07cc07b912703e617a4158911d0f1a1ab4884891712360c4e09c892524be0f842c242ff8bc650ea0c7c1f103e6063c7868f151e2628c4783418f80760bfa07bc5d10596005c002836706e60dc418991ff23fa03cc17b846501ee1ea42129579167207cc0c740f7884a425484b904d01ee421a18bca1702c21d12189c465019d0bfe01a80431ca509fe376968484f7093438c866282f3347c4ac80d8819f005c25040c38f1a16fc50c40a18b8a04fc3678e248093027405040178092005c1649650802f01241b980cf00b2030c00b800506ce3a9c7438e951d260edc92f888b103a125472782ff1bb9033e1b980cf0092175cab3802880930c5c13f401782f201242748016847b08f469f4017802e00a2024c01701020dcc024802884c707bc6b64179802e02041b99275019f00a4054cddf0bfd005e24a80cf057a0eac1d683a501520b4400b8005006a02041b3837306e20124105827b03162bec01f81790c021a9c49983d304c62c343f787a484c7425c77985dd202902a605480cfa4ea033a054c017000a00d40408373075a0eac15e80c3092a012401f86a71dda417c80285dd20a901268fb85fe802f012400b80a901870b2c13d85d706ce187406180c104824d2c49983d481530b2c82d40178092020400b84d720b501260548049019f098c02c40498102135c1a7804906e609ec2678005069e02a4189808109ae0d9c6ff80ce81530d3c0248373062e02a450484cf8d9e43621a7c2d105ee2824849849522d5012602483138102135c849427f84f6098e274852a809300140408367009202a426b8f0b03de18ec067c3710b2102a61b3831714124202024c005006a02041b9813f076e0d3c4458887106a21cc9178049015205a40f9849509ae3c92054c495091e3c742818f1e8093207441a8263006a07bc0549239019e058c2c780831009001600283ad099e49d41d4837304fe13a40248058802f0c4c00b427f875a13a401441d38b72074a002c371000a09fc7ac41d38f1e13fc0e9427f89b60dcc1b8827f005233742ff427f89b60f641b9827f0bfe12548fb427f89b60af41d583a504f60f6413f836706e60dc42ab8495007e082c499827b0ce21994ab18f491cba3b4c3c98f5089b7136c014852b00b1136e93a84e8809318fc02444cf800a0dc47ac427f899e00141b884db08ca3dc413f802889b70dc400284cf025a11947b844cf86e20014267812d1eb1133e21384cf00523d62267c4271eb209fe2e882cb003a559a002c27f084e001432784a084ff0dc413f80051da5122692189df17ca388a13fc27f09120dc47a54489859201640e285ce84ff09fc1b88e5c84ff00141b983711eb609fc3c6864f0f5204cc7a8820b0242062c53140738f1a16fc3198dab124245ec09c84ce800b00141b880730c623d3a039c37306e23d6c1b380730d9e3d1a039c07306e60dc47ad85bf04fe1e3432f8927128a122432787a9062227ac4f38005235a1bc424b8a090d7e2efc3018f5689130dcc00283711eb609fc03983671e7e1e342df86331b5624848bd8139099e12247af44cf8d9e37b2244c871076e3d1a002c37106ce3d1c1b9849106e255e400243d98592051a002c64f06e61ea4248800501760dc47ad827f0f1a01cc5d484db07b20c447a085f51e85001605d837306e23d6c13f878d00e616fc1b384f10922122426786cf09b61bd449f8943124a161420a865f0d5a16247a18f75000a3db2267cf5d0bea3d82244c37106ce3d1c1ecc37306e23d6c13f878d00e616fc36784db0dea24fc4a18925082a197c2c483d91ef63d147b78005940a0c440028cfe87b30b2c9008f3e86871064244427f86e23d22039c37100e63d220e9c6f5253e25b2039c2f700e601641b983711eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x100c1ff81bf07960eca042c0090106365c0c88cb70e6a1682041c191196e016400480830ea236842e384691902361c030862a8107020c04282cd190102160c88cb7001201841ba8da10b8e18ac6c3408388060ffc1d9837502ea08ea039c46500b1017e12885ac80b301646b98401045608cc2028d6d1a9a528c6bf80732696518c1778d9d196e18b42e0830b00be0c2c20083ff06e20b84684844f07360fac5c34073800a1be432d8cb480b3001403982d1045608cc65a81a90192080c18c805880e70b446b9800505c206a462f405f8406016657d826319b9014625e8b268077149ca694025821e12e200bcf0302424312009ca71010e2d2a008c5bf0d9e00d411e919b2c1a1e1c3bf88bb007622f2005c0430a0a08f2002c3d9002e00141b3837301ee13240058ca50022004c83d8367000a03dc264800b002e0dcc652801107b2004c02880430f1a141471d88c1128a19ec2c691550049014600283d901ee1324005801706e63294008801306ce41d2009ce3b118225144628837117604e445e83d305161414367867b0efe510c3f0813923761c6488581851172090c92f81c907a6105c01d8eb5002606ac1e3883905fe210a01dc8b92216090c09c925f039246ec367813f04ca1414021841700260f1c3198859007605e42f183268077017c05687f880271c641fd8185027e09940218417113a227c44d889112a2088c48a8e0701b203fc2f186a90c5e0cac348401181ee005c1b9800b194a001471d88c1128a22ec09c84c90a0a010c213841707b20d9c1b880111b96437c6e48dc71d6e3da409f88b90d9e497ca218243033e078c33d83b50fc200ec0c7801320d20c446f58c67016e165c718401386e60d9c002801707b2002c21384c90022437c45c8417008603dc6528e3b1176372c6e38eb7027e04e492f83711ed2090c0cf850511822514367867b28861f8446291bb221a1b4438c81c904ca02842618603060a48dc009854880770724a179299276a259c3d7805f0445004607b801706e6002c65280051c7623044a288c5106e22ec09c84c907b20d9c1e990ef1d5a00440f990ec802338ec4608945118a20dc45d813907a6010c8cc90e921da1414546813b0f1e074c48386c70a8600ec277400b899203dc1ec8017000a0d9c1b9800b0a060044028828f21f23b0c872878f03e601ca028c011002e0dcc00587a90992001428180f707b20d9c1b8843300a21e3c0f98b2f2812016435f83ad1892312c86b8ea52106181c039c03509e5014600880172129004600584c90f1600440288433002e0dcc3d484c9000a140c07b86bf04263122028c43309921e2c00b83730f52001428180f706e207cc597820b28121244075805917521afc54c83a5075a0c046248c1118961f9c126856b27f635945e584bb18510046264800b0f1616fc002850301ee0f6400b8367002207cc028813f0d9e13cc4b980351d763b04356847880a30d9c83b403b8a6613b2008d0f721ba1b3c4b9893f128604e4492925f076a1e2c2df90f1092e1ab44c1865705ee18cc921906280174244008800b002e00ec869836720fe13241b9826d0192014417b831100e64162028c083002e03dc35f84c907b200141b98059074a02a402840838d5a4302028c78d07622a9c5df8c1d07ce43040418ea08077378400b912906ce438c1ec8ebf06e61ea426480110b72002c02880f7000a0dc42368497223a02ec356808503c60d3c189903f09e23a4415e85fd282e459c18e8527072e0e4c12d8316802303dc868400b801640f4002400b819e424407b800b1e0203dc00b914b000a03dc1de84c906ce1e34185914121d600ec40b881b103e04e44a2892b002219242c2403b861603dc1ec866d01a900462df878d0d9e1bc426383f9077646ec008871907ea4cdc45386af124e1612008c6cf098e0eec1fc91bb0de21c643f493368017424426483d9000a0d9c2dc811d00760e743c6830b09ae029c26790e704ca04fc36784c707720eec1fc80d7002202941be800b043e058c0948737023e1bc48bf8b2882c7001426484c707f20ee409f803b11a2233441b888d115225140b183f50786118a10fc5b90d561ce462d8584823f1e3426383f907721b3c09f85b90f721c6438e838110261bc445689471292250441a88a90ffe058c1fa87650c15002e0d0811f001504a601d8129043e067c4968163116e20c4452841107e90df62f1862f235904a646f9237284611641be40d7800a13243c6830b098e0eec3678265007616e45fe88171036207c4a28833114e24ac37883f5082a161439a87370e72101c35483f90272001409f91bb0772058c3fc837b033a067c0d0806100be0ecc91b82bd073d029e185878d007616e41e08eab027e1b3c06b86f1098e0fe41dd80a70772136c5fe927b1651029e3c6830b098e0eec1fc85b90d9e00ec06b86f1027e029c09484db07ea356c59444c7aad6497a094c3f7014e00442dc878d0d9e00ec06b86f10e721cdc09f826506160eec26d8b291116221c2638835124a16240b185850a6222b43b240d78616251c4a48943103a22a449280d701aa0fd42c280a50fd61ab409444db86161e3401d87370e72136c0b188311032229449280d507ea1614354865889b70c2c0c284db0492092c65380d489b70c2c0d588391026243c05286a91ff22ff2231c5b90d9e) (q (ReplayFast.packedGroup 6 0x34c95d83ab013e1ba40e881811a5e221438c88ad017e22641ed930704262f9a17fc00501321c0c13280d30b560eac248955106ea360c46c81430a82119423384590a3a1b72132c09906ea082a0c1c183227e3e820c1c04500823d2a0bdc627059d02663d480d302f6060c04c417b81321fbc313956529d505de0a183048133034c00d830102ea1ea433e80990ce208aca058265007d026618087a90cfa053400282ff02ee19c404c417799920c1204cc005060205d40bb814d0f52034ca0582ff0cfa0da49fe817b02de0c4481680990652267c70993dd2486215410294490cee00fc78c8e050e6a1fb427a85e1143e3ea416c8e9e8623006c2bc43059f4e3a7486182b316950c0610582ff8f520af606982c6856f184448496768563179c80c4233892a0ad20ddc5cd046616ca01dc5090075069e105916124e20a920b1c3850fc21d5209bc041232609e2094c01d064503966e880d68047121c000c16316d62e9417f816301360af40008bc915ae31143b283e90caa22c4459883d112224dc0118c250d0e57bc50d8c4301ca14d461b40e581362b5c0dd839917be469415892f68047026c56b8765115e21e4622865507d2042404e940109761a8c224844b08de008c595856f0192036c072830d05a20d12011c09b15ae1d9445a88ab188a4bc40118c38800304a4000813705fe058c15e87eb07ee026c0d38bc915ae30dc0848765116222b4448862907322f7c8d2871f050e0d1404982b7184a1a1c487875b1b350adea0084bb16260d6c224848101261dbc19f41a78a6a04da094c1370a6a04dc1bf8629034e26e409441a7856e0af461286870c520dfc17f8ba5057a0adc2b6809b037604dcafc88ad01a61fb43f5809d07ee2f245958c3702120f9c1808723081e1d6c3b7890f034e1c7c6888bdf05a20a6c1a24301860210d44c58250860311b493b8360856f0af417f809b037604dcafc88b111e60adc16dc6a317910ade08584bd087a30dc990839917bd04de04d82ff02da2e9415e877d080e06ec44288b112a222cc49b8c430c1221ac3f59619208e1edc38987150d62194c3288a2d23ca097c13082b6808f011c09b42bf8922156215ec16d18810a4e04e89dc8377092c56b416385fe0dfc5e48cf7060205b404e8305057a058c0dd86a3262a0eb43148cbf061506ee9688753057a0b140ec82ab013604641b58375037638b409993a70a8214bc05c81570881058e18282bd058a0a4c14b81090bb20c440b189c9133616cc15f82eb013605b497182db04261212188c5d9060a0af414b840702da1b6c18892d1057e08cc3fb83752bad0c4618282bd02da1a8c98a8de3061757fc5d24305813a0dac0848dd30f964c2c9cc93a707a90c0604e80b685b7101c77283e705b50bfe60785b11791022667e80371b3d0026004808885cf002430c42a780120a9a170c0091a690b7600484d885ab00242c342cd8012166205bc009016d0636004818c857f00241c6428f80122cb2145c00915a509ae004898484cb002413542638012185211ac009046904d6004813484b7002475c40e580120392128c0091be508fe0048fc8847b0024601423b80122f720dac009036902d600480b484670024557422b80122a3a111c009187d087e0048a88840700244c641dd80121daa0e9c0090d1d06de004823e83570aac0a341a9801207fc73f820113e506467a49091210e33c47cf418f86764d041c38c3883173ca47a68f571cba01641734179961a2bec5c8842082c7266c968412b9f5a0c1c86b412980121982092d50112620d1c37480a4823f1bf438485b2823b00241278cea820b25ac0c5859081671df43cf8ea51d423a541ba8e5d01663a5c8d98105023a0c1c735836d026204fc749411d9d4239742808043085e22fc49288c510ca3a540f98afb1bfa461c6d58e6b1d363a1c1b69159248504167528ea11d2e14048d98043085e22fc49288c510ca0bdc6fe8dab1cd63a1c18884a0816704147508e9506ea39740f9879f1d4a1fbc3e186e9023a2bec18380b31cd5047674a820b1b0612449718e9d11b2050c18383731cd504167508e9506ea39740f9879f1d4a1fbc2d584651d463a743568b3481ff520c74b40f78012149c16a40d9928a249406140d78556051c05640d5824a18d2067c53709d502b60028e7c80070edc2e187910c660fcc45188a722f6218416e800304f102a602092a0814f064c68140a5800a0de2038d40113be01c2050c66926be21f2042c01b0b660bd43b9836281070ff44eb407385be0f44118866a80c3430c2f390a8808f001400482f702560424082816d2bfe0ce44c081b7008e018405b836b05ee57fc0848105046236f2030c0091f19011e17b95ff0212041411880471f4e3ebc7d686ad0b6e4854030838b096101860958e6b1f5a041c08281191f023434073803508163ca2023c0590256011c75283071d2901662e185bd21ad011e17b95ff1302167c11480590106011c03080732045011e023805881070bdc08c80850106516480d4085860e00dc17b8109020a08c408c86ad1a1a077490a90891a2e4052041c9810b3e08a4039c409072a12c202cd0d7060e424a023c1192c2d0026002805908ce342402380731b2e16f439a8009050e100c1ff8c81059e0ecc0ce82be808f016423280471a120b840c884bf010a020c02c8009050e) (ReplayFast.packedGroup 6 0xdc863836920f643042be950f0ac242cc3c5848f218903a617080051f4e058c86390bf08ca427427c80e923da4cca074c00502c642fc8638465213a13e47d38759058a37c419d816d00464754641832501d10cee84e8fa71be200a458b40df88ca037a0b1c163217e0dd47a884f72181058e170816306ea3d440028f3508ca03ba0b1c16306ea3d420b1d0bf03de42740b1833188ca430a0b1c1ef213a00147d3836b20f61b4c1708e9d19fa16f442d952f11d6058c24890c1151642ca170c467038a003c16481ab14d907be99980051f4d058e77d81ef211903be23580df0e9e173484e90bf09f605647d39333055647b493f812d01dd037e0ac800501be172c077c0ef2119037e86390bf08d63a7484e85c50eb200147d386cd09f60504300933301be465c93e82ab055a021c8f6834d24fe41ec0b1816d00620e2c53b41d5a186230c84e8d431d3907460e888830661069e278957924e201a20b3c815014903ae0df80eb0052175429581672cde552c1ba8251007d059e1bb80eb005210cc1b685d5091e14ac332846508ce0dc402b8369037e3884499801b06760dd417082a52a924d9497a81a72afa059c4cf86df12ea32343c78c0482cf07540b38a70867706fc1bc8541132a1d4c37381df06750de60df82510a810b86113823722c20b821bbc0eb08b200a21b6c2c701d70274075822f86ea02da075c41301da0dc424a80eb009e027404d816d05ba11b4aa4836d06ea01a401183251ba202b4129822f00950db62098495013a05b407682dd08da0dc4b3d80eb092614cc4e080ad23ce0d9e6268b4a86c7573c4e94361964e050c1f3818080171b340054043808a10fa020c04300824efa082c3230209019e03390d086b74c3c54d434f85563744741434580820c1ca6640bf91ee02fa142c52b0cde00a421b82850866125409686a7068a035c77f90d11f56407c2de803d0c710d1606b84b4867f130461441d583aa2e9219dd5bb09d6029219cd4010d01016e02d92a316810cae3d48428864f0acc0504317992e129446b88ca86030a244b287b707110b560c39512801b16e4159800c857b10cc65f429f801e3a8a147c5c70d9a23242a2893f129223ac432849f09a909deaff826582f24592131d5c50e7d08ee430858d1005076601b9606831702d41e740e985ee03a20bbc575026f31c4a9d40efa17e3d449c8878520cd02ce7cf90871e9234e4847409981724fda03ec48112fd006600d899480270c941bf899a8007034c00182c704c900263ce879f05aa0a3a001c09906ea360ca3f93752aa20064001800f04ca026438587090e061bf415e85ab0dd2034c00d92bb06d60ecc1c8807d23d21e9c18b8009193657fc8be85f3031659b42a0898f047604ec05981d90026459474b81311d4102ce24886ef02ed01f604c836b28fe4dd400c870300064aec1d9839127fa554400782650e121bf415e85ab0dd2034c00d87bf0fde02cc93f807d01de124402980e10f2a00bc09d8177001e57fc633862d026e098c183812b2722590c1024263a12642341598204826f027c7d78f9f1f3a3e947d68fa7083616dc10287470302181469783db0e26215a077d27f0036078c0ec80132bfe02e4077802f027602d409b812b04c63eac0988fa084c70c1c852830103c904de8488dfb210d02d67948f59060e3d22009c013158101f6007801b27f20a7c03e94510b663844326400384ca034c163809906d64ff41cb89d502ea093c0ce82650e161c0c15e80190b561ba43be81e304c61fbca3f8d83279e02d469b80032486319c69d859f1906459c93080b3064e04dc7948fab1f4a3eb427b854516d630f43048c3a826f04dc195830702563d64b2182768657424c7a482b304ef050413b413780b204dc0c543279f52423c86690b5006e0c1ca42426381320dac9fe89d502ea093c0ce82650e160af42d581e32aa24dd46c18263184e000eaff821b064e3ea484790cd20fa000c82b4327abfe0ce41938f291f3e3e3c1958f9c86733d6484a908320ba0cae27b83b717110c9e2e181371e8e3d240018f3e826f050409b421b9f56432486990592122086c83f42bd803216ac04c83770bb6082a00cc265057a006208ec0ef0239006604c870b00310c5e9b88c2681070f0c041431387864cda008c3c300210c461e19378860b0f0c9e443038786347a17fc3c326f507461e1885281eb0f0c42740bf8786244a054c3c3121d0066aa886bd013216ac0e880bf04ca0aac0f182ff06d600141ba8d8300324e64a28819101ea02a45d240f581ea4292054c77d0602170418180a91ea90c0e280949f1e510c067ac850121a5006604c8375000a07442d58019174a0c04a418ffb0a023cca180c2650b5602640e882ff03c61df437482ab2aa202fc1b583751b060b141618019174a0c04633862d000a1c0432f89291256230c4328273280638ec72d4301800a1c048be8d0f0322062c28080a99f560c0c054401985860b1404c8375000a0dac0e885ab07560bfc05f82650556006c0f18019214a03d405c9451052a28d207ad04f032241dc7d080032141006604c837528fe1c0c1b585ab01a6006401380211c5a03d217fc09906d64ff20e8c0bf013216ac1b5800527fa16d205fc26501321c2438186fd0756006c2489449072a0bfc00295ff05a21504232815b06d64ff458b80990e06))) (q (ReplayFast.packedGroup 6 0x20c199838301e9076e5748aed086631a40f481cb145e12ec26880c901c603c40ed899d03fa0f345ad88450dd222641af80a483b71344063802f133a076c1a08357275e021438680a4835314ac21981a908de125a0d4c52b15d21a9c219820516c22bb46348b7502de25e45bd416f9b6223f4978412b87de1ecc16a40e181fa28040708687098212b435a91d30a3e0842070c6cd0b7e322c8d3868d124202a4475871b09a502fe3d4842518222a645f1827b189500b601683ab16c100b629f8c19017e026c163802d0c02182435f8c16805b06a423280bf01c20aac830802d0a7e306429b8c130e2e14f460781750006306c13186ed129a223c0b78fa11e523ec427d812b0db23ea20d4c0bf01360b1c0708b9700061afc86b832f183505be15691a5021d00b60d58ea3017e14f40d5853f183214dc6098717181e0aac070817520c211941cb8bdb005a0ae414391b70006397413184fb12ae23dc509402d8e2e21bc43688f712aa00b45098263182a132c6a3410f872e2f6a070c0f3017d036e29b8c12817f05d410540ab990608b203ac17500ea036c05585410eb2043a055c0db00ea05d42a081ff284a0eb400d80e108b2036c3a980750922077c0278435017e05bc3d48759015610942bf40e1875a05d407087590036003c0d4846c82df07fca1282c681b7036c079857481b707fca124075803607fc03a81ef01b6087c73f40758a6a01d2087c2330d7d01d607981ff009e0da415a8dbf06e2080416395ff00ea03849b183750036261c0db816f074a0e4c101810f047e0cac0a191ec80eb0dc407981ff06d20ad46df82c72bfe08040ff801b009e03844c381b706e203cc0ba816f1cfe080c03a82571b860ecc0bd814300c10ad6027801b03fe08044db81b701c2261a141c06d08f645e2130c4830935011601c80451cd5097e644858d140909167358e971d42350472e40df8192037a11bc03907c1089e130834283df089c0f741d9808a076210ec62105cd084620c85ea83e30c642d4411b848a046a0f7c2370599075617b836e8383006c10841a180362852000ce910a3600020cfc47f0ab6553c34d86a5104210ec3ba8497093203c4b3d4189813602dc1d941698eda4892066c00500bf03cc02f4047808e04ca026c3e7019a0c32024c04d0091059605c959a82c759ec6fc821080ab013c02a805e82bb520c73541498ad233d209ec6170b45009600d8024822b1fb40e081d2815b02b408a806082571d3c63c40f98ece062c4cc878d1f5e514c85240ef82861e5406b8b4a81d304ac84940df82b207c42c840bf896e00940a48a4a815f25fc25c86d90db60822044cb2702c22b52030c00501d202bc1558061213a5a040f7406180c2431c0748f5121820dac83d908d027e07cc2328fa71ea202bc15590c30b7a1164044831e80c303bc05782ab01d23d447d38cad10ba1ffc42d87fb0b8e430428182e11d3a00d406f84cb1b0a03e485484652186018400694c5088a508ca4a86cb0d921ce4a068687017d03e622c80ef81d23d448608503015e0aac14140e9a18203a4002837506d2431c83d86cf00c2116484e84ff027903a61b88465043a02be07480ab08ca427405790c109fe0dd486340af81561194b4080e8815702ac00282e11d3a430c7d38cfd10c611640ea40ab81de03a400280899ea2430c7d385bd04be0b8479a8e9d2152018c20c803501be132c6c28cfd08fa022442d886310ba09240ae819f0ff6203c3ff87f9095603e405780ab05fd03be1ba90c7037e430c0028fa70b7a0b8406f80e91d3a0da4846907b19fa1b3c430894500c2149c07785af0de103be27887350a8101861708e9d21863e9c67e885d0ffe218c407885b0ff616f401b825f1e6a037c2658d852152018423e84192726508ca4a885909561cdc39c868b0c6218dc18840e9800a03bc1708f3501d23d44077813d00ae037c285814b06ea06fc0bf908d000616bc5b8413d85c20592077c2e11d3a03a47a88465213a00e41ba8371218e3e9c71488c510ca03bc8468d7912164ccc6f88efb20aa47b417b8dad01260bc2093c00301d503be1708e9d213a00e486291bf211903a600282e101d21d647d38465213a4ccc8f681631f4e2c5c6f840e985c23a7407781a1033e037c2658d85218600147d380e902d220cc854806119fa11f416c885b0ff61114a11940d01fa23d447c882701ea04f4093416985c2116462b4165800a315a077c0ef1066059486081f3211903be00280e9918221841708e9d1f4e03a467e833081d338a484e40df800a0b8406f80e9218e144c2788c5701be03a486385170a2603bc7a840e981be0b8407480051f4e05a428a8f51195a119479a4169800a03a485f86cd01be0b842788c5721820b8474e8fa70eb2427401b916f140a0aac8f690c502c70ad48ea40e9800a218c46180df09e20b8474e8fa7006e171c074842f213903a62e382e11d3a00dc430894510c620d442d88eb217e1b3406f84f10a2a3d44a6890c081bf42fc1708e9d02c6431c36680051f4e00dc2e380e91ea2050427e80df10b6218c43088eb106a251430981692c4e159c86040df81d23d440028fa702c6431c1708cad01be3cd2074c2e11d3a00147d380e9218633f407490c302c6431c85f82e11d3a216c43188c30676062484e433b91d642fc0b1800501d20b8479a8e9d1f4e) (q (ReplayFast.packedGroup 6 0x146000852b005217540028def092a123c25d80ef040a10cc06b885508ce11640b88f19020637e419b931500060a8402885652a2d040e63181e702063e947d183171f1d040e0028c630052018417d848f20a6040c232905a82070bec159835308b2414207cc2d129ad039626091d281bf119401440bf830a0c12049c0f32bb101feb158ea280f732e46fe942d1edd01ce18d804a80ab00140b6801b009604b418d82e3027a0c8c8e1935500f6019434c865d11b6189c300846508be00c462c807300aa01fc19a9631036a070c24b94f702a603c41118e910a0e02fa03fc31b0646083c03f849680ab117c02a81bf149255241ad407fa316044400d94f701e215742728acc80e7012c0968d8c80cb012c33a800500960dd4a04804b01261a641b5801b0c2e01943fa832306360dd4171813d0dfe1b643df807305ee01fc0c782bf056e3b2a03fd5bd212101960dd80051fb1016e0ee811e8097016c0328627000a05b4300846b00fe024c09680b319621194067817702024bec8b2804b0062189c0b6810125f6117c2358759000a150417680df03da1fd41d98179033245c206fc62702da040497d801b027a54f43f28b0a819f119409684a0812719c4300809280ff180403f86710127024c257407f8c4e00141d3846b0eb2016c032812d0c2e14f40598ba5072e053c15183ed0659016e30b862700ca016c3008003000a04b4059853d037e0e5c151846508d6012c052801d1d2201fa02dc12d041e001405984650c4e0184235875926ca000c0b683b32a8e033c03a91650746016c538808702ba05f2067c12d041e189c9b287590766551c00280b308be119430f800302da006c3009165013e033c09e8a7b172e2394aee86e900620d2c05240cf86aa02947cd86ff06b501fe07c8ba880f704b42bb406591b61a64002816d0c0204b423280b30d8215dc3f78b9700ca01ec0188ba5177229c413f8bba80cb001409680b3041e15dc0b686990d821fbc2328d1d019e037c960807f00c9037e11880df07ae0bac03240df800a360c13240cf80ea4f02032c12d0036033c032407f8c8601fa067c16d05e2236c05c96110be6189c00d8c67019e07ac2aa96ab17ca037c0b280a511b617cc00d85cd0b661b6424b848d0dfe0e5c25940dfa2b206ec05240cf82da005414c810117664d941d940b38c4e05b417b896b2bfe02cc6718c670d32236c32e8577019e0dac1e480df05e20cd40f59631036e093c08040dfabfe25ac17b80b300360196032813c819f57fc4b582f70166319c671869902da1b048ac8165092e117c24440b3abfe01fe3258a3680cb169c6718c67231608c4685404b81260dac03d862700ca029c0c88f1b00964d9425a84f1031608340f98cd28097064400d862700fe2bfc5738117027a1b6437f82b7009501fea3f8d83019e02cc22f807e819f0dac3138751076632c41c840b380360472053c57b065a46dc3f2824523ea04fc0988d410b823eba049c065135d01ee0328375000a0412032c02900ca1194000852b000a1254780902d2126037c0fa8f57024e2bea032d0d108d23a84030845b2156006c2478065216e0d4c24a8efe80cb1d441558009025a029a014c0010051007629e80ce800f396c2828e788003001c9bf8000800f000433386770036027400e80b7000a001c04d940b0826019424a846d00f604541d98e2d0a820efc22685b280f71db43b48c9b034e39f45b54001813a007405b84e7013a04cc243809d003a02dc0028007000210cc23685330926270403d80d706cd01ee243816d013a10cc003846d0a6659ec8f34001813a001400380b31e32121c003809d003a104c24a846d0926032405b800501d601ec0598119012600041928dd10a95024e0b6859d01a259ec04d864f2cde552c4c9825107ba2de47488b6d15d62dc455c8b69168e1f9c12194fc8003121c0b680eb01a20074003809d0baa11b4636800080f7121c0b68007013a00742ce80e508da02cc05b8005012603ac209849325be01ec8f8834f2af22daa03dc0b700f605e465e8b6a81cb05b407240b3890e05b42ce8007013a063c059846d01cb175424a848f25e6114a059c18f090e027400e80b7000a001c04984b500f647c4072407ba9ae05e48ba401d803a1d4c00d879d0f3e174c333809b0c521c2c11a8540803b174c003809d02da006c002836b06ea064c33f967b01a2058c320813508a21c3c4c982bd0d0a09a42998f9b01ba49dc22b8cdf0042041c03d81e1036e096406b81790165001e2e5809d013605b400d8103016e08ac0ca821d247a47542f8937f000e0624232801d0a820d6c27493a71b86573c2498452832b05b404e8103016e0b7407686f9091e44da081c16d0ea206540d491eb05ba040c69e41a9832a1d440b681a919ee0af20d4c5cb01260dac30d81c1074a0b140ca83750ea2001404e816d003a32fc22884f102f2094a0cac01b02da0a2c37e819482371d3c69e91ea81ab035462940f5896e14ac01485d5040d020e35384330a5608146348b7512f214ac57481a915da072c7688a6b0d4e081400d8b7b0fc61d7404183e516b64d4c1c98b5116aa1a2407d835d0a662dca041cb7b0fc61d745748aed086631a40f481cb03b611bc9788901120a23ec4558883109a22844b081fb023648d40ac86e9014a0d1c8ec8b5b26a60e4c5a88b5507fa) (ReplayFast.packedGroup 6 0x3c403984970036500423f80d50672044c18a876f07c5029e02d846500ca1284026845f092e025c90091eb0e9e320c2e6927f083a17b4235801b1a7a145c58a836b014e082406a40a7818a12344ff81a10cba143204bc0711aa901963a78c83003600240c989f480b7006c3a7861700b600240c9812f0d7219940dd405b80b6169c36d845f08ca013424b806508fe0ce434b831509bd019603289fe80b7185c232804d0b9a38aa026c05b009a046c002806c80b7006c3a7800900b617bc65891ea80b7006c02d8097005e006c3a780090b9a1ba430085ed083a320c24b84a1017601cc23f80d50452487c017801b0e9e0024001877d08d6180437480a7055202b452e9685166d02b6015856524f23154b0c8b74814f424485090d320b20dd41b995e100864ec2039c003091a13140308747164e01cc0c0405b8c2e016a04bc003005e006c3a78009009a125c25080bb012e09d4185409780361d3c004808b800a0c6a039c02b2bb901b60008072809b1bfc00d874f009a00240c98c851a0501361b5870b000a013403991ea809b001422f85130a12145c278846b0be601b4026819080db17cc00285090a2e144c278846b063657fc10d80a70372083201fcf9b0a82330c22a402f800205b422f809d01361d3c2e6836b000a0dd400d8465052600bc8f585ed24fe320c25084970bde162c06e848d1c960ecc12c84c51f3600fa026cf49274201040368d31012e37c421585c11f223ecc0268f8280db587c8bc806d05fa0a0c21585c11f2201367e18fbd117618cc3698226807f14b4aaa93a718fd00be04e837508a20014149846500360dac22f874f0b9a0aac67b82c5074a4c2caaa93a701ba56c401781571f36494c25340298b961ea200fc01f000600a200fc01f17f231041d48c0f152a311455e8849116a20a429f8ad7009a08640e68c39011600041d6803f27362daa045c7eb01924be4043808a809b0ea46078a95003e2fe46228849115e24bc45688990ebe2af40148c41078a0d1c02680ad0dd201d405240ad8e9603cc5d2404d803e2fe462283a9181e2a54424853f116220f4014820b02b22b5c1cc8bdf030a1c94045403f93f628ca014c3a9181e310400f8bf9152a2cac6c988ad113222d442581c911da093400d8029188a373c1a3803f1a2a5a2c0fb8c251872056423f80a50e0a1bec34d93d111aa11243ba403f803e2fe41d48c0f18822a5401488ed1a322cac6c988ad113231149a682d11b9e22bc49781c9049a1cd41d68399075e001452d803f16d62f7c56b8c39031e091c04383491046057ca238e76807f22b48fc88b5105222c444883ad07320ebc5b58bdf15ae0614043830101ca3582014c3a9181e310400f8bf9152a2cac476801b0e0600a45d28d191a2a309401f96950c9e045443b82da807f31043ad816b1a224fac5e440298e0659d200fc3a90052007c622876f0002366a00fcb2b152a303c6208db1115e21e400f8ba50caa26c402680f91871007e5958db1116624dc457892f115a47e445a88dd115620a442583eb0efa0ed43f5824d07ee28a417b80ad29ae30e40c781cb02de1544b45801f10461d7483296290162050406580e110e900a601483a9152a303c6208003188a00fc1f48ba50a561d9445691f9015a03cc0028320807f0ea454a8c0f049a310496b803f184a03f41d48a95181e093462092d700521fac01f885525a6022e1d68b6a807f22b48fc8a95003600fc5d2852b01e602b4550834106421f2c140808a815b0b4416f9223179100fe45691f91162224417b803f05a201c49118449088e112c5e48c3705d20bac73f89a9014a0d1c1a893df17bd00fe55083410f96504c04540298a7e2b5a00fc16f0aa215149a2400180520004001849501590006000867500520014000801f007e119c0bd403f803e0e54000803f00c200a42198437003e0b0c3138933091e001424a85d50036034414b82951c3e063c22c86de81a3522416082ed031e4b7c0ea855e807f19c4000c029000214ac24785d5003e193c1d583ad074a0e5401f967b01a219fcb3787f7057a10cc11e873301de14a42ac80610a2215fc56a81810e8e050c390879a807f000400f83ad075603ac01f40ef888e03d2075c001003e0e941d683ab0052123c2ea837500061bf438585410a56006c0ad806115aa0d84593885502c23d22060d175229d014679482b31ead007e030802908ca007c014849500a219c4056c0eb0415014600f8051000214ac01485d5000a006c24780030cfe59ecaa580eb14f610cc21b8495015a081428880d725fe3c62056c4d10b25007e02880010a5600a42ea80050036125421b848f018203bc19481b310f6090400f802712ee035c05682050d361b6c10340c1800214ac0148005092a19c4075866500a2123c21980c1031e4b7c17781f081830304014867101d61254028800503e20004295800503663c62060c0290ce210cc000852b096a424457f83a707520e4c5f98b0a80a3040c01480050a46125407581f10206051c2918029000214ac24a848f0976199421b843301d61a6420f893300a200141058285066e041c060912b03ae4b7c18e818f0dbd041e2af825b031e0e5c8b382c082070004014848f097608140d580010a5600a424784bb0866014410285d5000a3c64081800306c245d2081c4bb003659ec4d187b10a21)))) (q (q (ReplayFast.packedGroup 6 0x140c02a40cf801e3a52059c703015f00043d440ab9b7601a2011c02302ea06c2036c59700d9029e00084a0810b0014b184027804e021203ec2ad095101be27a828e80db169c03e40558b86234c11d92ea802b000400a404380863d5a025d57f22e500c63ac875318a10066a0080ca802b002400a84650c3e185c0378055009600141cb80a5063605444de8496802b0024232803108be187c30b846b0eb201bc31380610d4e0054002833d0082038429489b5014a2794ae7862d0d2602ac0e98055009601b405987f5022e528cb188a7b164246dc21694830c1a22ec7f08fe9295a3e2a00ac0050c3e01bc00480cf014a0054349801900da0d6434c94b0802b1d64313801508ca0024018845f06b501be23284a100121194018845f0c4a06fc03a804f1962029a021c06f00c1010602181d90081008e01180de8113008c044401f8046007a04bc023012d020e01180828037006c057407d803601f2084c02302c902660118098820f008c09b4103803639fa080c0230ae901e6011807881fb008cacd40f98046060207ac02318e103be01193c481db008c08040e7804615fa06ec023164d034e01188548197008c10240b780462742015c023005502c60118142815b006c14e40ab80361dd204ec02319a1026e011874680e7008c3624069804629ca032c023153101360118a6a808f008c5404029954a008e069804700460e940144047813a08bc0114029882600a40768005013a008c0398287274e555400d8065016e000404d816d0ea611641b5804d24a60e54af4821317d100a62098005013a008c03993a72aaa03740738065016e03f418e802906d6055a014c09d004602dc0328753013602c2011c09b008e032c00283b3015a104c04e93a7004601a406b80f5071603b40144069882603b4065816d1906026c023841308ca008c00283b30002338caff916500d20d44af44069804602749d38047082600a629c95e8804702749d3801b0136011c065800507660c94077838b053200a45f28d0b021a02ac00484652c6226749388069004502ae04d804701960ecc077838b005225bc00d829b013a4e9c68585b317ca494c0008005015a512c0c78f188053026c02380cb076603bc00280ad082603e401480f501da57a2014c38b013a555400d816d001200a405540f98136011c06583b301de0e3c00280ad0826000404e816d0fee121c0bc80f922ea57fc232916481eb02748ba40ef821202749d395550136011c06583b308262bd4076939881d700047d790a501d6434a065c41301da104c056875307320014000809d0196138c13682708197011c05683ed000a02743ac9174808f001404e825923e2032c9d3826b015a011c3f240cb808e02b4002809d1e31011e9bf809d04b2000402380ef0196104c07682ec81df104c07682e48197104c0b680cb01da2eda065c0f501de02748f8841301da38fc3f180ad082603b45d08b8b0d0e1d7c04e91f116fe0ff429d853317722eac30480ca81df104c0768bba815b104c0768107082603b4b1f8aed015a02749d380ef092210cc3a08b6b19464242077c41301da58fc002914e815b2dec20980ed0136040cad2877d01de12d4278965d02da2ddc3f184130192000404e800515fe006c0858b4b0caa10cc5b080ad16ca0c3c1688687127a3a540f29178821700040b6819f087231a2081c487020d03be000809d0206096424380ee8207104c076816d16ee104c064810305a2026cad2877d15fe02b63be8b61169602b4400840c8207104c0768103020f027412c800101dd040e20980c9013656945b08aed07d6103445a884b185e07f45ad81cb29ae2dd207ec09d08d903e66338645184d03d6085809d23bd03be0238b4a809b144c2ec821519860132075c00101d6436c71488c1128a17240028425212a19ecb1381f302621b1c86689070276150c27685331d9103ae71488c5106e4ccc15585c91be20014000836b0012062c07481e501d60c1c6c0813081d741d474a813f001e067469540e58b124422070c0310a81037e03a8136817f0fec05f40d59f5a3e047d78fa10d5a38ca068c477192d0046282801081971c5c18940c580021afa05dc3fd03a1001e00380bb055a06ac74b40bb800e0ab414381ab2506065a003c1ab000e0a1c9088fb10356001c143850523e9001e0038e6e80e701cc16740b18a1238b2056cb4b0caa2dea053c17f2b7605142a040a38b6e460c2cd405780ae143c6c695ba813f170c13c4097836205da039c09d00cb002405b405b8496061452b8124807f076413c402f88be01c200ac94b076500262e6874f0036002422f846508d600bc699805b0dfa1bfc032837507560054724803e802b00241d283ab06ea01942e6801b0c4e117c017805b0dfa1b6c36b85a72802186c235846501be1d3c00a807300e2558c13b4073962a04a412e831a802b1bfc37e8d330036005401f40658596002202dc07d014501361528540805f01340048627005e1d3c374860100c21d1c1d58181013e5772026c3a5001101060208f2a8013016c36c874f0a1217347cd845f08ca013400d800912fe0ce423f8362801317343a7805b1f3600bc00d800908ca01343748601094202e44d785ed1906125c9ba807280b7117c232804d005e1d3c2e686e90c02016c8f585ed083a320c2f78065092e12840628097014e) (q (ReplayFast.packedGroup 6 0x4b34404398a206ba01ecfab03063ca47d08e6b1f5a3e8c28095a7086100ce0048024806357fc084896a804b001400dc03300c2000400b801b1f423eb43568045243622f43ff80250522346c2c185e50bc600c4374810a80631f846838001002e1cec4a680a90f063e7a012c02500660184000801700363e847358fad0d5a08dc7c085fd008a486c45d8139055609c49018dd106f608e46608fa90a4e48147d5825f1f6200c428480f703861502019c01b0002005c01a8041006600f418380c0807b000400b80610d5a1c0413c886310ba230c3ff921b07be44242c48b988067006c01a80410002005c851921b118a21940359092804b11b400dc025003603241ba80010209006e22c8061004a00cc00d8ed91f5a3e8c248803d1f4a1294068401b80c200941ba8001002e006c35680431e02124403390b9068a424a00dc459004a00cc000801b1e023bdc4b584728037000400b85c308b20184012803306ea124400d8f4f1eae3d3402884a508ea246ca4a401b80c2009421b85d908b20dd4248801b0866032c3a980330dd2000400b80551f36015c27b90b5068a423a02bcf1921a242ac8488307035901560018089013601941d583a70056031405082b32bb900ce1ba8001002e018403f8e6b1cba00cc72784911d423a6c1a28e9480670004064830900ad00960008017004600947358ea700b20152012c001044a008c030843308b2005c01280351db23eb47d18121006600f49278f19012245d2012c225004601840128ed91e023bdc0b8803d18d5009603080251e523eb47d8803d0196140c7d5402580c2005c193802480ab39747508e6b00aa393a00cc07100c1005600a80188113005404440d3802a355a065c0151881007e00a801e818b00545bb40b1802a2eda03cc01500f1028e00a85248143005407c409f802a039a04dc01501b9025e00a841c810300540694073802a032a038c015016101be00a8c8280db0054ad94065802a026a031c015182d014e00a8bd0804f1e647d14025800a3eb40118f0121b2000400b80591eae0154868402380021094136849100c2001402980250866008c01380732bfe2eea013c0151b061bbc0734025802a0004002831b084a09b4248806100a6116421a80e7004a01b4a0080c7004d00f600080398d5a005a01bc005002a117c01b84650002018400b803d05ee00243d4842501ce128c01a8e6b1f423e8c01c94032436018c2c491b0807b04042504037802a018422f800108ca002401e8037012e000c01a8fab084a3ec47d0806f09fe57fc620806500e20cfa01bc2f700c2117c0008465001200dc037c0171cd63ec47d08fa3021600e490d8063233e22ec45f85890ff62494221858509821ea47d584ff00c900f60008465094100de17b82f3002e170c17b803d037a003c155827310ba1ffc23080612906426470a846b214500d6000803700de016401e8491006901be037826f08ce06ac245814d0002005c0cd830901be01bc13784670356000400b80610142066a037c26f08ce06ac245814d000200dc00b810d229e018406f878d0d5a283201bc375006e122c23890d9204a119cb1690a6806f00041ba913b002e0164753810d006e09e4431885f118624940918491217a10948c3405980de0164037801701020dd41798ea708ca4364193806081030dd4782406f84de25aa02cc061002e16fc2ca827910ba1ffc42f8925007a119413780590d5a260c5cc8f1901c9016601e8061002e16fc2ca827910c620742328ea321a23c0479381f52125015e00a8323176d00d624e803d08ca09bc00b8061021a00d47508f1921a216ec85b4035802a005c3c58061007a119401a826f0b7e1ba402c807f18822edc37981bf00ad016601b8279290a217485c87ff05661ab4051404f860e421a01ec017007a428474b80350942421c8e08861128a232484f8023029606fc0e7403d84de00f4027896b1be1013e01e826f09fe099ca41403d802e16fc01e84ff009e09bc022827910c6230c4ae8ea0809f005c1839090807b04346f8403584de13c428a850b006a00f4022804f1b5e0402027c26f002e16fc2178df111820c24133894504fa3bf201ec26f002e16fc74b90a1213e00dc3c586cd0dea2524432809f021a3d9201ac50b0a2a13c400b85bf037a003c15593332142427c3c586cd0ac21bd401e89491dea219408082f704e5005e0278faf002e3a9401a81bd001e0aac23380c4809f0dc401a4017800a01640409645002e42bc22c80ea802f013c7d7805921ae005c169404f80b20204b228faf006a013c07585150922434c85d81bf06ea01d408695bb21b64334037909481d703147d74059806a01641b88faf08ca429401c80eb09e210ac46288651bfa043603a804f06e20bdc03995fe80b31194852803901d613c421588c510ca016478140eb800a119485280390012436c2e2842d118a21947d780eb1e061bac84a40eb9f5e00d4412802280b3001400490951f5e1bac86d4035806a016486b80091eb200140aa80ea80b300d485280051f5e0434b218c6e806b00140868faf08ca591402c90d71eb23a9401a890310b6218c42e80610ff6203c3ff8c8708b242ba086c1c508ce003c1648faf0556031663790a4802b0054062410b9f5e3e7c3c68fb081c317a4158402d959e00b458d40df85560b2432340558f16) (ReplayFast.packedGroup 6 0xda4000826f06d60cf4008803f10c6230c020801b0096117c0308031236e3a5c84c802d202d006e01c8001002e009c1b4826f06d60cf4008803f10c2229c00684f114863a440b3801b18ea51ac1da803b080e0e9c1f880030f1a314201dc6e5003a006c00183b3031a035c2fb8cae80370e5c1c5801a801b0044013826f1be22c7c02183df1e96428c006819d000500e6000836b06d20aacabc8011005d00de0138ec3055a410201ac0271db500ce00180110a7a007412a4031a436005a017d33304de005c85383a11331009684c949d202d006e06b8003805e000c0668aec801f4d4c007400380062dec026801116962aec04e801b018a0184039808316d60584018800f006603ec0124033838e072c0e48b7516b611fc3bc83d5275e031c56e87bb25ba13441eb84e113ca02f4910843501e2029a018d353257e2d6c1688148804b000c0f180c500c2020c25a8b6b016e2aec04e801b07fa00c416b8845004a2802018c0c50d12004404e83e516b60e4c0188b5516ea0614181875d017624149ca403181f60314344809d29ae0b4405d8025830a0e4c5aa401b9576006c0088003018a00945bd8b4b15da55bc0188b6a804b000400d801100060314012804d169608842b588ad23f200ca012c011169601840498b6b01e601cc0018b7b018a006c55d824b25ae22bc49788b5115622c441e8001006a134424d84650092009201ac0c508de11fc5ba875d1d8e158c2a9854d042e4e32019c08b05a20b7c911800e805f00445a54003800602cc0178abb07662bb400d8011000203145a5876512f222c445a8b6b107a212c0b09323042e00cc64a8f870f520dd47a4403380222d2c00280011946196c0fc402f9576027400081692cd20ea41c980a316f22bb40268b7516d62d540e58161226a160405f82870dd203ec6328d29001f003c0178bc4801f003c5a883ab158e00cc0298bd30eca22c44a88891107a003c5a8805b072a2f0a019c00f075a2d42017c00f074a2d42007c2ab00660e9c05580350066003c0348249074e2b1a007c033075200cc02980690002022c00b8b5117a618244158bc7074e003c14f8e9508ca0024037802f1d4e0bd43c68a1117a900d60088b7e806700cc01a853b179100d60088b7f019a006c02987eb160a00d456380ab13ed00d629f80338036014c3f5800100222d440348bd3049a182467688b110d62544b4c8061179a14dc00780ab199e01fc15d8005050e1194a4191b68063020c030402d80fa0312015c037003f009c012401b80360284030401b808e006c5b0801f010e14fc567401f80222e5c00d80b3183600b4015804716c200d400f85690a7e2b3c0b0803117b606140d1860f10722fbc8fc888f06024ee45e240318166306c01981610ad200ac0188839107623c447d884702564a2460a89ed17dd00ce29a8c12805b00b458d8011172e001403a837500f100b6019801b005a06740238b61010e00ec6098039112a003c1cc80052b3e396c3ac82af1cc500ee29a801a806700445cb8033163500e6023802d04922d84043884125ed00d629d801a80670564a04401b80c2018c00d819d005a30645b08609014200d4b498c130e2e411c05084bb08de5a4c60992e5182a1a8c0088b9712ae2534455803325e2303c4bc8c1a806b2f14344804700362d8460c8609006a2594440895100da5a6406d403596c22f1400d8289021d006e0238b6100222b3c043800f000a006c735846501fd00ce26688f111f614842a7843d08de12da018c18702c20692017c0e304c100a600880390161009e0e2800f00c2004416482c303560004230846708d6005c01380df0d5a385448f891b10ca2494014858503060dd401a810a80531c04008915b01a9008e23284670049004600080230076003c1558017012a0bdc00295ff007a02640148655002200bc004863d01d20114230818300c2038406a8d1b009d00be01e80052bfe02e40814029807a0014aff80b900760bdc011800f013202540818005004600ec00782ab002e00a41838467229d00a601e8005004600ec00782ab002e00a4248845d08d23e940308fa3011e03a2014c023000a00ec00782ab0022060c004863d00a1008e019801180c20bdc01e80052bfe008c0088099007600c404f802f0049004601e82f700460014aff8099017203f4076805500ca02d42788057002e042c3c68e95210e0304999832d002207ac83a4023884a00ec0188ae1007600c4014805500ca00f401180050306078c278801700b23e847d585730861019601e82f70201015601e806500460152032c10d0079015600b803b0062015406586551889016600b803b060e421c99982ab010e033a02bc017000a425c1838fb080ab001405a801714860c1c95c405181aa0182022c467006500ee002803b038a006a01dc465007600140048061000257fc17b802f0a6e14f40408ed7014900ee0ba8001000a0bdc4b580ef2bfd00de23580368063001401d800100060bdc018403b800200ec01ec00512d500ee002800305ee03d40768001007602b424b403b815e000c17b8045020e03d4000801700a20adc00494d30076147401e83070da90146057800305ee01140838001002e032c32980b500a200241b580c104720f7c0b98f1880a3000417b8003008a041c05a807700a203040f980031655014600480ae808b))) (q (ReplayFast.packedGroup 4 0x84011801b001a1bda001c01f08ca064c0048005067a0bdc22f808b003a000c1d980852a32001c8f68339010225e4581401d814a067400e8019004258bc011400d801a042a013c325009500960068fac804700347d04021801a3ca200dc00d1f6100660068fa8800f00340038d48802b00347cf4013874a0e9c001400d8056003400f800901490036011801b00020044137801308be50040068b3d0031003600a8013001a0aac3ac8097004e0da4008836b04de000419e803f10c6230ca3583651d22008471481eb236d0056009800d0036117ca00836b00220e2c01a4013804e0034008826f157d003600d800d0026117c00a401386d6000400d800d058a0da422f832504de009c0208011067a09cc42d886710c6230c0188024801b004c001819d0022006c013826f0056010403d8863101e00041cb836b038600b40458b3d001a0cd4a3582a700ba14f40468e5f16d500b61b5802b00650036009800306d6009c1cb8001002200ac03d885b10ce006c192826f167a51ac016836b00560032009c01b004e09bc167800106d60a5c2ef802f06b2483400982eb08464d72017c01b04de009c1b5836900023cec008946b1d2200ba01ac001004e09bca4180350bf6018401b878d0f52027a00ac01500c100b679c8d21051a397a00dc039004e) (q (ReplayFast.packedGroup 2 0x7c23280050056010400180130012002c0038193067a46dc21788bf124a23044a282f7002e006c0618014801700240528005074a009c069800f2329000e00f846b0056001402f8003003e064c04586230c360b2c0048465072a02946b180210046006c006800b0031000e00f800908ca064c00280030e6a) (ReplayFast.packedGroup 1 0x30002005c0028011005600840308029004a119400480230306006c90d8505118222fc06c80148007007c0038003074e0be2003c0030752)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38596 : (runProg 6 (evenMask 217) (s38596,get4 s38596 0) p38596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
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
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h48 h88 h90 h92 h94 h100 h102 h104 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,Z7291,(R u1 Z3 1)⟩,⟨Z708,Z4496,Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5702 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,Z6596,Z2647,Z2647⟩⟩,⟨⟨Z141,Z3539,(R (R Z7498 u24 24) u88 88),Z141⟩,⟨(R u90 Z907 90),(R (R Z4855 u48 48) u112 112),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1900 102),(R (R Z5974 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2806,(R Z6772 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),Z3738,(R (R Z7712 u94 94) u104 104),(R u15 Z318 15)⟩,⟨Z1085,Z5087,Z1085,Z1085⟩,⟨Z2154,Z6172,Z2154,Z2154⟩,⟨Z3002,(R (R Z6956 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z512,Z3986,Z512,Z512⟩,⟨Z1357,Z5345,Z1357,Z1357⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6371 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3184,(R (R Z7174 u24 24) u88 88),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3392,(R (R Z7317 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z739 15),Z4632,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5817,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2687 100),(R (R Z6640 u104 104) u110 110),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z188,Z3596,(R (R (R Z7527 u24 24) u88 88) u110 110),Z188⟩,⟨Z964,Z4896,Z964,Z964⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6004 u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u127 Z2850 127),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z366,Z3810,(R Z7755 u110 110),Z366⟩,⟨(R Z1127 u94 94),Z5147,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2210 u44 44),Z6212,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z7018 u104 104) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z576,Z4118,Z576,Z576⟩,⟨(R u92 Z1429 92),(R (R Z5393 u48 48) u112 112),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2531 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3224 u110 110),(R (R Z7205 u24 24) u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,Z7360,(R u1 Z43 1)⟩,⟨Z758,(R (R Z4714 u48 48) u112 112),Z758,Z758⟩,⟨(R Z1787 u36 36),(R (R Z5847 u48 48) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),Z6702,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),(R u65 Z237 65)⟩,⟨Z1000,(R (R Z4948 u48 48) u112 112),Z1000,Z1000⟩,⟨Z2040,Z6067,Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u104 104),Z6845,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3843,(R (R Z7827 u104 104) u110 110),(R u1 Z415 1)⟩,⟨(R Z1179 u88 88),Z5196,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u108 Z2291 108) u112 112),Z6272,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R (R Z3097 u28 28) u44 44),Z7072,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u92 Z608 92),Z4202,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1464,Z5417,Z1464,Z1464⟩,⟨(R u49 Z2547 49),(R Z6512 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3249 127),(R (R Z7241 u94 94) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R Z7412 u94 94),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4766,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5872,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2779 u38 38),Z6742,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3689,(R Z7590 u104 104),(R u102 Z282 102)⟩,⟨Z1052,(R (R Z5053 u48 48) u112 112),Z1052,Z1052⟩,⟨Z2122,(R (R Z6116 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u113 Z2955 113),Z6914,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,⟨Z1277,(R (R Z5264 u48 48) u112 112),Z1277,Z1277⟩,⟨Z2347,Z6342,Z2347,Z2347⟩,⟨(R u63 Z3137 63),(R Z7100 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z669,Z4302,Z669,Z669⟩,⟨Z1508,Z5635,Z1508,Z1508⟩,⟨Z2594,(R Z6555 u110 110),Z2594,Z2594⟩,⟨(R u63 Z3265 63),Z7263,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R Z7296 u94 94),(R u1 Z7 1)⟩,⟨(R (R Z721 u94 94) u110 110),Z4506,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5707,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2665,Z6608,Z2665,Z2665⟩⟩,⟨⟨(R Z163 u36 36),Z3559,(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z163 u36 36)⟩,⟨Z922,Z4876,Z922,Z922⟩,⟨(R u102 Z1907 102),(R Z5986 u94 94),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2815 63),Z6780,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3746,(R Z7722 u94 94),(R u79 Z334 79)⟩,⟨Z1095,Z5120,Z1095,Z1095⟩,⟨(R u108 Z2165 108),(R (R Z6178 u24 24) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u90 Z3009 90),(R Z6967 u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4034 u48 48) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1366 u28 28),Z5356,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2514 49),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3189,(R Z7184 u110 110),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,(R Z7343 u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z744 79),(R (R Z4657 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5822,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2693 100),(R Z6650 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3604,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z200 1)⟩,⟨Z969,Z4903,Z969,Z969⟩,⟨Z1989,Z6019,Z1989,Z1989⟩,⟨Z2860,Z6808,Z2860,Z2860⟩⟩,⟨⟨(R Z378 u24 24),Z3816,(R Z7764 u110 110),(R Z378 u24 24)⟩,⟨Z1142,Z5173,Z1142,Z1142⟩,⟨(R u108 Z2218 108),Z6227,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3056 127),(R (R Z7039 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4142,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5402,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2535 113),Z6416,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R Z7209 u24 24) u88 88),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,(R Z7392 u110 110),(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z4722,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1797 100),Z5851,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2744 113),Z6714,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3644,(R (R (R Z7553 u24 24) u88 88) u110 110),Z247⟩,⟨(R u92 Z1010 92),Z4991,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),(R Z6076 u104 104),(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u49 Z2914 49),(R Z6870 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,Z7841,(R u65 Z440 65)⟩,⟨Z1248,Z5202,Z1248,Z1248⟩,⟨Z2303,Z6288,Z2303,Z2303⟩,⟨(R u108 (R u92 Z3107 92) 108),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4238 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1490,(R (R Z5490 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2551 49),(R Z6526 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3253 127),(R Z7246 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R Z7442 u94 94),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4777,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1860 100),(R Z5939 u110 110),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2788,Z6749,Z2788,Z2788⟩⟩,⟨⟨Z287,Z3694,Z7621,Z287⟩,⟨Z1063,Z5062,Z1063,Z1063⟩,⟨Z2131,Z6136,Z2131,Z2131⟩,⟨Z2965,(R Z6921 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z484 u26 26),Z3879,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5293,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2367,(R (R Z6352 u24 24) u88 88),Z2367,Z2367⟩,⟨(R u127 Z3151 127),(R Z7126 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z678,Z4310,Z678,Z678⟩,⟨Z1515,(R (R Z5647 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u49 Z2598 49),Z6564,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3271 63),Z7270,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3359,Z7304,(R u1 Z14 1)⟩,⟨(R u15 Z727 15),Z4526,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5737,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R Z2672 u36 36),Z6622,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z167 u36 36),Z3575,(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R Z167 u36 36)⟩,⟨Z943,Z4880,Z943,Z943⟩,⟨(R u102 Z1957 102),Z5994,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2829,Z6790,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z343 79),Z3771,(R Z7737 u110 110),(R u79 Z343 79)⟩,⟨Z1108,(R (R Z5134 u48 48) u112 112),Z1108,Z1108⟩,⟨Z2172,(R Z6191 u94 94),Z2172,Z2172⟩,⟨Z3018,(R Z6989 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4050,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,Z5362,Z1393,Z1393⟩,⟨(R u49 Z2520 49),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3197,(R Z7191 u94 94),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3415,(R Z7347 u94 94),Z35⟩,⟨(R u79 Z748 79),(R (R Z4678 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),(R (R Z5832 u48 48) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2706 49),Z6663,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3616,(R (R Z7538 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z980,(R (R Z4917 u48 48) u112 112),Z980,Z980⟩,⟨Z2016,Z6028,Z2016,Z2016⟩,⟨(R Z2881 u24 24),(R (R Z6832 u94 94) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z401 u104 104),Z3826,Z7768,(R Z401 u104 104)⟩,⟨(R Z1153 u24 24),(R (R Z5179 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R (R Z6240 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z7049 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4172,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u92 Z1439 92),(R (R Z5408 u48 48) u112 112),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u113 Z2539 113),Z6448,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3235 63),(R (R Z7214 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3462,(R (R Z7402 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u79 Z786 79),Z4751,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1801 100),(R (R Z5858 u48 48) u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2757,(R Z6720 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R Z269 u38 38),Z3651,(R (R (R Z7561 u24 24) u88 88) u110 110),(R Z269 u38 38)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨Z2104,Z6094,Z2104,Z2104⟩,⟨(R u49 Z2930 49),Z6884,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1262 90),(R (R Z5218 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2318,(R (R Z6296 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u92 Z3112 92),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z646 79),Z4250,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1494 u94 94),(R (R Z5503 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2571 113),Z6534,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3257 127),(R Z7250 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R Z7461 u104 104),(R u65 Z117 65)⟩,⟨(R Z885 u26 26),(R (R Z4795 u48 48) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1885,Z5955,Z1885,Z1885⟩,⟨(R u102 Z2793 102),Z6755,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3716,(R (R Z7690 u94 94) u104 104),(R u102 Z292 102)⟩,⟨Z1072,Z5072,Z1072,Z1072⟩,⟨Z2136,Z6148,Z2136,Z2136⟩,⟨(R Z2987 u26 26),(R (R Z6946 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z492,Z3883,Z492,Z492⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5297,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R Z2373 u38 38),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3162 127),Z7135,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4422,Z689,Z689⟩,⟨(R Z1522 u26 26),Z5660,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2623 113),(R Z6574 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3294 127),(R Z7275 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R (R Z7311 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),(R (R Z4540 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5748 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),(R Z6630 u104 104),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3589,(R (R Z7522 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z960,Z4888,Z960,Z960⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5999,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u127 Z2841 127),(R (R Z6797 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z3794,Z7747,Z353⟩,⟨(R (R Z1123 u88 88) u94 94),Z5141,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2182,Z6199,Z2182,Z2182⟩,⟨(R u63 Z3025 63),Z6998,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4078,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5370,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2527 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3201,(R Z7198 u110 110),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3432,(R Z7352 u94 94),(R u1 Z39 1)⟩,⟨(R u79 Z753 79),(R (R Z4696 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1755 102),(R (R Z5843 u48 48) u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2718 49),(R Z6691 u110 110),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R (R Z7543 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R (R Z995 u24 24) u28 28),Z4930,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z2025 u104 104),(R (R Z6047 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2896,(R Z6838 u94 94),Z2896,Z2896⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3830,(R Z7793 u110 110),(R (R Z405 u88 88) u104 104)⟩,⟨Z1171,(R (R Z5189 u48 48) u112 112),Z1171,Z1171⟩,⟨(R u108 Z2278 108),Z6260,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3082,Z7058,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z604 108),Z4182,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1453,(R (R Z5413 u48 48) u112 112),Z1453,Z1453⟩,⟨(R u49 Z2543 49),(R Z6500 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3242 63),(R Z7220 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u65 Z71 65)⟩,⟨(R u79 Z792 79),Z4761,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5865 u48 48) u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2775,Z6728,Z2775,Z2775⟩⟩,⟨⟨(R Z273 u38 38),Z3668,(R (R Z7565 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1037,Z5039,Z1037,Z1037⟩,⟨Z2115,Z6104,Z2115,Z2115⟩,⟨(R u113 Z2946 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨(R u90 Z1268 90),Z5251,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2342 u110 110),Z6314,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u108 (R u92 Z3117 92) 108),(R (R Z7093 u24 24) u88 88),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4290,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,Z5595,Z1499,Z1499⟩,⟨(R u113 Z2575 113),Z6540,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),Z7255,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,(R (R Z7493 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R Z889 u26 26),Z4838,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1894 u38 38),Z5963,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2797,Z6763,Z2797,Z2797⟩⟩,⟨⟨(R u15 Z302 15),Z3724,(R Z7695 u94 94),(R u15 Z302 15)⟩,⟨Z1081,Z5082,Z1081,Z1081⟩,⟨Z2144,Z6162,Z2144,Z2144⟩,⟨Z2992,(R (R Z6951 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z503,(R (R Z3958 u48 48) u112 112),Z503,Z503⟩,⟨(R (R u90 Z1339 90) u94 94),(R (R Z5308 u48 48) u112 112),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6366 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),Z7160,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,(R (R Z4456 u48 48) u112 112),Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5689 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6588 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,(R Z7287 u110 110),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,Z7292,(R u1 Z4 1)⟩,⟨(R Z718 u94 94),(R (R Z4498 u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5703 u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,Z6600,Z2652,Z2652⟩⟩,⟨⟨Z146,Z3540,(R (R Z7499 u24 24) u88 88),Z146⟩,⟨(R u90 Z908 90),Z4856,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1901 102),(R (R Z5975 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2808 63),(R Z6775 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R (R (R Z7714 u94 94) u104 104) u110 110),(R u15 Z320 15)⟩,⟨Z1086,Z5095,Z1086,Z1086⟩,⟨Z2155,Z6175,Z2155,Z2155⟩,⟨(R u90 Z3004 90),(R (R Z6957 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z513 15),Z3998,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1361,Z5346,Z1361,Z1361⟩,⟨(R u49 Z2509 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3186,(R Z7177 u94 94),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3393,(R (R Z7318 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z741 15),(R (R Z4634 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5818,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2689 100),(R Z6643 u104 104),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z194,Z3598,(R (R Z7528 u24 24) u88 88),Z194⟩,⟨Z965,(R (R Z4899 u48 48) u112 112),Z965,Z965⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z6803 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z371,Z3811,Z7756,Z371⟩,⟨(R (R Z1128 u88 88) u94 94),Z5165,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R Z2212 u44 44),(R Z6219 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),(R Z7019 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z586 u28 28),Z4122,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u92 Z1430 92),Z5398,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u113 Z2532 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3225 u94 94),(R (R Z7206 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3439,Z7361,(R u1 Z44 1)⟩,⟨(R u15 Z759 15),(R (R Z4716 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),(R (R Z5848 u48 48) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),Z6703,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3639,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z238 65)⟩,⟨(R u92 Z1004 92),Z4949,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),Z6070,(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6846,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3845,(R (R Z7829 u104 104) u110 110),(R u1 Z426 1)⟩,⟨(R Z1180 u88 88),Z5197,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R Z6280 u110 110),Z2295,Z2295⟩,⟨(R u108 Z3100 108),(R Z7075 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4206,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨Z1465,(R (R Z5439 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u49 Z2548 49),(R (R Z6519 u94 94) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3250 127),(R Z7242 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R Z7434 u94 94),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4767,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1854 100),Z5882,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2781,Z6745,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z283 102),Z3690,(R Z7593 u110 110),(R u102 Z283 102)⟩,⟨Z1053,Z5056,Z1053,Z1053⟩,⟨Z2125,Z6120,Z2125,Z2125⟩,⟨(R u113 Z2956 113),Z6916,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3874,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1280,Z5267,Z1280,Z1280⟩,⟨Z2354,Z6343,Z2354,Z2354⟩,⟨(R u63 Z3139 63),(R Z7118 u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z671,Z4306,Z671,Z671⟩,⟨Z1509,Z5637,Z1509,Z1509⟩,⟨(R u49 Z2595 49),(R Z6556 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3266 63),(R Z7265 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z7297,(R u1 Z8 1)⟩,⟨(R (R Z722 u94 94) u110 110),Z4510,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5728 u48 48) u112 112),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R Z2668 u36 36),(R Z6615 u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z164 u36 36),Z3560,(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z164 u36 36)⟩,⟨Z935,Z4877,Z935,Z935⟩,⟨Z1911,(R Z5988 u94 94),Z1911,Z1911⟩,⟨(R u63 Z2820 63),Z6783,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,(R (R Z7729 u94 94) u110 110),(R u79 Z335 79)⟩,⟨Z1096,Z5125,Z1096,Z1096⟩,⟨(R u108 Z2166 108),(R (R Z6179 u24 24) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z3010 90),Z6968,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4036 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u92 Z1369 92),(R (R Z5359 u48 48) u112 112),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2515 49),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3194,Z7186,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,(R Z7344 u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z745 79),(R (R Z4658 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5824 u48 48) u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2695,(R Z6652 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z201 1),Z3613,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u1 Z201 1)⟩,⟨Z970,Z4905,Z970,Z970⟩,⟨Z2001,Z6022,Z2001,Z2001⟩,⟨Z2870,(R Z6814 u110 110),Z2870,Z2870⟩⟩,⟨⟨Z380,Z3817,(R Z7765 u110 110),Z380⟩,⟨Z1148,(R (R Z5174 u48 48) u112 112),Z1148,Z1148⟩,⟨(R u108 Z2219 108),Z6228,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3057 127),Z7043,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4146,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z5404 u48 48) u112 112),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u113 Z2536 113),(R Z6422 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R (R Z3229 u94 94) u110 110),(R (R (R Z7211 u24 24) u88 88) u110 110),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R (R Z7398 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u15 Z764 15),Z4730,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1798 100),Z5852,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),Z6715,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3645,(R (R Z7554 u24 24) u88 88),Z258⟩,⟨(R u92 Z1011 92),(R (R Z4998 u48 48) u112 112),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2083,(R Z6087 u110 110),Z2083,Z2083⟩,⟨(R u49 Z2917 49),Z6873,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R Z7849 u110 110),(R u65 Z441 65)⟩,⟨(R Z1257 u26 26),(R (R Z5204 u48 48) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2312,Z6292,Z2312,Z2312⟩,⟨(R u108 Z3109 108),(R (R Z7085 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4240 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1491,Z5493,Z1491,Z1491⟩,⟨(R u113 Z2568 113),(R Z6527 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),(R Z7247 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3510,(R Z7446 u104 104),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4780 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5943,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u102 Z2789 102),(R (R Z6750 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3697,(R Z7627 u110 110),(R u102 Z288 102)⟩,⟨Z1064,Z5066,Z1064,Z1064⟩,⟨Z2133,Z6140,Z2133,Z2133⟩,⟨Z2976,Z6929,Z2976,Z2976⟩⟩,⟨⟨(R Z485 u26 26),Z3880,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5294 u48 48) u112 112),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R (R Z6357 u24 24) u88 88) u94 94),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3152 127),(R Z7127 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z684,Z4311,Z684,Z684⟩,⟨Z1516,Z5651,Z1516,Z1516⟩,⟨(R u49 Z2610 49),Z6568,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3273 63),Z7271,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3363,(R (R Z7307 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z728 15),Z4530,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5739 u48 48) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2673 u36 36),Z6623,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u100 Z174 100),Z3577,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u100 Z174 100)⟩,⟨Z948,Z4884,Z948,Z948⟩,⟨(R u102 Z1960 102),Z5995,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2834 127),(R (R Z6793 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3773,Z7740,(R u79 Z344 79)⟩,⟨Z1109,Z5135,Z1109,Z1109⟩,⟨(R u108 Z2176 108),(R Z6192 u94 94),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3019 63),(R Z6990 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4058,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5366,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2524 49),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3198,Z7192,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,(R (R Z7349 u94 94) u110 110),(R u1 Z36 1)⟩,⟨(R u79 Z749 79),(R (R Z4680 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R (R Z5833 u48 48) u112 112),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u49 Z2707 49),Z6667,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z218,Z3617,(R (R (R Z7539 u24 24) u88 88) u104 104),Z218⟩,⟨Z986,Z4919,Z986,Z986⟩,⟨Z2019,Z6040,Z2019,Z2019⟩,⟨(R Z2883 u24 24),(R Z6833 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3827,(R Z7781 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1154 u24 24),(R (R Z5183 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6244,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3068,Z7051,Z3068,Z3068⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4174 u48 48) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1445 92),Z5409,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2540 113),(R Z6495 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3237 63),(R Z7216 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R (R Z7403 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z787 79),Z4753,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1808,(R (R Z5859 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2766,Z6721,Z2766,Z2766⟩⟩,⟨⟨(R Z270 u38 38),Z3661,(R (R (R Z7562 u24 24) u88 88) u110 110),(R Z270 u38 38)⟩,⟨Z1025,Z5011,Z1025,Z1025⟩,⟨Z2107,Z6095,Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1264 90),Z5240,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2319,(R Z6307 u94 94),Z2319,Z2319⟩,⟨(R u108 (R u92 Z3113 92) 108),(R (R Z7089 u24 24) u88 88),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4262,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1495 u94 94),(R (R Z5504 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2572 113),Z6535,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3258 127),Z7251,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,(R Z7471 u104 104),(R u65 Z118 65)⟩,⟨(R Z886 u26 26),(R (R Z4809 u48 48) u112 112),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1887,Z5956,Z1887,Z1887⟩,⟨Z2794,Z6756,Z2794,Z2794⟩⟩,⟨⟨(R u102 Z293 102),Z3719,(R Z7691 u94 94),(R u102 Z293 102)⟩,⟨Z1074,Z5076,Z1074,Z1074⟩,⟨Z2141,(R Z6155 u110 110),Z2141,Z2141⟩,⟨(R Z2989 u26 26),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),Z3884,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R (R Z5299 u48 48) u112 112),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R (R Z2374 u38 38) u48 48),(R (R Z6362 u24 24) u88 88),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 Z3163 127),(R Z7152 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z4426,Z690,Z690⟩,⟨(R Z1525 u26 26),Z5661,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2624 113),(R Z6575 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),(R Z7277 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z734 15),Z4542,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5749 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2683 100),(R Z6632 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3591,(R (R Z7523 u24 24) u88 88),(R u100 Z185 100)⟩,⟨Z961,(R (R Z4890 u48 48) u112 112),Z961,Z961⟩,⟨(R (R u102 Z1973 102) u104 104),Z6000,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z6798 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z357,Z3795,(R Z7748 u104 104),Z357⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z5144 u48 48) u112 112),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R Z2187 u110 110),Z6200,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u63 Z3035 63),Z7000,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z562,(R (R Z4106 u48 48) u112 112),Z562,Z562⟩,⟨(R u92 Z1425 92),Z5371,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u113 Z2528 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3203,Z7199,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R Z7355 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),Z4708,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1756 102),Z5844,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2719 49),(R Z6695 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R (R Z7544 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R (R Z4933 u48 48) u112 112),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R Z2027 u104 104),(R (R Z6048 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2906 u104 104),(R Z6841 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z406,Z3831,(R Z7802 u104 104),Z406⟩,⟨Z1174,Z5191,Z1174,Z1174⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6264,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z7062,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u92 Z605 92),Z4186,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1454,(R (R Z5414 u48 48) u112 112),Z1454,Z1454⟩,⟨(R u49 Z2544 49),(R Z6504 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3244 63),(R Z7238 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z87,Z3488,(R (R Z7408 u24 24) u88 88),Z87⟩,⟨(R Z810 u112 112),Z4762,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u100 Z1847 100),(R (R Z5869 u48 48) u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2776 u38 38),Z6731,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z275,Z3684,(R (R Z7566 u24 24) u88 88),Z275⟩,⟨Z1046,(R (R Z5043 u48 48) u112 112),Z1046,Z1046⟩,⟨Z2116,Z6108,Z2116,Z2116⟩,⟨(R u113 Z2947 113),(R Z6906 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,⟨(R u90 Z1271 90),(R (R Z5254 u48 48) u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2343 u110 110),(R Z6322 u104 104),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3124,(R (R Z7094 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),Z4294,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,(R (R Z5604 u48 48) u112 112),Z1502,Z1502⟩,⟨(R u113 Z2576 113),(R Z6542 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3262 127),Z7256,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z129 65)⟩,⟨(R u90 Z901 90),Z4847,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1896 u38 38),Z5964,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2798 102),Z6764,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,(R Z7696 u94 94),(R u15 Z308 15)⟩,⟨Z1082,(R (R Z5084 u48 48) u112 112),Z1082,Z1082⟩,⟨Z2145,Z6163,Z2145,Z2145⟩,⟨(R u90 Z2995 90),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z504 90),Z3974,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1341,(R (R Z5309 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6367 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,(R Z7167 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z694,Z4466,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5692,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z6591,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R Z7288 u110 110),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R (R Z7293 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R Z719 u110 110),(R (R Z4500 u48 48) u112 112),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5704 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2656,(R Z6602 u104 104),Z2656,Z2656⟩⟩,⟨⟨Z147,Z3553,(R (R Z7500 u24 24) u88 88),Z147⟩,⟨Z913,Z4857,Z913,Z913⟩,⟨(R u102 Z1905 102),(R (R Z5976 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2811 63),Z6776,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,(R (R Z7715 u94 94) u104 104),(R u79 Z328 79)⟩,⟨Z1093,(R (R Z5098 u48 48) u112 112),Z1093,Z1093⟩,⟨Z2156,Z6176,Z2156,Z2156⟩,⟨(R u90 Z3006 90),(R (R Z6958 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4002,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1363 u28 28),(R (R Z5348 u48 48) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2510 49),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3187,Z7178,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3394,(R (R Z7319 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z742 79),(R (R Z4636 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5819 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2690 100),(R Z6646 u104 104),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3601,(R (R Z7529 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z966,(R (R Z4900 u48 48) u112 112),Z966,Z966⟩,⟨Z1978,(R Z6015 u110 110),Z1978,Z1978⟩,⟨Z2855,(R (R Z6804 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z374 u24 24),Z3813,Z7758,(R Z374 u24 24)⟩,⟨Z1129,Z5167,Z1129,Z1129⟩,⟨(R Z2214 u44 44),(R Z6220 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3050 127),(R Z7031 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4126,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5399 u48 48) u112 112),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2533 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R Z7207 u24 24) u88 88),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R Z7380 u104 104),(R u1 Z45 1)⟩,⟨(R u15 Z760 15),(R (R Z4718 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R (R Z5849 u48 48) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z6712,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u65 Z239 65)⟩,⟨(R u92 Z1005 92),Z4951,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R Z6074 u104 104),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6847,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R Z7837 u110 110),(R u65 Z434 65)⟩,⟨Z1181,Z5200,Z1181,Z1181⟩,⟨Z2300,Z6283,Z2300,Z2300⟩,⟨(R u92 Z3101 92),Z7079,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4210,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨Z1470,(R (R Z5460 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R Z6523 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3251 127),(R (R Z7244 u94 94) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R (R Z7440 u94 94) u110 110),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4768,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5890,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u102 Z2782 102),Z6747,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z284,Z3691,Z7595,Z284⟩,⟨Z1057,Z5057,Z1057,Z1057⟩,⟨Z2128,(R Z6127 u94 94),Z2128,Z2128⟩,⟨(R u113 Z2958 113),Z6917,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3875,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1287,(R (R Z5288 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2355,Z6344,Z2355,Z2355⟩,⟨(R u63 Z3140 63),(R (R Z7121 u94 94) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z676,Z4308,Z676,Z676⟩,⟨Z1510,(R (R Z5643 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2596 49),Z6559,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3268 63),Z7266,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z7301,(R u1 Z9 1)⟩,⟨(R (R Z723 u94 94) u110 110),Z4512,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R Z1629 u28 28),Z5733,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2670 u36 36),(R Z6616 u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z165 u36 36),Z3561,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R Z165 u36 36)⟩,⟨Z940,Z4878,Z940,Z940⟩,⟨Z1923,Z5990,Z1923,Z1923⟩,⟨(R u63 Z2823 63),Z6784,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3763,(R Z7730 u94 94),(R u79 Z340 79)⟩,⟨(R Z1100 u24 24),Z5127,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2170,(R (R Z6180 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u90 Z3011 90),(R Z6982 u94 94),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z539 79),Z4042,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u92 Z1375 92),Z5360,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2518 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3195,Z7187,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R Z7345 u94 94),(R u65 Z32 65)⟩,⟨(R u79 Z746 79),(R (R Z4659 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5828 u48 48) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,(R Z6659 u110 110),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3614,(R (R Z7536 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z973,Z4909,Z973,Z973⟩,⟨Z2002,Z6023,Z2002,Z2002⟩,⟨Z2871,Z6816,Z2871,Z2871⟩⟩,⟨⟨Z390,Z3820,Z7766,Z390⟩,⟨(R Z1150 u24 24),Z5175,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2223 108),Z6232,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3061 127),(R Z7046 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4158,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5405,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2537 113),Z6428,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R (R Z7212 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u65 Z65 65)⟩,⟨(R u15 Z766 15),Z4733,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1799 100),(R (R Z5853 u48 48) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2750,Z6716,Z2750,Z2750⟩⟩,⟨⟨Z261,Z3647,(R (R Z7555 u24 24) u88 88),Z261⟩,⟨(R u92 Z1016 92),Z5001,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2084,(R Z6088 u110 110),Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R Z6878 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R Z7850 u110 110),(R u65 Z446 65)⟩,⟨(R Z1259 u26 26),Z5206,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2316,(R (R Z6294 u24 24) u88 88),Z2316,Z2316⟩,⟨(R u92 Z3110 92),(R (R Z7086 u24 24) u88 88),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z634 15),Z4242,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1492,(R (R Z5495 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2569 113),(R Z6528 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),Z7248,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,(R Z7449 u110 110),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4783,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5947,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2790,(R Z6753 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u102 Z289 102),Z3703,(R Z7628 u110 110),(R u102 Z289 102)⟩,⟨Z1070,(R (R Z5069 u48 48) u112 112),Z1070,Z1070⟩,⟨Z2134,(R Z6142 u104 104),Z2134,Z2134⟩,⟨Z2977,(R (R Z6932 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u90 Z488 90),Z3881,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1323 90),Z5295,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R (R Z6358 u24 24) u88 88) u94 94),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3153 127),(R Z7130 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z686,(R (R Z4354 u48 48) u112 112),Z686,Z686⟩,⟨Z1520,Z5656,Z1520,Z1520⟩,⟨(R u113 Z2621 113),Z6570,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),(R Z7272 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3366,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z730 15),Z4534,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,(R (R Z5743 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2678,Z6624,Z2678,Z2678⟩⟩,⟨⟨(R u100 Z177 100),Z3578,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u100 Z177 100)⟩,⟨Z949,(R (R Z4885 u48 48) u112 112),Z949,Z949⟩,⟨(R u102 Z1969 102),Z5996,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2837 127),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3774,(R Z7741 u104 104),(R u79 Z346 79)⟩,⟨Z1112,Z5136,Z1112,Z1112⟩,⟨(R u108 Z2177 108),Z6195,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3023 63),(R Z6991 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4060,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5367,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2525 113),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3199,Z7193,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3418,(R Z7350 u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z750 79),Z4692,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5834 u48 48) u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2712 49),Z6668,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R (R Z7540 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R (R Z991 u24 24) u28 28),Z4920,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨Z2022,Z6042,Z2022,Z2022⟩,⟨(R Z2884 u24 24),(R Z6836 u94 94),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3828,(R Z7783 u110 110),(R (R Z403 u88 88) u104 104)⟩,⟨Z1167,(R (R Z5187 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6252 u94 94),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3071,Z7052,Z3071,Z3071⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R (R Z4176 u48 48) u112 112),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨Z1447,Z5411,Z1447,Z1447⟩,⟨Z2541,(R Z6496 u94 94),Z2541,Z2541⟩,⟨(R u63 Z3239 63),Z7217,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3464,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u65 Z69 65)⟩,⟨(R u79 Z789 79),Z4756,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1809,(R (R Z5863 u48 48) u112 112),Z1809,Z1809⟩,⟨Z2768,(R Z6724 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R Z271 u38 38),Z3663,(R (R (R Z7563 u24 24) u88 88) u110 110),(R Z271 u38 38)⟩,⟨Z1026,(R (R Z5032 u48 48) u112 112),Z1026,Z1026⟩,⟨Z2108,Z6096,Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R Z6894 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3862,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1265 90),(R (R Z5243 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2338,(R Z6308 u94 94),Z2338,Z2338⟩,⟨(R u108 Z3114 108),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4266,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1496 u94 94),(R (R Z5505 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2573 113),Z6536,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3259 127),(R Z7253 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u65 Z126 65)⟩,⟨Z887,Z4826,Z887,Z887⟩,⟨(R Z1892 u38 38),Z5960,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2795 102),(R Z6757 u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z294,Z3721,(R (R Z7693 u94 94) u110 110),Z294⟩,⟨Z1075,Z5077,Z1075,Z1075⟩,⟨Z2142,(R Z6156 u110 110),Z2142,Z2142⟩,⟨(R Z2990 u26 26),(R (R Z6949 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z497 90),Z3885,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R (R Z5303 u48 48) u112 112),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2401,(R (R Z6363 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3164 127),(R (R Z7154 u104 104) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,Z4450,Z691,Z691⟩,⟨(R Z1526 u26 26),Z5662,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2632 113),Z6580,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3299 127),(R Z7279 u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R (R Z7314 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z735 15),Z4546,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5751,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,(R (R Z6638 u104 104) u110 110),Z2684,Z2684⟩⟩,⟨⟨(R u100 Z186 100),Z3593,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u100 Z186 100)⟩,⟨Z962,Z4893,Z962,Z962⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6002 u104 104),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u127 Z2847 127),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z360,Z3799,(R (R Z7750 u104 104) u110 110),Z360⟩,⟨(R Z1125 u88 88),Z5145,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2189,(R Z6208 u104 104),Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R Z7012 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z565,(R (R Z4108 u48 48) u112 112),Z565,Z565⟩,⟨(R u92 Z1426 92),Z5372,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u113 Z2529 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3208,(R (R Z7202 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,Z7356,(R u1 Z41 1)⟩,⟨(R u79 Z755 79),(R (R Z4710 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z5845,Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R Z6696 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R (R Z7545 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R u92 Z998 92),Z4940,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R Z2028 u104 104),Z6062,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2907 u88 88),Z6842,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z411 1),Z3832,(R (R Z7819 u104 104) u110 110),(R u1 Z411 1)⟩,⟨(R Z1176 u88 88),Z5192,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6267 u104 104),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z7067,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4188,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1455,Z5415,Z1455,Z1455⟩,⟨(R u49 Z2545 49),(R (R Z6507 u94 94) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3247 63),(R Z7239 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3489,(R (R Z7409 u24 24) u88 88),Z88⟩,⟨Z811,(R (R Z4764 u48 48) u112 112),Z811,Z811⟩,⟨(R u100 Z1848 100),(R (R Z5870 u48 48) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2777 u38 38),(R (R Z6734 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z277 102),Z3686,(R Z7578 u94 94),(R u102 Z277 102)⟩,⟨Z1048,(R (R Z5047 u48 48) u112 112),Z1048,Z1048⟩,⟨Z2119,(R (R Z6114 u24 24) u88 88),Z2119,Z2119⟩,⟨(R u113 Z2952 113),Z6907,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z463,Z3868,Z463,Z463⟩,⟨Z1273,Z5257,Z1273,Z1273⟩,⟨(R Z2344 u110 110),Z6328,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3127 63),Z7097,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4298 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z5625,Z1503,Z1503⟩,⟨(R u113 Z2577 113),(R Z6544 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3263 127),Z7259,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R (R Z7495 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u90 Z904 90),Z4848,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1897,Z5968,Z1897,Z1897⟩,⟨(R u102 Z2799 102),(R (R Z6765 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R Z7697 u94 94),(R u15 Z309 15)⟩,⟨Z1083,Z5085,Z1083,Z1083⟩,⟨Z2146,Z6164,Z2146,Z2146⟩,⟨(R u90 Z2998 90),(R (R Z6953 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z505 90),Z3980,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1355,Z5320,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6368 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,Z7171,Z3177,Z3177⟩⟩,⟨⟨Z695,Z4470,Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5694 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),Z6594,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,(R Z7289 u110 110),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,Z7294,(R u1 Z6 1)⟩,⟨(R (R Z720 u94 94) u110 110),Z4502,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1606,Z5706,Z1606,Z1606⟩,⟨Z2658,(R Z6604 u104 104),Z2658,Z2658⟩⟩,⟨⟨Z158,Z3557,(R (R (R Z7512 u24 24) u88 88) u94 94),Z158⟩,⟨Z917,Z4858,Z917,Z917⟩,⟨(R u102 Z1906 102),Z5978,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),(R (R Z6779 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3745,(R (R Z7717 u94 94) u104 104),(R u79 Z331 79)⟩,⟨Z1094,Z5100,Z1094,Z1094⟩,⟨(R u108 Z2164 108),(R (R Z6177 u24 24) u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3008,(R Z6960 u94 94),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z519 15),Z4006,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1364 u28 28),Z5352,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2512 49),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3188,(R Z7181 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,Z7322,(R u65 Z28 65)⟩,⟨(R u79 Z743 79),Z4648,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,Z5821,Z1712,Z1712⟩,⟨(R u100 Z2692 100),(R Z6648 u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R u1 Z199 1),Z3602,(R (R Z7530 u24 24) u88 88),(R u1 Z199 1)⟩,⟨Z967,Z4902,Z967,Z967⟩,⟨Z1980,(R Z6016 u110 110),Z1980,Z1980⟩,⟨Z2859,(R (R Z6805 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z377 u24 24),Z3814,(R Z7763 u110 110),(R Z377 u24 24)⟩,⟨Z1141,(R (R Z5168 u48 48) u112 112),Z1141,Z1141⟩,⟨(R u108 Z2217 108),Z6223,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3051 127),Z7037,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4138,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5400,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u113 Z2534 113),Z6412,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3227 u94 94) u110 110),(R (R (R Z7208 u24 24) u88 88) u104 104),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,Z7387,(R u65 Z62 65)⟩,⟨(R u15 Z761 15),(R (R Z4720 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1796 100),Z5850,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2743 113),Z6713,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3642,(R (R (R Z7551 u24 24) u88 88) u104 104),Z244⟩,⟨Z1006,(R (R Z4962 u48 48) u112 112),Z1006,Z1006⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6075 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2912,(R Z6866 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R Z7839 u110 110),(R u65 Z437 65)⟩,⟨Z1235,Z5201,Z1235,Z1235⟩,⟨Z2302,Z6284,Z2302,Z2302⟩,⟨(R u108 Z3105 108),(R (R Z7082 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z618,Z4234,Z618,Z618⟩,⟨Z1471,(R (R Z5484 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R Z6525 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3252 127),(R Z7245 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R Z7441 u94 94),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4773,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5918,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u102 Z2787 102),Z6748,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3692,(R (R Z7614 u104 104) u110 110),(R u102 Z286 102)⟩,⟨Z1058,Z5061,Z1058,Z1058⟩,⟨Z2130,Z6132,Z2130,Z2130⟩,⟨Z2961,(R (R Z6918 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z483 u26 26),Z3878,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5292,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2358,(R (R Z6350 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3149,(R (R Z7124 u94 94) u110 110),Z3149,Z3149⟩⟩,⟨⟨Z677,Z4309,Z677,Z677⟩,⟨Z1514,Z5644,Z1514,Z1514⟩,⟨(R u49 Z2597 49),Z6563,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3269 63),(R Z7268 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z7303 u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z726 15),Z4522,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),(R (R Z5734 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u36 36),Z6619,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z166 u36 36),Z3572,(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z166 u36 36)⟩,⟨Z941,(R (R Z4879 u48 48) u112 112),Z941,Z941⟩,⟨(R u102 Z1956 102),Z5992,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2826 63),(R Z6786 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3765,(R Z7732 u94 94),(R u79 Z341 79)⟩,⟨(R Z1102 u24 24),Z5131,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2171,Z6184,Z2171,Z2171⟩,⟨Z3012,(R (R Z6985 u94 94) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z543 79),Z4044,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u92 Z1376 92),Z5361,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2519 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3196,(R (R Z7188 u24 24) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,(R (R Z7346 u94 94) u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z747 79),(R (R Z4660 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),Z5829,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6660 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3615,(R (R Z7537 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z974,Z4910,Z974,Z974⟩,⟨Z2015,Z6024,Z2015,Z2015⟩,⟨Z2873,(R Z6829 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R Z400 u88 88),Z3823,Z7767,(R Z400 u88 88)⟩,⟨(R Z1151 u24 24),Z5177,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2224 108),(R (R Z6238 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3062 127),Z7047,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z593,Z4170,Z593,Z593⟩,⟨(R u92 (R u90 Z1436 90) 92),Z5407,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u113 Z2538 113),Z6442,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),(R (R Z7213 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R (R Z7401 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z785 79),(R (R Z4747 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1800 100),(R (R Z5857 u48 48) u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2753,(R (R Z6717 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z268,Z3649,(R (R Z7556 u24 24) u88 88),Z268⟩,⟨(R Z1019 u88 88),(R (R Z5008 u48 48) u112 112),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2095,Z6091,Z2095,Z2095⟩,⟨(R u49 Z2921 49),(R Z6880 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3859,Z7852,(R u65 Z447 65)⟩,⟨(R Z1260 u26 26),Z5207,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2317,(R (R Z6295 u24 24) u88 88),Z2317,Z2317⟩,⟨(R u108 Z3111 108),(R (R Z7087 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4246,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1493,(R (R Z5499 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2570 113),(R Z6532 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3256 127),Z7249,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3514,Z7452,(R u65 Z116 65)⟩,⟨Z864,Z4792,Z864,Z864⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨(R u102 Z2791 102),Z6754,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3704,Z7630,(R u102 Z291 102)⟩,⟨Z1071,Z5071,Z1071,Z1071⟩,⟨Z2135,(R Z6144 u104 104),Z2135,Z2135⟩,⟨Z2979,Z6936,Z2979,Z2979⟩⟩,⟨⟨(R u90 Z491 90),Z3882,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1324 90),Z5296,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R (R Z6359 u24 24) u88 88) u94 94),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3154 127),Z7134,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,(R (R Z4356 u48 48) u112 112),Z688,Z688⟩,⟨(R Z1521 u26 26),(R (R Z5659 u48 48) u112 112),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2622 113),Z6571,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R (R Z7274 u104 104) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R (R Z7310 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z731 15),(R (R Z4538 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5747 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2679 100),Z6628,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3579,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u100 Z180 100)⟩,⟨Z950,Z4887,Z950,Z950⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5998,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u127 Z2840 127),(R (R Z6796 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z3793,(R Z7744 u110 110),Z349⟩,⟨Z1121,Z5137,Z1121,Z1121⟩,⟨(R u108 Z2178 108),Z6196,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3024 63),(R Z6997 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4074,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R (R Z5369 u48 48) u112 112),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u113 Z2526 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3200,(R Z7195 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3420,(R Z7351 u94 94),(R u1 Z38 1)⟩,⟨(R u79 Z751 79),(R (R Z4694 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5839 u48 48) u112 112),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2717 49),Z6672,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u65 Z225 65)⟩,⟨(R (R Z992 u24 24) u28 28),Z4921,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z2024 u104 104),(R (R Z6046 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2886,(R Z6837 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3829,Z7786,(R (R Z404 u88 88) u104 104)⟩,⟨Z1168,(R (R Z5188 u48 48) u112 112),Z1168,Z1168⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6256,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3073,(R (R Z7054 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z602,Z4178,Z602,Z602⟩,⟨Z1452,(R (R Z5412 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R Z6499 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),Z7219,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3465,(R (R Z7405 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u79 Z790 79),Z4757,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1817,(R (R Z5864 u48 48) u112 112),Z1817,Z1817⟩,⟨(R Z2774 u38 38),(R Z6727 u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3665,(R (R Z7564 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1027,(R (R Z5038 u48 48) u112 112),Z1027,Z1027⟩,⟨Z2110,Z6103,Z2110,Z2110⟩,⟨(R u113 Z2943 113),Z6901,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z3863,Z455,Z455⟩,⟨(R u90 Z1267 90),Z5247,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2339,Z6312,Z2339,Z2339⟩,⟨(R u108 (R u92 Z3116 92) 108),(R (R Z7092 u24 24) u88 88),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4270,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1497 u94 94),(R (R Z5594 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2574 113),Z6538,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3260 127),Z7254,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3527,(R (R Z7491 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R Z888 u26 26),Z4831,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1893 u38 38),Z5962,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2796 102),(R Z6760 u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z300,Z3722,(R Z7694 u94 94),Z300⟩,⟨Z1076,Z5081,Z1076,Z1076⟩,⟨Z2143,Z6159,Z2143,Z2143⟩,⟨(R Z2991 u26 26),(R (R Z6950 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),Z3886,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1334 90),(R (R Z5307 u48 48) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6364 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),(R Z7157 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,(R (R Z4454 u48 48) u112 112),Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5683 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6587 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R Z3316 u112 112),Z7282,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u65 Z24 65)⟩,⟨(R u15 Z737 15),Z4550,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5752,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2685 100),(R (R Z6639 u104 104) u110 110),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u100 Z187 100),Z3595,(R (R Z7525 u24 24) u88 88),(R u100 Z187 100)⟩,⟨Z963,(R (R Z4894 u48 48) u112 112),Z963,Z963⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6003 u104 104),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u127 Z2849 127),(R (R Z6800 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z364,Z3800,(R Z7753 u104 104),Z364⟩,⟨(R (R Z1126 u88 88) u94 94),Z5146,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2204,Z6211,Z2204,Z2204⟩,⟨(R u63 Z3037 63),Z7015,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z567,Z4114,Z567,Z567⟩,⟨(R u92 Z1427 92),Z5390,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2530 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3214,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3436,(R Z7358 u110 110),(R u1 Z42 1)⟩,⟨(R u79 Z757 79),(R (R Z4712 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1786 u36 36),Z5846,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6700 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z233 65)⟩,⟨Z999,Z4941,Z999,Z999⟩,⟨Z2029,Z6066,Z2029,Z2029⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6844 u110 110),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R Z7822 u104 104),(R u1 Z414 1)⟩,⟨(R Z1177 u88 88),Z5195,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6268 u104 104),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7068 u24 24) u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),Z4190,(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨Z1456,Z5416,Z1456,Z1456⟩,⟨(R u49 Z2546 49),(R (R Z6508 u94 94) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3248 127),(R Z7240 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,(R (R Z7410 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4765,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5871 u48 48) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2778 u38 38),Z6738,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z281,Z3688,(R Z7586 u94 94),Z281⟩,⟨Z1051,(R (R Z5051 u48 48) u112 112),Z1051,Z1051⟩,⟨Z2121,(R (R Z6115 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R Z6913 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z470,Z3870,Z470,Z470⟩,⟨Z1274,Z5261,Z1274,Z1274⟩,⟨(R Z2345 u110 110),(R Z6335 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3128 63),Z7099,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4300 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,(R (R Z5634 u48 48) u112 112),Z1504,Z1504⟩,⟨Z2593,Z6548,Z2593,Z2593⟩,⟨Z3264,(R Z7261 u110 110),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3538,(R (R (R Z7497 u24 24) u88 88) u110 110),Z139⟩,⟨(R u90 Z905 90),Z4852,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1899 102),Z5970,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2801,(R Z6768 u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u15 Z315 15),Z3737,(R (R Z7705 u94 94) u104 104),(R u15 Z315 15)⟩,⟨Z1084,Z5086,Z1084,Z1084⟩,⟨Z2153,Z6168,Z2153,Z2153⟩,⟨(R u90 Z3001 90),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z507,Z3982,Z507,Z507⟩,⟨Z1356,(R (R Z5323 u48 48) u112 112),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6370 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,Z7173,Z3182,Z3182⟩⟩,⟨⟨Z702,Z4484,Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5698 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2645,Z6595,Z2645,Z2645⟩,⟨Z3320,Z7290,Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38596 ok38596)
