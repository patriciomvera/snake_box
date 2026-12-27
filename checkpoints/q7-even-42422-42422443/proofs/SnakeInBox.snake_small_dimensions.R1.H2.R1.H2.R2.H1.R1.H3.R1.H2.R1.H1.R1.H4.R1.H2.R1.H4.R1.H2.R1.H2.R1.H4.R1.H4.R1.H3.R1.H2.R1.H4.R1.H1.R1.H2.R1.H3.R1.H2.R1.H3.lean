import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s40896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023663) (lf 990899682979577924) (lf 57349)) (node (lf 8117414157133615939732) (lf 102265520603176) (lf 990899676335702084) (lf 8117414157133615939732)) (node (lf 516151) (lf 837755296490520604) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1080966172667019322) (lf 1990887) (lf 1990887))) (node (node (lf 9740061028098481635332) (lf 3244331) (lf 891813890416492552) (lf 9740061028098481635332)) (node (lf 88859811120685952419553314) (lf 1080962877555081268) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 58829979639883) (lf 9150666010240467468316) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 9298140915524447191126) (lf 1925227) (lf 1925227))) (node (node (lf 1187983) (lf 3391835) (lf 747687703466000420) (lf 1187983)) (node (lf 133602810945683) (lf 1135020368882270286) (lf 133602810945683) (lf 133602810945683)) (node (lf 12470512453668972421186) (lf 1135024762163740712) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662547) (lf 1044957719029415956) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 89619861700624) (lf 909828291207708714) (lf 14429905047)) (node (lf 136901614297241) (lf 702645107438092312) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765696388745191309338) (lf 7527082325669036064814) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141303956283577) (lf 990896932791222314) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597575) (lf 8657969217) (lf 1004418179181199434) (lf 1597575)) (node (lf 1269911) (lf 98966985670700) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 918820090991181852) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 136352864600128) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885902347) (lf 3359031) (lf 990866690986868744) (lf 2885902347)) (node (lf 1400875) (lf 107214866481210) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 810743593928343592) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980517069) (lf 1004392885984198664) (lf 16980517069) (lf 16980517069))) (node (node (lf 12013723795) (lf 3260771) (lf 1044936279626416164) (lf 12013723795)) (node (lf 64325524299813) (lf 702640709391581200) (lf 64325524299813) (lf 64325524299813)) (node (lf 14161584277) (lf 927840484519739436) (lf 14161584277) (lf 14161584277)) (node (lf 13724936101522781798452) (lf 1004411579561197604) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10805780629) (lf 1116999919636250640) (lf 9002857882564526833714) (lf 10805780629)) (node (lf 103916399648923) (lf 837753097467297816) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369947) (lf 8043618184630142189620) (lf 8389369947) (lf 8389369947)) (node (lf 16980599019) (lf 990896933328093234) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11074084997) (lf 3293449) (lf 1044957723190165586) (lf 11074084997)) (node (lf 4362346521) (lf 131952334995500) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504854511682) (lf 9150395794262824747036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986798663) (lf 927853686846767180) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758505093) (lf 3547567) (lf 828760197903564820) (lf 13758505093)) (node (lf 8633913991695749628042) (lf 119857706909760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1810637) (lf 918834384642424872) (lf 1810637) (lf 1810637)) (node (lf 16175194347) (lf 1004413776705437704) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182836931262867980292) (lf 3309941) (lf 1044925280483409956) (lf 10182836931262867980292)) (node (lf 134702591025317) (lf 1134986279256391696) (lf 134702591025317) (lf 134702591025317)) (node (lf 1540278906820018198) (lf 1080966172666970156) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16980549813) (lf 1004400584578973734) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537361555) (lf 927848735823216664) (lf 1098981675520393276) (lf 10537361555)) (node (lf 35738222026797) (lf 9297969744653746339864) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980353229) (lf 1135017069340753972) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672658288700) (lf 115461540216914) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 7453223270889304653832) (lf 9597689991)) (node (lf 1466531) (lf 981880387217866798) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 927851484870721564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196226605860044900) (lf 1135039060915486832) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5301985295) (lf 3359055) (lf 8117414150532183326740) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 131954818703472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998018190) (lf 112163608428584) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323209296) (lf 1004400583371014164) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12147925125) (lf 3383707) (lf 1098979475289178150) (lf 12147925125)) (node (lf 101717107957911) (lf 1134986279256588304) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430052505) (lf 138551887888428) (lf 14430052505) (lf 14430052505)) (node (lf 16577781943) (lf 1044940128051331110) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164982626875818004) (lf 89620667170844) (lf 7453367414664683094076) (lf 10478164982626875818004)) (node (lf 68723570810925) (lf 8043699234030272217112) (lf 68723570810925) (lf 68723570810925)) (node (lf 876645) (lf 963870381587300406) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 1004418178241675324) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 90119) (lf 1958079) (lf 1098986074036666436) (lf 90119)) (node (lf 221207) (lf 13423370280) (lf 990900775847329862) (lf 221207)) (node (lf 1564847) (lf 927827290380107804) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 981894682412531770) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3440941) (lf 1044936277747367944) (lf 84122371432581)) (node (lf 127005875364007) (lf 1135014320561684532) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918146) (lf 98959536521256) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925323) (lf 9298276025712291807322) (lf 1925323) (lf 1925323))) (node (node (lf 10805715081) (lf 3277149) (lf 8560054952304818077732) (lf 10805715081)) (node (lf 8929061901273753084066) (lf 1135024766928781398) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698602707) (lf 1117024657037197352) (lf 14698602707) (lf 14698602707)) (node (lf 16846315731) (lf 1004393987374891044) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143619751945) (lf 837759150552727568) (lf 846770193803214890) (lf 18143619751945)) (node (lf 1116994424628740248) (lf 7526974227183351070744) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 138003542139035) (lf 927851486078681134) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249018089) (lf 105015709941810) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1335443) (lf 17249018097) (lf 1099000918181838922) (lf 1335443)) (node (lf 1237135) (lf 102265520603180) (lf 1237135) (lf 1237135)) (node (lf 1459221259950268482) (lf 1080949679992438812) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 15638241445) (lf 981896874993221696) (lf 15638241445) (lf 15638241445))) (node (node (lf 1269899) (lf 3391803) (lf 828752501322055700) (lf 1269899)) (node (lf 32438747488267) (lf 981886984287633466) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132727140427) (lf 819754091852234792) (lf 51132727140427) (lf 51132727140427)) (node (lf 131957100675276) (lf 1004396184519131144) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 14161436819) (lf 3211625) (lf 7453331372673524531236) (lf 14161436819)) (node (lf 103916265447603) (lf 7526974222785304559632) (lf 103916265447603) (lf 103916265447603)) (node (lf 1810581) (lf 1116991671687872556) (lf 1810581) (lf 1810581)) (node (lf 136905641320629) (lf 122606553006116) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 101715631349897) (lf 89620398538776) (lf 9002920932959310135346) (lf 101715631349897)) (node (lf 138001394393243) (lf 927825091356885016) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 918833285130879028) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315707) (lf 1098983324385181746) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1613957) (lf 3490065) (lf 1099000919389798492) (lf 1613957)) (node (lf 532513) (lf 138551552344108) (lf 532513) (lf 532513)) (node (lf 127007486189767) (lf 7527109337371195686940) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 1117004871196672076) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095555354756) (lf 3293509) (lf 801722102901522452) (lf 918820095555354756)) (node (lf 164930771066922) (lf 136352529055808) (lf 164930771066922) (lf 164930771066922)) (node (lf 61028331806791) (lf 927843783054671912) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 1004423672310235144) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268876947) (lf 3424633) (lf 9003056033251550101540) (lf 10268876947)) (node (lf 6936804533563976614036) (lf 918813493921415184) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134471) (lf 113254932676652) (lf 14430134471) (lf 14430134471)) (node (lf 8121147507) (lf 1004406082137194534) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550627475) (lf 1080971123154092056) (lf 1044942878038360132) (lf 12550627475)) (node (lf 33539064504349) (lf 918817891968090136) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763637916) (lf 8855355988668131672116) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139105067245757) (lf 127555697705023) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 828753600028393480) (lf 11208351879)) (node (lf 88255274414894044227608610) (lf 1116988376039227438) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 110514274869385) (lf 7600977378459460927516) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860028456) (lf 8855365009061525962828) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13892722831) (lf 3211601) (lf 9002902902068126203924) (lf 13892722831)) (node (lf 16107552912) (lf 927853686511222860) (lf 16107552912) (lf 16107552912)) (node (lf 44535523155985) (lf 136352864600104) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248952553) (lf 1004406080929234964) (lf 17248952553) (lf 17248952553))) (node (node (lf 3691192343) (lf 3539327) (lf 8560136018197622521894) (lf 3691192343)) (node (lf 135802102669463) (lf 981894679593959440) (lf 135802102669463) (lf 135802102669463)) (node (lf 2039961) (lf 1080976068271767596) (lf 2039961) (lf 2039961)) (node (lf 66528440393833) (lf 860285396771553322) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164998020239958036) (lf 927831143905607708) (lf 8560181066288524214332) (lf 10478164998020239958036)) (node (lf 103916399665309) (lf 7896134288639582126104) (lf 103916399665309) (lf 103916399665309)) (node (lf 942183) (lf 963880283634581558) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 1044957721713770556) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1106053) (lf 8658067577) (lf 945864786217418822) (lf 1106053)) (node (lf 516119) (lf 117653516083240) (lf 1044956066809086032) (lf 516119)) (node (lf 11806492703664705601568) (lf 1116978477548240924) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1597603) (lf 8043699252721969889338) (lf 1597603) (lf 1597603))) (node (node (lf 7379382255801213173892) (lf 3408175) (lf 7453331357280361742344) (lf 7379382255801213173892)) (node (lf 1035927981531652258) (lf 918841538581725238) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 13422133288) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 122608834625599) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570207763) (lf 3440993) (lf 7305712384087305895972) (lf 5570207763)) (node (lf 1482805) (lf 1135026965952036954) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 109962840096812) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 1004400584444756004) (lf 2007157) (lf 2007157))) (node (node (lf 1261025489527685128) (lf 109964250185744) (lf 990885382684540970) (lf 1261025489527685128)) (node (lf 1531963) (lf 83565836828696) (lf 1531963) (lf 1531963)) (node (lf 138003407790235) (lf 8043699246124900122670) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360888) (lf 882810542271004722) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 122610311200848) (lf 1409359877)) (node (lf 1826959) (lf 13086752812) (lf 1826959) (lf 1826959)) (node (lf 11953940561512599404548) (lf 6715425576528734748700) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547813) (lf 963883575726948416) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3309885) (lf 738671708118220820) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 1135014320964337722) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1495245659191222346) (lf 918833285130780712) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1957999) (lf 122607895642120) (lf 1957999) (lf 1957999))) (node (node (lf 29138736029715) (lf 3375473) (lf 8560136017098110894116) (lf 29138736029715)) (node (lf 103915996995733) (lf 837748699420753936) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443482309) (lf 109963377033260) (lf 16443482309) (lf 16443482309)) (node (lf 139104933028069) (lf 1004423674189283364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6789122479188201341064) (lf 878297595049787416) (lf 9003001997752602951730) (lf 6789122479188201341064)) (node (lf 138001260044443) (lf 6862999526919656341528) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718491165) (lf 1116991671687970868) (lf 68725718491165) (lf 68725718491165)) (node (lf 9298289549712696230074) (lf 107764958822468) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1006706695) (lf 3293461) (lf 6567707497755597504520) (lf 1006706695)) (node (lf 88521156264080) (lf 95668450885678) (lf 88521156264080) (lf 88521156264080)) (node (lf 127007083520135) (lf 9297996768450533867548) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577781959) (lf 1080977173689270350) (lf 16577781959) (lf 16577781959))) (node (node (lf 112160656195716) (lf 3227975) (lf 882806691967041556) (lf 112160656195716)) (node (lf 61026049777679) (lf 112163609141324) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 13422297128) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040714415) (lf 1099000913752653832) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321931657349) (lf 3187075) (lf 828760199111524390) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 7527082309176361648144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650839) (lf 136347495432236) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 909832139229970470) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698373275) (lf 89620667007004) (lf 115461069619280) (lf 14698373275)) (node (lf 68723570860061) (lf 918844285347528728) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657805393) (lf 8855364995867386429492) (lf 8657805393) (lf 8657805393)) (node (lf 141304224719037) (lf 134155385372788) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 747672310303211528) (lf 13356032135)) (node (lf 98967120789636) (lf 837768497676632116) (lf 98967120789636) (lf 98967120789636)) (node (lf 15638012101) (lf 9150503880653881835548) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803301) (lf 9298122895628379537484) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892706439) (lf 3293523) (lf 1098959680724140052) (lf 13892706439)) (node (lf 1466419) (lf 1135019269370642508) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 981896874993221672) (lf 7583965261) (lf 7583965261)) (node (lf 7852679251) (lf 1004411578487455764) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893331) (lf 107214597963811) (lf 8560172046994641551398) (lf 10268893331)) (node (lf 135801968320663) (lf 7600977371862391160848) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278219) (lf 1117005965339246636) (lf 51133398278219) (lf 51133398278219)) (node (lf 1693423836756623464) (lf 860290894329774122) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14832345243) (lf 981891931620196380) (lf 990895278289190972) (lf 14832345243)) (node (lf 103916332548252) (lf 8043744270026546003992) (lf 103916332548252) (lf 103916332548252)) (node (lf 942147) (lf 7896125297933001785398) (lf 942147) (lf 942147)) (node (lf 2105591) (lf 1004411581708681284) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1597573) (lf 8658034801) (lf 1044943978019749958) (lf 1597573)) (node (lf 1319063) (lf 136352529055784) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 819740897712635932) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 112163608428608) (lf 7047258181) (lf 7047258181))) (node (node (lf 900803498022609028) (lf 3162419) (lf 9002857859474782650376) (lf 900803498022609028)) (node (lf 22542605918217) (lf 981891933365026870) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 119852807585832) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175161549) (lf 134155384815679) (lf 16175161549) (lf 16175161549))) (node (node (lf 10134659219) (lf 3539297) (lf 846777896021753892) (lf 10134659219)) (node (lf 29140480991253) (lf 5756068777307456864272) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728709) (lf 837768490630152236) (lf 1728709) (lf 1728709)) (node (lf 68727597867061) (lf 1004406082002976804) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101715094462601) (lf 963877532305375248) (lf 1098979476094484530) (lf 101715094462601)) (node (lf 32439015923739) (lf 918817891967893528) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 837768491032854580) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332443) (lf 105015306485810) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 134155384815696) (lf 4630683653)) (node (lf 2214830097) (lf 113260637044780) (lf 2214830097) (lf 2214830097)) (node (lf 15369609413) (lf 7527082315773431414812) (lf 15369609413) (lf 15369609413)) (node (lf 7986815079) (lf 1080983764853276736) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537279627) (lf 3440961) (lf 6936723450620822208532) (lf 10537279627)) (node (lf 837765199679471754) (lf 112163272884288) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832738507) (lf 1080962874132037672) (lf 14832738507) (lf 14832738507)) (node (lf 7584210991) (lf 1004410478170505224) (lf 7584210991) (lf 7584210991))) (node (node (lf 83417800140907063963435012) (lf 3506545) (lf 9002893903664964468772) (lf 83417800140907063963435012)) (node (lf 103916265447589) (lf 927820693310341136) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 102258876825644) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 1099000915631702052) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6107144219) (lf 109964250251288) (lf 909830491170488380) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 7600869289869380583448) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 963880283500363828) (lf 14832853149) (lf 14832853149)) (node (lf 70926889558109) (lf 111063493705802) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 2617368583) (lf 3424537) (lf 6567779555349635563528) (lf 2617368583)) (node (lf 417827) (lf 918829992434565166) (lf 417827) (lf 417827)) (node (lf 127008023044231) (lf 981870486714056732) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 1135024767264325718) (lf 1908841) (lf 1908841))) (node (node (lf 3154239499) (lf 3162443) (lf 990893083024130068) (lf 3154239499)) (node (lf 11745452175) (lf 113263121031246) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 119852807749672) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084153425) (lf 1004393986301149204) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12147957909) (lf 3416479) (lf 882806693175001126) (lf 12147957909)) (node (lf 11437512784544503578662) (lf 900822189719633936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761481) (lf 117661166649388) (lf 1761481) (lf 1761481)) (node (lf 16712130743) (lf 945860936248999974) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237069845) (lf 878300893853155356) (lf 1044950574619754578) (lf 51129237069845)) (node (lf 35738221912093) (lf 1080973871933161496) (lf 35738221912093) (lf 35738221912093)) (node (lf 193522637176864) (lf 9150566944242804670516) (lf 193522637176864) (lf 193522637176864)) (node (lf 16980549821) (lf 1004411581171810364) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 22541666164741) (lf 3162407) (lf 6936777487219280986120) (lf 22541666164741)) (node (lf 1368103) (lf 918841538447507508) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8043744272225569259548) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 9150666036628746534988) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023081257508878) (lf 3424599) (lf 6567788577942053109796) (lf 1225023081257508878)) (node (lf 100617462112403) (lf 981897981551394894) (lf 100617462112403) (lf 100617462112403)) (node (lf 12396716465226540220432) (lf 981897974504865832) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8255332403) (lf 1004418175557320724) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 878285499884830736) (lf 8560280133385698639910) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 9298077826646756917264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072694811) (lf 1135043453861691436) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130793) (lf 1004411579963850794) (lf 16712130793) (lf 16712130793))) (node (node (lf 12684861589) (lf 1134996726765027356) (lf 9003002003250161090620) (lf 12684861589)) (node (lf 138551150149788) (lf 9298275989428408090648) (lf 138551150149788) (lf 138551150149788)) (node (lf 1990885) (lf 9150666024534118629430) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 107764957970500) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 90117) (lf 2023647) (lf 1004423676336767044) (lf 90117)) (node (lf 270363) (lf 10939269160) (lf 1044942872669454404) (lf 270363)) (node (lf 516143) (lf 85766202261532) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1135009369000771642) (lf 1892547) (lf 1892547))) (node (node (lf 9740061028098951421956) (lf 3326251) (lf 909828288926007304) (lf 9740061028098951421956)) (node (lf 88859811084653856798556166) (lf 1080971125033140276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081278475) (lf 9298239962830412316700) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 9150666042126304673878) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956873) (lf 3440987) (lf 8117315080136474017828) (lf 9731956873)) (node (lf 102816619585683) (lf 981902379597906006) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470404365078690807826) (lf 1080983764853276712) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662515) (lf 1098983322371915796) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 783715955024183312) (lf 101166478917674) (lf 7896026202252887867526)) (node (lf 136901614280857) (lf 702645107706527768) (lf 136901614280857) (lf 136901614280857)) (node (lf 121510733439179) (lf 9150395804158429397038) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114409) (lf 1004423674591936554) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1204363) (lf 1056833) (lf 1004423676739420234) (lf 1204363)) (node (lf 1269903) (lf 98960543219756) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 927827290380140572) (lf 1663171) (lf 1663171)) (node (lf 1908965) (lf 138551887888448) (lf 1908965) (lf 1908965))) (node (node (lf 5033385995) (lf 3424567) (lf 1044909887320621064) (lf 5033385995)) (node (lf 32438747504683) (lf 109964250529850) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 95661806960680) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980418765) (lf 860278797419986952) (lf 16980418765) (lf 16980418765))) (node (node (lf 14161207443) (lf 3309923) (lf 1098979475154960420) (lf 14161207443)) (node (lf 64325524299797) (lf 702640709660016656) (lf 64325524299797) (lf 64325524299797)) (node (lf 16443400341) (lf 963869282075574316) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250566708) (lf 909832139095752740) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 101715094446217) (lf 1134996725959720976) (lf 7453367409167124955186) (lf 101715094446217)) (node (lf 138001394393267) (lf 83567179038744) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869853) (lf 9150422829054728552500) (lf 6241869853) (lf 6241869853)) (node (lf 16980599003) (lf 1004423675128807474) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 1099000918718709842) (lf 13221568645)) (node (lf 270361) (lf 136350381572140) (lf 270361) (lf 270361)) (node (lf 12027736546106338197510) (lf 9297969746852769595420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 963882483865796684) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758603409) (lf 3178821) (lf 6936777493816350752788) (lf 13758603409)) (node (lf 33538124898341) (lf 119859854393408) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 102258876825640) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 105012487913480) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182836931263069331460) (lf 3342709) (lf 1098968476817162276) (lf 10182836931263069331460)) (node (lf 134702591025301) (lf 810727101253910544) (lf 134702591025301) (lf 134702591025301)) (node (lf 1540295949585891350) (lf 1135009369000722476) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16443547829) (lf 105015709843494) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537361547) (lf 963859940656201752) (lf 909834889216999492) (lf 10537361547)) (node (lf 35738222026781) (lf 900819991233216536) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832738461) (lf 7600977391653600460852) (lf 14832738461) (lf 14832738461)) (node (lf 14020102025499227422780) (lf 122609640865874) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 738665111048454152) (lf 10134560903)) (node (lf 1351717) (lf 981891932828155950) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 981894680399265820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 1135043458961997944) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731956875) (lf 3408207) (lf 8560136008302017871892) (lf 9731956875)) (node (lf 16174669969) (lf 136352865214584) (lf 16174669969) (lf 16174669969)) (node (lf 8781650092016033906830) (lf 113263120072744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200673872) (lf 105015709696020) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 6641530511650192507012) (lf 3408255) (lf 7231970444888118886438) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 918844284810657808) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711868569) (lf 927853678659469356) (lf 16711868569) (lf 16711868569)) (node (lf 16577650871) (lf 1044957720237375526) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 107212853215260) (lf 882808886426894396) (lf 85837127663781805736280084)) (node (lf 68723570810909) (lf 8855355973274968883224) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 1135007169977516086) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 990896933999181884) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 155655) (lf 1827007) (lf 1099000917779185732) (lf 155655)) (node (lf 221199) (lf 112161125400616) (lf 990902974870585418) (lf 221199)) (node (lf 1441187619047702560) (lf 963856087935942684) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925283) (lf 1080973874214862906) (lf 1925283) (lf 1925283))) (node (node (lf 110510650499205) (lf 3457325) (lf 1098979473275912200) (lf 110510650499205)) (node (lf 127005338427527) (lf 100066497396790) (lf 127005338427527) (lf 127005338427527)) (node (lf 99739700883462732043010058) (lf 100059182366760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925291) (lf 122606552866852) (lf 1925291) (lf 1925291))) (node (node (lf 1204243) (lf 3318163) (lf 828760198977306660) (lf 1204243)) (node (lf 8929043885775664726162) (lf 1080983768276009050) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1135043453861691432) (lf 16309215443) (lf 16309215443)) (node (lf 16846315699) (lf 860280998322323492) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330320810210796666888) (lf 89619861864464) (lf 8117414162626811232298) (lf 10330320810210796666888)) (node (lf 1116994424628740248) (lf 8043483061248158040088) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 138003407855819) (lf 1080973873409556526) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 122607895986226) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597587) (lf 141304157634800) (lf 115461539381328) (lf 1597587)) (node (lf 1564823) (lf 4295327779) (lf 1564823) (lf 1564823)) (node (lf 1459208065340948484) (lf 1116978477548273692) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 2007269) (lf 1080976068271767616) (lf 2007269) (lf 2007269))) (node (node (lf 1400971) (lf 3473723) (lf 6936714443421567451156) (lf 1400971)) (node (lf 58827026554891) (lf 981891933633462330) (lf 58827026554891) (lf 58827026554891)) (node (lf 51132458688581) (lf 837768490630152232) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573144268) (lf 860285394489851912) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 846766895268331556) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 9297861653864642740240) (lf 101716973740197) (lf 101716973740197)) (node (lf 2007237) (lf 1135006070465789996) (lf 2007237) (lf 2007237)) (node (lf 16980549875) (lf 945860936114782244) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805780617) (lf 89620398571544) (lf 990889780731052082) (lf 10805780617)) (node (lf 102816351084699) (lf 963853888912719896) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369933) (lf 927840484519837748) (lf 8389369933) (lf 8389369933)) (node (lf 16846250203) (lf 1099000916571226162) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11074183301) (lf 3522833) (lf 1099005865245966440) (lf 11074183301)) (node (lf 10805813401) (lf 810743601377476654) (lf 10805813401) (lf 10805813401)) (node (lf 113812943986823) (lf 7600896313666168111132) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 1135019269706186828) (lf 15638257831) (lf 15638257831))) (node (node (lf 112159850840196) (lf 3342661) (lf 8560090972305744085012) (lf 112159850840196)) (node (lf 164930771066916) (lf 138549404860480) (lf 164930771066916) (lf 164930771066916)) (node (lf 44535523106831) (lf 981886979388424232) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943791) (lf 1044940126038065160) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 3449251) (lf 828755801064947750) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 1134986279256424464) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134423) (lf 117653516058668) (lf 14430134423) (lf 14430134423)) (node (lf 8121147495) (lf 882810541465698342) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 1116999920173121560) (lf 108863999836230) (lf 14698111123)) (node (lf 68723570860085) (lf 927825091357048856) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 9150503893848021368884) (lf 1827035) (lf 1827035)) (node (lf 16980599005) (lf 127556168122472) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 6936723444023752441864) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 1116999921649516590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 7896125283639350624284) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 9150512914241415659596) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745222795) (lf 3162451) (lf 909808493958610964) (lf 11745222795)) (node (lf 16107552912) (lf 963882483530252364) (lf 16107552912) (lf 16107552912)) (node (lf 7583965263) (lf 138551887888424) (lf 7583965263) (lf 7583965263)) (node (lf 1974505) (lf 882810540257738772) (lf 1974505) (lf 1974505))) (node (node (lf 5838675991) (lf 107212047671312) (lf 9002857875967457067046) (lf 5838675991)) (node (lf 100617327796375) (lf 1080973871396290576) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711753881) (lf 1117004865827602476) (lf 16711753881) (lf 16711753881)) (node (lf 70926621122665) (lf 1004400584847409194) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537361557) (lf 927848736091652124) (lf 909830484191166524) (lf 10537361557)) (node (lf 139100906021045) (lf 8855364980474223640600) (lf 139100906021045) (lf 139100906021045)) (node (lf 843843) (lf 1080973873946427446) (lf 843843) (lf 843843)) (node (lf 974959) (lf 1098983325056270396) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1138821) (lf 8658067569) (lf 1004418178912763974) (lf 1138821)) (node (lf 516111) (lf 119857706909736) (lf 516111) (lf 516111)) (node (lf 1441222253865320480) (lf 1134992876326158364) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 8929278100447367282850) (lf 9298077849736501100602) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3440943) (lf 846751502105542664) (lf 900799099506311300)) (node (lf 1035923583015338118) (lf 927841589735833654) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455051) (lf 112155286667304) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 122609103093823) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570224147) (lf 3473761) (lf 801730898994544676) (lf 5570224147)) (node (lf 33538661834789) (lf 1117024662070427760) (lf 33538661834789) (lf 33538661834789)) (node (lf 133605361377491) (lf 918829986595848236) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867123) (lf 105015709827108) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1261025489527668744) (lf 918823943845543952) (lf 846777896961278002) (lf 1261025489527668744)) (node (lf 33539064487979) (lf 810731499300388888) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 6863008549512073887796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 1004410480989077554) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 127556167467088) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 13423108140) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13758963909) (lf 6862999529118679597084) (lf 13758963909) (lf 13758963909)) (node (lf 15369543845) (lf 981897974504865856) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3350935) (lf 8560027921910960783380) (lf 11476885643)) (node (lf 90068884532267569981440010) (lf 13423108160) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495245659191222340) (lf 927840484519739432) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 7584211051) (lf 860290892048072712) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944596496389) (lf 3441009) (lf 9002857874867945439268) (lf 15944596496389)) (node (lf 134702859460787) (lf 79169132494864) (lf 134702859460787) (lf 134702859460787)) (node (lf 14832672917) (lf 918834384642424876) (lf 14832672917) (lf 14832672917)) (node (lf 16980582645) (lf 1044940127917113380) (lf 16980582645) (lf 16980582645))) (node (node (lf 1269787) (lf 878300893584719896) (lf 9003056040948131495986) (lf 1269787)) (node (lf 7010609527555859234970) (lf 810731500105793560) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492372788972978204) (lf 1135006070465888308) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2072701) (lf 122608701341764) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543577607) (lf 3326229) (lf 828743704423596040) (lf 1543577607)) (node (lf 303139) (lf 107214061174830) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 109961632284700) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1117005970708299854) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3260743) (lf 891813891221798932) (lf 1171471)) (node (lf 11142328850567594852366) (lf 112163609403468) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920481182758551566) (lf 112155286831144) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8855513644349823500462) (lf 860277698713649172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339658901) (lf 3219847) (lf 6936777503711955402790) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 8855247882485865283600) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 138546787123244) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 1004413778718703654) (lf 16712130803) (lf 16712130803))) (node (node (lf 8043618171440365453450) (lf 107212853051420) (lf 120958627840080) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 927851484602286104) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241787937) (lf 9150512901047276126260) (lf 6241787937) (lf 6241787937)) (node (lf 17249050845) (lf 882810542942093372) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 8117315064743311228936) (lf 7305658333200028598407)) (node (lf 125355399856260) (lf 98966985769012) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490495625) (lf 9298077833243826683932) (lf 13490495625) (lf 13490495625)) (node (lf 136905372803273) (lf 8855419052257054507084) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13892968591) (lf 3342675) (lf 9003001981259928535060) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 963883580894396494) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436448785) (lf 1080976068271767592) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 909832138022010900) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893319) (lf 112163272884259) (lf 8560181054193896308774) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 7896125277042280857616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978131) (lf 1135020364117164076) (lf 67626206978131) (lf 67626206978131)) (node (lf 1693423836756607080) (lf 1004406082405629994) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10805813397) (lf 1080953531236483100) (lf 1044938474622943292) (lf 10805813397)) (node (lf 138551150198964) (lf 8855401009271242670104) (lf 138551150198964) (lf 138551150198964)) (node (lf 106994141370981130044981282) (lf 8043699250522946633782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 909834881834975295) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138823) (lf 1056889) (lf 1044957722384859206) (lf 1138823)) (node (lf 1319055) (lf 138549404860456) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 837755296490553372) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 113263120072768) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3227955) (lf 7453367386077380771848) (lf 1138699)) (node (lf 57727112241189) (lf 1080971125167358006) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478226456770) (lf 131948911886376) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980467917) (lf 860268901815189512) (lf 16980467917) (lf 16980467917))) (node (node (lf 10403094675) (lf 3162467) (lf 882806693040783396) (lf 10403094675)) (node (lf 64324987412517) (lf 684626312492679184) (lf 64324987412517) (lf 64324987412517)) (node (lf 2007251) (lf 98960341893164) (lf 2007251) (lf 2007251)) (node (lf 66528306044981) (lf 882810541331480612) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10268893321) (lf 981874338628845584) (lf 846774591849726002) (lf 10268893321)) (node (lf 94905178124558541550665754) (lf 1080947480969150488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 900822192135553076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266907) (lf 122607492530226) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 990907379560972370) (lf 4630814725)) (node (lf 4362346525) (lf 117660831105068) (lf 4362346525) (lf 4362346525)) (node (lf 8412634141899923931268) (lf 7600869292068403839004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 1135026961187029056) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758505099) (lf 3473729) (lf 9002758786880050085908) (lf 13758505099)) (node (lf 1053944579064422562) (lf 113260637044800) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832738507) (lf 1116991671687872552) (lf 14832738507) (lf 14832738507)) (node (lf 7449960527) (lf 891817738707189768) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182728842672787832836) (lf 3539313) (lf 9002902910864219226148) (lf 10182728842672787832836)) (node (lf 103916265447573) (lf 981863889644093456) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003847) (lf 109963645501484) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114357) (lf 860280998456541222) (lf 16712114357) (lf 16712114357))) (node (node (lf 6107127827) (lf 918823944382414872) (lf 103366441697340) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 8043591147639215128600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766861) (lf 981894682009878580) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727329235005) (lf 122609103994954) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4764852231) (lf 3473689) (lf 828752500516749320) (lf 4764852231)) (node (lf 1351843) (lf 927837191689322542) (lf 1351843) (lf 1351843)) (node (lf 8486466157489772093634) (lf 1080949679992602652) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66527500754985) (lf 1080983770759037018) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5301723147) (lf 3195211) (lf 1044936278552674324) (lf 5301723147)) (node (lf 16040452267) (lf 117661167542358) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998051014) (lf 131948912050216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723048) (lf 860280997248581652) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 99516339626117) (lf 3506557) (lf 101166210482214) (lf 99516339626117)) (node (lf 11437512784544503578646) (lf 109960826978320) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040023) (lf 119860189937708) (lf 2040023) (lf 2040023)) (node (lf 16577880279) (lf 1004418176765280294) (lf 16577880279) (lf 16577880279))) (node (node (lf 51129505521685) (lf 878301993364799516) (lf 1044956072177893468) (lf 51129505521685)) (node (lf 68723839311917) (lf 1135017067461705752) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585337443753263136) (lf 9298140896832749518900) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 139104664395965) (lf 1004413780195098684) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 9002812823478508863496) (lf 22541666230281)) (node (lf 30239724216359) (lf 927840490224205876) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 8855419025868775440412) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117020816129425608) (lf 9298276018015710412876) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035389081661512728584) (lf 3490135) (lf 828753601907441700) (lf 10035389081661512728584)) (node (lf 133602945179827) (lf 1117005968225271886) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728595) (lf 1080977167783411752) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 990896931314827284) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 734172510832263184) (lf 9002812842170206535722) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 7896134284241535614992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072629275) (lf 6862999539014284247086) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775456441) (lf 1004413778987139114) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832345237) (lf 1135014318951071772) (lf 9003056046445689634876) (lf 14832345237)) (node (lf 1564735) (lf 85764860084252) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 109963645550650) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 122608700489796) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 155653) (lf 2023615) (lf 1044942878508122180) (lf 155653)) (node (lf 270359) (lf 13086752808) (lf 9003056050843736145988) (lf 270359)) (node (lf 1564859) (lf 109961632088092) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 918844287629230138) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432583) (lf 3375405) (lf 101164197216264) (lf 84122371432583)) (node (lf 88859811120682653817520134) (lf 1116991674574110772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829174300683) (lf 9298275991627431346204) (lf 58829174300683) (lf 58829174300683)) (node (lf 1958123) (lf 9150666044325327929434) (lf 1958123) (lf 1958123))) (node (node (lf 1187977) (lf 3490139) (lf 9002758795676143108132) (lf 1187977)) (node (lf 133603213631667) (lf 1080981571400237142) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512451469747699730) (lf 1117012562409111592) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880275) (lf 1099000914557960212) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 810737552788455440) (lf 1044936280029069354) (lf 1253401)) (node (lf 101717040857240) (lf 6641530511643681980440) (lf 101717040857240) (lf 101717040857240)) (node (lf 138003542139083) (lf 1135002771931004974) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238713) (lf 1044957720505810986) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335435) (lf 17249050873) (lf 1044946177043005514) (lf 1335435)) (node (lf 1564827) (lf 107214463729708) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 963856087935975452) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 927853678659469376) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033517067) (lf 3506487) (lf 8560280116893024223240) (lf 5033517067)) (node (lf 25841543503883) (lf 918836589504331834) (lf 25841543503883) (lf 25841543503883)) (node (lf 1679437) (lf 109962840096808) (lf 1679437) (lf 1679437)) (node (lf 1135039063198040268) (lf 1004393985495842824) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 12013756563) (lf 3342691) (lf 7231970443788607258660) (lf 12013756563)) (node (lf 64324987297813) (lf 702640711002193936) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810629) (lf 981883680853491756) (lf 1810629) (lf 1810629)) (node (lf 139104933028083) (lf 1004413778584485924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268876937) (lf 1135014318145765392) (lf 9002893911361545863218) (lf 10268876937)) (node (lf 103916399583387) (lf 109961363685400) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605901) (lf 9297996781644673400884) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980598971) (lf 1044940128856637490) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1220741) (lf 3375377) (lf 1044957723861254236) (lf 1220741)) (node (lf 4362346513) (lf 136352529055788) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 837755296893321244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 981896882375311436) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758603397) (lf 3195205) (lf 7231925398996240449556) (lf 13758603397)) (node (lf 1351112876580225060) (lf 131952334995520) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 44535523139655) (lf 109963645501480) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 122604673957896) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321931657363) (lf 3252619) (lf 8560235096289913225252) (lf 86321931657363)) (node (lf 103915996881045) (lf 79169132527632) (lf 103915996881045) (lf 103915996881045)) (node (lf 1540295949585793046) (lf 13422297132) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 9298276040563618513076) (lf 122607895887910) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12550643867) (lf 963877532842246168) (lf 107764488208452) (lf 12550643867)) (node (lf 68723839311931) (lf 7600878297068635340824) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353181) (lf 7896125296833490157620) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025498824769596) (lf 120959098355804) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 11208302727) (lf 3522845) (lf 8117306057544056471560) (lf 11208302727)) (node (lf 29140078370853) (lf 1080959579020197934) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512069) (lf 1080973872201596956) (lf 13490512069) (lf 13490512069)) (node (lf 13282196222757368004648) (lf 7896134317226884448332) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9731956871) (lf 3457359) (lf 9002857866071852417044) (lf 9731956871)) (node (lf 1425552) (lf 138551888207996) (lf 1425552) (lf 1425552)) (node (lf 5436465229) (lf 119860189937704) (lf 5436465229) (lf 5436465229)) (node (lf 16175194345) (lf 122607895740436) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237015) (lf 3441023) (lf 846767994779959334) (lf 1237015)) (node (lf 101717107859607) (lf 927851484065415184) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040009) (lf 963882476215304236) (lf 2040009) (lf 2040009)) (node (lf 9150697582724241866934) (lf 1098983323579875366) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164998020239958042) (lf 109964250284060) (lf 8117450201319434911804) (lf 10478164998020239958042)) (node (lf 68723570745373) (lf 9150503878454858579992) (lf 68723570745373) (lf 68723570745373)) (node (lf 827459) (lf 918844287360794678) (lf 827459) (lf 827459)) (node (lf 1056879) (lf 1004423675799896124) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 286739) (lf 9445859000902036996286) (lf 1004413780866187334) (lf 286739)) (node (lf 516123) (lf 113260637044776) (lf 1044946171204337738) (lf 516123)) (node (lf 1441222253865320508) (lf 981870486713860124) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1990851) (lf 1135017069743407162) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 3506477) (lf 7231970428395444469768) (lf 110511187435657)) (node (lf 127005875298439) (lf 107214598045750) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291179273090748661770) (lf 102258474057768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 122606687084582) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812111379) (lf 3375457) (lf 6936777502612443775012) (lf 1812111379)) (node (lf 8929061900174174208146) (lf 1080983770423492698) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16309248211) (lf 837765192095219756) (lf 16309248211) (lf 16309248211)) (node (lf 16309182643) (lf 1004396186398179364) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261025489527685140) (lf 107212047908880) (lf 8560136020396645777450) (lf 1261025489527685140)) (node (lf 136351858475160) (lf 9150287705672744402968) (lf 136351858475160) (lf 136351858475160)) (node (lf 120410684874907) (lf 1135017068938100782) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018041) (lf 860290894866645042) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 122609640030288) (lf 7158066364012550996100)) (node (lf 1826967) (lf 10939269164) (lf 1826967) (lf 1826967)) (node (lf 11953940561512599404548) (lf 1134992876326191132) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876165) (lf 1117004865827602496) (lf 1876165) (lf 1876165))) (node (node (lf 1663115) (lf 3506491) (lf 7231862348601457147924) (lf 1663115)) (node (lf 90068884532267570048622626) (lf 1080966176089964602) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132727140421) (lf 98960341893160) (lf 51132727140421) (lf 51132727140421)) (node (lf 138554170441932) (lf 1004400582565707784) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 1220629) (lf 3342697) (lf 7748479277853414228004) (lf 1220629)) (node (lf 101716973740181) (lf 79167790317584) (lf 101716973740181) (lf 101716973740181)) (node (lf 1613973) (lf 837769590141796396) (lf 1613973) (lf 1613973)) (node (lf 139104664576181) (lf 1004418176631062564) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416458905) (lf 107212584615960) (lf 1044932977064804402) (lf 12416458905)) (node (lf 138001260109995) (lf 981868287690637336) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 981883680853590068) (lf 6241755165) (lf 6241755165)) (node (lf 16846250171) (lf 105015978426428) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3178773) (lf 1099005867393450088) (lf 13221798021)) (node (lf 10805813393) (lf 878300895061114926) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 8855274910680699322396) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 963883583377424462) (lf 16040911047) (lf 16040911047))) (node (node (lf 112160656195722) (lf 3162439) (lf 9002812830075578630164) (lf 112160656195722)) (node (lf 1433647) (lf 138546787147840) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 1116994970222805032) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 1044957718224109576) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312403) (lf 3506553) (lf 6936741474914936373286) (lf 10537312403)) (node (lf 9002857885867424759956) (lf 900815592649768976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650887) (lf 119852807749676) (lf 16577650887) (lf 16577650887)) (node (lf 8121147479) (lf 1004410480183771174) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627467) (lf 1135014318682636312) (lf 1044943977549987910) (lf 12550627467)) (node (lf 33539064438813) (lf 963853888912883736) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 9298077846437966217268) (lf 1827031) (lf 1827031)) (node (lf 16980598973) (lf 127558315606120) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 7231871349203642138632) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 1135002774548742190) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512009) (lf 8043699236229295472668) (lf 13490512009) (lf 13490512009)) (node (lf 132506789404873) (lf 8043744298613848326220) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892706443) (lf 3227987) (lf 9002920916466635718676) (lf 13892706443)) (node (lf 16107552912) (lf 981896882039767116) (lf 16107552912) (lf 16107552912)) (node (lf 5436465169) (lf 927853678659469352) (lf 5436465169) (lf 5436465169)) (node (lf 2105585) (lf 1004410478975811604) (lf 2105585) (lf 2105585))) (node (node (lf 5838659591) (lf 107212852977692) (lf 7453367402570055188518) (lf 5838659591)) (node (lf 135801968418983) (lf 1117002668415320080) (lf 135801968418983) (lf 135801968418983)) (node (lf 136353804779672) (lf 1135019264605519916) (lf 136353804779672) (lf 136353804779672)) (node (lf 1693423836756623476) (lf 105015709876266) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 103914386186389) (lf 963877533110681628) (lf 8117477222917199183932) (lf 103914386186389)) (node (lf 139100906021021) (lf 9150512885654113337368) (lf 139100906021021) (lf 139100906021021)) (node (lf 843811) (lf 1135017069474971702) (lf 843811) (lf 843811)) (node (lf 14093889000144529899582) (lf 1099000917242314812) (lf 14093889000144529899582) (lf 14093889000144529899582))))) (node (node (node (node (lf 1204357) (lf 1056893) (lf 990900782491205702) (lf 1204357)) (node (lf 10551816850932691550222) (lf 131952334995496) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1597507) (lf 783712100156801052) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 9298140900131284402234) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 3457327) (lf 8117414143935113560072) (lf 900803497552822404)) (node (lf 1035927981061849222) (lf 963870386754863158) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 113254932512808) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 14965932095) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570256915) (lf 3490145) (lf 8560090981101837107236) (lf 5570256915)) (node (lf 33538661834773) (lf 1135039060579942512) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 1116988373152940076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159669) (lf 122607895871524) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 101715094462613) (lf 927831143100301328) (lf 101167015788594) (lf 101715094462613)) (node (lf 33539064422427) (lf 83567179005976) (lf 33539064422427) (lf 33539064422427)) (node (lf 8191345281055680184474) (lf 819754092523339828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 1004411580500721714) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 127558314950736) (lf 4630585349)) (node (lf 1318945) (lf 13423370284) (lf 1318945) (lf 1318945)) (node (lf 15369576645) (lf 810733699129049116) (lf 15369576645) (lf 15369576645)) (node (lf 1892455) (lf 1080977167783411776) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3375425) (lf 9002749779680795328532) (lf 13624369291)) (node (lf 102816082649227) (lf 13423370304) (lf 102816082649227) (lf 102816082649227)) (node (lf 13758980293) (lf 963869282075574312) (lf 13758980293) (lf 13758980293)) (node (lf 7584211047) (lf 1004406080123928584) (lf 7584211047) (lf 7584211047))) (node (node (lf 29139004497941) (lf 3457393) (lf 7453367401470543560740) (lf 29139004497941)) (node (lf 134702322573477) (lf 109960826781712) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443285653) (lf 963870381587218476) (lf 16443285653) (lf 16443285653)) (node (lf 139104933028021) (lf 1044957720103157796) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1946378251) (lf 878301993096364056) (lf 882808893406216252) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 900818891721572376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853197) (lf 918844287226576948) (lf 14832853197) (lf 14832853197)) (node (lf 68727732084829) (lf 108864470450246) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 2617319431) (lf 3375385) (lf 6936642379230459625480) (lf 2617319431)) (node (lf 319523) (lf 109962841055278) (lf 319523) (lf 319523)) (node (lf 118211393151111) (lf 918820090991345692) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 1135020369217814606) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 3293511) (lf 909828289731313684) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 113263120072739) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920481182758518798) (lf 113254932676648) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1974385) (lf 1004392886789505044) (lf 1974385) (lf 1974385))) (node (node (lf 10537345173) (lf 3375485) (lf 9002812839971183280166) (lf 10537345173)) (node (lf 1499191) (lf 9150395787665754980368) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 112163608428588) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 105014501179430) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 783715955829489692) (lf 127555697705040) (lf 1286173)) (node (lf 35738221977629) (lf 963880281621315608) (lf 35738221977629) (lf 35738221977629)) (node (lf 193522637176912) (lf 9298086853637220974644) (lf 193522637176912) (lf 193522637176912)) (node (lf 17249050813) (lf 1004410481660166204) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1122313) (lf 3309861) (lf 6936741458422261956616) (lf 1122313)) (node (lf 1026919682161262724) (lf 107214463828020) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012041) (lf 8043708243428550230044) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579048063176) (lf 9150566957436944203852) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 3359063) (lf 9003056024455457079316) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 963883583041880142) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843418129) (lf 1117004865827602472) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986896979) (lf 1004413777510744084) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282175639) (lf 117660831105059) (lf 8560199068592405823526) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 8043699229632225706000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278171) (lf 1135024762163740716) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130805) (lf 882810541734133802) (lf 16712130805) (lf 16712130805))) (node (node (lf 12684894365) (lf 1080971123422527516) (lf 1098981670956695612) (lf 12684894365)) (node (lf 1135011022429913244) (lf 9298122867041077215256) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1892581) (lf 8855401025763917086774) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 909834889686761540) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1204359) (lf 8658034753) (lf 1099000917913403462) (lf 1204359)) (node (lf 1564833) (lf 95668450738220) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 85766202294300) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 119860189937728) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 3309875) (lf 8560172030501967134728) (lf 2885804043)) (node (lf 57727112241161) (lf 1135014320695902262) (lf 57727112241161) (lf 57727112241161)) (node (lf 8043708269824413548682) (lf 136347495268392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980517093) (lf 1004384089891045384) (lf 16980517093) (lf 16980517093))) (node (node (lf 12013707411) (lf 3195235) (lf 101166076264484) (lf 12013707411)) (node (lf 64324987412501) (lf 7526956208386795044880) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728661) (lf 109963242799148) (lf 1728661) (lf 1728661)) (node (lf 13724936103172250681444) (lf 1004410480049553444) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12416393367) (lf 981891930814890000) (lf 8117414167024857743410) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 1116976278524985368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 7527109350565335220276) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 945860937054306354) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1122437) (lf 3178761) (lf 1004423677276291154) (lf 1122437)) (node (lf 270365) (lf 119857706909740) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 7896017197248293535772) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1117024657037197376) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758603403) (lf 3506497) (lf 828755799856988180) (lf 13758603403)) (node (lf 1053937981793255562) (lf 113262784528448) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1679563) (lf 1135006070465789992) (lf 1679563) (lf 1679563)) (node (lf 7449960495) (lf 1004411577682149384) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182836931263069331474) (lf 3178869) (lf 8560199067492894195748) (lf 10182836931263069331474)) (node (lf 134702859493557) (lf 1080943082922639376) (lf 134702859493557) (lf 134702859493557)) (node (lf 47834326425623) (lf 918836583665713196) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549861) (lf 1004396186532397094) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644171) (lf 918841536568459288) (lf 990895284463304764) (lf 3959644171)) (node (lf 1548349) (lf 8855247886883911794712) (lf 1548349) (lf 1548349)) (node (lf 121510733389981) (lf 1080973873812209716) (lf 121510733389981) (lf 121510733389981)) (node (lf 14020102025499227619420) (lf 12819300432) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4764917767) (lf 3490073) (lf 6936714436824497684488) (lf 4764917767)) (node (lf 1368227) (lf 963865988708352046) (lf 1368227) (lf 1368227)) (node (lf 7896134315035445444742) (lf 1134992876326354972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 1135026966287581274) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3154239495) (lf 3244363) (lf 1098979474081218580) (lf 3154239495)) (node (lf 11745419407) (lf 119860190797914) (lf 11745419407) (lf 11745419407)) (node (lf 999912930287337614) (lf 136347495432232) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657386792662138960) (lf 1004396185324437524) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10537312389) (lf 3539325) (lf 990893084232089638) (lf 10537312389)) (node (lf 11437512784544503480342) (lf 918813493921579024) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1761433) (lf 131954818023468) (lf 1761433) (lf 1761433)) (node (lf 16577880247) (lf 990896932522786854) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569877) (lf 837759151358033948) (lf 1098999267706437724) (lf 51131384569877)) (node (lf 68723839311901) (lf 7600977376260437671960) (lf 68723839311901) (lf 68723839311901)) (node (lf 193522637078560) (lf 9150666023434607001652) (lf 193522637078560) (lf 193522637078560)) (node (lf 16980353213) (lf 122608163618876) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 9739988966106397196292) (lf 3326247) (lf 846777894142705672) (lf 9739988966106397196292)) (node (lf 30239724199943) (lf 927848737702264884) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829174317131) (lf 9150566931048665137180) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621465800) (lf 9150666037728258162766) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1225023081257508872) (lf 3539287) (lf 6936723459416915230756) (lf 1225023081257508872)) (node (lf 102816485367955) (lf 1117005970372755534) (lf 102816485367955) (lf 102816485367955)) (node (lf 63228026216531) (lf 1117005965339246632) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 1004423673115541524) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 878287698908119056) (lf 846777896424407082) (lf 12282159239)) (node (lf 101717107974297) (lf 8855364976076177129488) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765696388745191374922) (lf 810743594733699118) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16712130745) (lf 122606955659306) (lf 16712130745) (lf 16712130745))) (node (node (lf 121508719730837) (lf 10939105320) (lf 7453376426261984362564) (lf 121508719730837)) (node (lf 532543) (lf 783712100156768284) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 918836583665762362) (lf 1876131) (lf 1876131)) (node (lf 2056415) (lf 945863686705791044) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 286725) (lf 1958111) (lf 1044957722250641476) (lf 286725)) (node (lf 270351) (lf 13423108136) (lf 909835981749305414) (lf 270351)) (node (lf 1564855) (lf 918820090991149084) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 927851486883987514) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499207) (lf 3391789) (lf 990893082218823688) (lf 110510650499207)) (node (lf 100617059360903) (lf 1116999922052169780) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979607051) (lf 95660598984744) (lf 58829979607051) (lf 58829979607051)) (node (lf 2056427) (lf 9298239996915272777818) (lf 2056427) (lf 2056427))) (node (node (lf 1319057) (lf 3539291) (lf 6936741473815424745508) (lf 1319057)) (node (lf 6863008549520194945170) (lf 1117010368419266646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512453668770955282) (lf 1135026961187029032) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880243) (lf 860278799299035172) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 878300893047848976) (lf 7231970447087142141994) (lf 13745439023113)) (node (lf 136351858475188) (lf 702645109048705048) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510733373595) (lf 918844286823923758) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114361) (lf 1099000916034355242) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597579) (lf 17249050865) (lf 1044957722653294666) (lf 1597579)) (node (lf 1826971) (lf 107214597963820) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 981870486713892892) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 963882476215304256) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171595) (lf 3359035) (lf 6567779561946705330196) (lf 1171595)) (node (lf 58827026571307) (lf 927843788759089210) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921925) (lf 918829986595848232) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554573144292) (lf 860280996443275272) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 14161240211) (lf 3178857) (lf 7305757420083579682852) (lf 14161240211)) (node (lf 11363716799950764670996) (lf 900805697044971536) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 2007261) (lf 1080962874132037676) (lf 2007261) (lf 2007261)) (node (lf 16712114419) (lf 105014366961700) (lf 16712114419) (lf 16712114419))) (node (node (lf 12416393365) (lf 878287699444989976) (lf 9002902918560800620594) (lf 12416393365)) (node (lf 138001394393259) (lf 918817891967926296) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398229021) (lf 109963242897460) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315739) (lf 1044957721042681906) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1351813) (lf 3457297) (lf 1098999268176199772) (lf 1351813)) (node (lf 270353) (lf 138549404860460) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 900822190524940316) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 1080976074177642572) (lf 16577798375) (lf 16577798375))) (node (node (lf 85771571773572) (lf 3260741) (lf 7305712375291212873748) (lf 85771571773572)) (node (lf 164929764409380) (lf 131954482479168) (lf 164929764409380) (lf 164929764409380)) (node (lf 61028331806795) (lf 918836583665713192) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194287) (lf 1004418174752014344) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516071190675) (lf 3375481) (lf 8560280132286187012132) (lf 99516071190675)) (node (lf 134702859460773) (lf 109960826814480) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419007622332438) (lf 112155286831148) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023543) (lf 860290894061338662) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 981891931351760920) (lf 990899682509815876) (lf 14698127515)) (node (lf 33539064504365) (lf 109961363849240) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053652125) (lf 8043699249423435006004) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599029) (lf 122610311954524) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 9002749773083725561864) (lf 13355786375)) (node (lf 88253503491431971867082756) (lf 1080971124630487086) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 1135017067730141212) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044840) (lf 8043708269816829296716) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11745239183) (lf 3490127) (lf 9002893894868871446548) (lf 11745239183)) (node (lf 1966254) (lf 138551888470140) (lf 1966254) (lf 1966254)) (node (lf 62127843434573) (lf 131954818023464) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974511) (lf 860290892853379092) (lf 1974511) (lf 1974511))) (node (node (lf 1677910035) (lf 3506559) (lf 8117414160427787976742) (lf 1677910035)) (node (lf 135802102669479) (lf 963880281084444688) (lf 135802102669479) (lf 135802102669479)) (node (lf 1646745) (lf 981896874993221676) (lf 1646745) (lf 1646745)) (node (lf 2039929) (lf 1099000915765919782) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038606868) (lf 918841536836894748) (lf 8560172059089269456956) (lf 10478164998020038606868)) (node (lf 95509714830349899516968988) (lf 9298077831044803428376) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 876647) (lf 927851486615552054) (lf 876647) (lf 876647)) (node (lf 1007735) (lf 1044940129527726140) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105473) (lf 122608834707526) (lf 77978150488493595035746308)) (node (lf 188431) (lf 117658683621416) (lf 1098989367538090058) (lf 188431)) (node (lf 11806492703664705601568) (lf 1080949679992406044) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990819) (lf 7896125300132025040954) (lf 1990819) (lf 1990819))) (node (node (lf 684626317392527492) (lf 3359023) (lf 7305757404690416893960) (lf 684626317392527492)) (node (lf 819750800901554310) (lf 109964250497078) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233316286277107722) (lf 4295327784) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 122608700391487) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3408225) (lf 7231925407792333471780) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1117012567442522202) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698569875) (lf 95661806960684) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056519836713138) (lf 860285396368900132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261021641035644936) (lf 109962102702096) (lf 7453367404769078444074) (lf 1261021641035644936)) (node (lf 136351858458776) (lf 9297861658262689251352) (lf 136351858458776) (lf 136351858458776)) (node (lf 138003407855771) (lf 7896125293534955274286) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712016057) (lf 1004406082942500914) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1089541) (lf 3187075) (lf 120959097602128) (lf 1089541)) (node (lf 1564815) (lf 4496818220) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 7527055294175667142684) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876133) (lf 1135019264605519936) (lf 1876133) (lf 1876133))) (node (node (lf 11476787339) (lf 3522875) (lf 7305649324896429572116) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 1135009371618508858) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249052440094493458500) (lf 109963242799144) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 138554573095116) (lf 105015709597704) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 15944596496403) (lf 3285391) (lf 8117414159328276348964) (lf 15944596496403)) (node (lf 134702591025331) (lf 810727101253877776) (lf 134702591025331) (lf 134702591025331)) (node (lf 2007189) (lf 100059853537324) (lf 2007189) (lf 2007189)) (node (lf 16443662517) (lf 990896932388569124) (lf 16443662517) (lf 16443662517))) (node (node (lf 12416393353) (lf 783715955561054232) (lf 1098976173398556722) (lf 12416393353)) (node (lf 138001260109979) (lf 1134990677302935576) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369885) (lf 1080962874132135988) (lf 8389369885) (lf 8389369885)) (node (lf 16846119099) (lf 122608164470844) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3277077) (lf 6051198663690790535176) (lf 1105927)) (node (lf 10805780625) (lf 837765199141748782) (lf 10805780625) (lf 10805780625)) (node (lf 118210990497927) (lf 9150422815860589019164) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 981897981886939214) (lf 16040911015) (lf 16040911015))) (node (node (lf 112160656146564) (lf 3211591) (lf 846777894948012052) (lf 112160656146564)) (node (lf 61026049810471) (lf 138551552344128) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 1135009369000722472) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 1098983321566609416) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147925139) (lf 3539321) (lf 8560054953404329705510) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 900818891184701456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 131948912050220) (lf 14430036119) (lf 14430036119)) (node (lf 8121147447) (lf 1004411579695415334) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111115) (lf 89620666974236) (lf 111063023091786) (lf 14698111115)) (node (lf 68723570860077) (lf 1080947480969347096) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 7896134304032744914996) (lf 1827023) (lf 1827023)) (node (lf 17249050869) (lf 134153237889140) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 7453232278088559411208) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 1135014320159031342) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147913) (lf 8855355975473992138780) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915977) (lf 9150548943038434689100) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11745222791) (lf 3277139) (lf 1044916484390387732) (lf 11745222791)) (node (lf 1966224) (lf 1117004870861127756) (lf 1966224) (lf 1966224)) (node (lf 62127843434513) (lf 963882476215304232) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 891817739512496148) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 107214463729699) (lf 882796791798988838) (lf 5838921751)) (node (lf 135801968418967) (lf 1135017066924834832) (lf 135801968418967) (lf 135801968418967)) (node (lf 1794139) (lf 963883575726948396) (lf 1794139) (lf 1794139)) (node (lf 1693419988264583272) (lf 122607895920682) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12684861595) (lf 981874339434151964) (lf 8560199080687033729084) (lf 12684861595)) (node (lf 139100905971869) (lf 9298086838244058185752) (lf 139100905971869) (lf 139100905971869)) (node (lf 942187) (lf 7600977392753112088630) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 891820491177246788) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1335429) (lf 8658067521) (lf 1004423676470984774) (lf 1335429)) (node (lf 1319067) (lf 136350381572136) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 810733698323677212) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 9298276008120105762874) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803498022609030) (lf 3506479) (lf 8560136001704948105224) (lf 900803498022609030)) (node (lf 8486322024707295297670) (lf 963877534855512118) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 117653515894824) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517099) (lf 127558314950719) (lf 16980517099) (lf 16980517099))) (node (node (lf 5570453523) (lf 3514795) (lf 9002812838871671652388) (lf 5570453523)) (node (lf 64325524299827) (lf 1135043458626453624) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810643) (lf 819754091852234796) (lf 1810643) (lf 1810643)) (node (lf 68727597867109) (lf 860290893927120932) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893333) (lf 927848735286345744) (lf 1044936280565940274) (lf 10268893333)) (node (lf 67624059232299) (lf 109961363652632) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675162) (lf 9297978767246163886132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 1004413779524010034) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 134153237332048) (lf 2483200005)) (node (lf 2214830105) (lf 112161125400620) (lf 2214830105) (lf 2214830105)) (node (lf 13490495621) (lf 900818891990007836) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 1117005965339246656) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3408193) (lf 828753600833699860) (lf 13624500363)) (node (lf 129205167055019) (lf 112161125400640) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758980293) (lf 981883680853491752) (lf 13758980293) (lf 13758980293)) (node (lf 7584211023) (lf 882810539452432392) (lf 7584211023) (lf 7584211023))) (node (node (lf 29138736029701) (lf 3482023) (lf 8560172045895129923620) (lf 29138736029701)) (node (lf 134702322573461) (lf 918813493921382416) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269451923604) (lf 1135007169977434156) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114405) (lf 1098983323445657636) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959660571) (lf 107212584779800) (lf 891816092660973628) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 7527082313574408159256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353243) (lf 927851486481334324) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084797) (lf 122608835559494) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4764803079) (lf 3408153) (lf 9002677715489687502856) (lf 4764803079)) (node (lf 352291) (lf 109964250431534) (lf 352291) (lf 352291)) (node (lf 127007486173319) (lf 927827290380304412) (lf 127007486173319) (lf 127007486173319)) (node (lf 9076870068535266164902) (lf 981902379933450326) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301739535) (lf 3342663) (lf 101165002522644) (lf 5301739535)) (node (lf 11745452199) (lf 113263120769102) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717255) (lf 117653516058664) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913489) (lf 860278798225293332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876933) (lf 3391869) (lf 846777896155971622) (lf 10268876933)) (node (lf 65424633258023) (lf 900819990696345616) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 113263120072748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 122606687223846) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 878297595318222876) (lf 134152767570000) (lf 33537051025429)) (node (lf 68723839311925) (lf 981894680130830360) (lf 68723839311925) (lf 68723839311925)) (node (lf 193520221159456) (lf 9150548929844295155764) (lf 193520221159456) (lf 193520221159456)) (node (lf 16980549853) (lf 891817742196850748) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 22541666164743) (lf 3326245) (lf 765686708812726280) (lf 22541666164743)) (node (lf 1026919682161262724) (lf 109964250480692) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044945627757707400) (lf 9298086840443081441308) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465828) (lf 9298140910026889052236) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1224996691971784712) (lf 3408215) (lf 6272640672762163413028) (lf 1224996691971784712)) (node (lf 102816619602099) (lf 981897979403911246) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 1135019264605519912) (lf 7583965201) (lf 7583965201)) (node (lf 8255332435) (lf 122605479264276) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429659287) (lf 119859854393379) (lf 1044926379995037734) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 8855355968876922372112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 1135026961187029036) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554745) (lf 1004410480452206634) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14832378013) (lf 1116999920441557020) (lf 8560280145480326545468) (lf 14832378013)) (node (lf 138551150198940) (lf 9298140881439586730008) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925349) (lf 8855419040162426601526) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 1004413780731969604) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1335431) (lf 1056881) (lf 122609103142986) (lf 1335431)) (node (lf 1826977) (lf 98959536521251) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 109961632120860) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 131954818023488) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033287691) (lf 3424565) (lf 8560199052099731406856) (lf 5033287691)) (node (lf 57727112224777) (lf 102265520652346) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 138546786959400) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175112397) (lf 860277697908342792) (lf 16175112397) (lf 16175112397))) (node (node (lf 14161191059) (lf 3228003) (lf 990893084097871908) (lf 14161191059)) (node (lf 33538661720085) (lf 9297843639466133225488) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443482323) (lf 918833285130780716) (lf 16443482323) (lf 16443482323)) (node (lf 13724918087124272316468) (lf 891817740586237988) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101715631349909) (lf 1116982327450206224) (lf 8560136024794692288562) (lf 101715631349909)) (node (lf 103916399648939) (lf 810731499300421656) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869901) (lf 7600896326860307644468) (lf 6241869901) (lf 6241869901)) (node (lf 16980599027) (lf 1004418177570586674) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 1044950575089516626) (lf 10000343173)) (node (lf 2214797329) (lf 119859854393388) (lf 2214797329) (lf 2214797329)) (node (lf 56630687948871) (lf 8043591149838238384156) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927751) (lf 1135043453861691456) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537279621) (lf 3522881) (lf 9002776801278559600660) (lf 10537279621)) (node (lf 1053944578863022218) (lf 117660831105088) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679557) (lf 109963377033256) (lf 1679557) (lf 1679557)) (node (lf 7449731119) (lf 909832137216704520) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836929063844724740) (lf 3277173) (lf 990882084149657636) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 1116971880478474256) (lf 101716973625493) (lf 101716973625493)) (node (lf 1540295949585891398) (lf 927843783054671916) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 139104664461493) (lf 860285396503117862) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6107389979) (lf 927831143637172248) (lf 1044938479991849020) (lf 6107389979)) (node (lf 35738222026805) (lf 9150395792063801491480) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 1117002670831239220) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619388) (lf 14966784080) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 7231862342004387381256) (lf 4765048839)) (node (lf 1400995) (lf 963877534318641198) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 918844285615964188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 1117024662405972080) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301723143) (lf 3391821) (lf 846758099175309332) (lf 5301723143)) (node (lf 16040452263) (lf 131954818441328) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998050958) (lf 138546787123240) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723024) (lf 860285395295158292) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 12147990677) (lf 3359103) (lf 1044936279760633894) (lf 12147990677)) (node (lf 101717107957927) (lf 927820693310537744) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711868617) (lf 136352864600108) (lf 16711868617) (lf 16711868617)) (node (lf 16577781975) (lf 1004423674323501094) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799962132) (lf 878304192388087836) (lf 1099005864776204392) (lf 10478020867438799962132)) (node (lf 33538661785629) (lf 7896125281440327368728) (lf 33538661785629) (lf 33538661785629)) (node (lf 843877) (lf 9298276004821570879540) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 945860937725395004) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9740061023700435124228) (lf 3162411) (lf 882806691161735176) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 981891933230809140) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 9298140883638609985564) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621449416) (lf 8855419057754612645974) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9731956873) (lf 3359067) (lf 7305658340891777351716) (lf 9731956873)) (node (lf 133603213615283) (lf 1135020366734786638) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033618214931) (lf 1135020364117164072) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 1044940126843371540) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 89619861667856) (lf 882806693443436586) (lf 14429642887)) (node (lf 136901614297269) (lf 9298140877041540218896) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765696388745191374874) (lf 900818893197967406) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 17249018101) (lf 1004418177033715754) (lf 17249018101) (lf 17249018101))) (node (node (lf 14832607389) (lf 95668450738216) (lf 909834882237677636) (lf 14832607389)) (node (lf 516155) (lf 810733698323644444) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 927843783054721082) (lf 1925351) (lf 1925351)) (node (lf 2056383) (lf 1004418178778546244) (lf 2056383) (lf 2056383)))))))
set_option maxRecDepth 524288 in
private def p40896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136a270c5cf09c10dd6203837486f3101c1bc437b880e0dea1ddc40507750ed620283b4876710141d9429584ba0a52148c25d05210a5e12e8296857f097c15f430784c20c1a185c261061514562128514851f09741474461884211822abc5cd0aad0dce203837286ef101c1bb430f84c20c3a184c26106110c36130830c8583097c16044638842118a22fc42108bd116e210845a88bb108422e449f8846127a250c42309414dae36292268b37172c2cd45978b96165a2cac5cb0b2916662e58598a437108c90d534b88424d2a98fc62f254d4bfe12f92fe8c23184498f404d84b6013294bc261252d49c62039270a6d306349b3c91110b3252c42c42938caa0a4a9b2c039085d4d8e978842ea6c30444994535f8c021d129aec8a511f7245c47d48a39296228a9adc06904654d569aa871ea6b31c7c9abc42f26ab09d44a05353821e4ca216cc2d9015e0af29a8c85112814d3e34b869d0c254d360e79256a69701c432a8462a69309843d2879f061d4d1e07780eb005910be20b842ea68b00642fd8272a687180c01092c2a683208c2ec4b7189e22dc299fc7a30b7e1f7a99ec5f504e54cee311867a90cb2304432532584924c9299cc24f03614cde3d283b4a66b192c33d53338d861b043095331880e05d41b9532f922225264a58948a65b192c33b532b80ca00fc04752ef8c664bba994c417007204fc978842e943328644e5807b13414c9e413929d2622184a992c8230bb24c8e9559220a643108c34a8612a63f180c0108294876f10141db531d842e08840d848839166220a98dd30f049608841005319803200840475317803a023a98ac30f005a0ad40e683b8a627019414a53118ca6193c40642f384b20bca987c24b03614c363d283b6a53b209c94e530b8c5e09ca984c92b1083242c4205307807e069404a530584ba192c148530381aa0b521dcc40507714c0620287a507714bfe34a80b7057d09de12d8631066a09da97ec6190cc91b2e36786cb0c254bee30c842ea5eb095c05282b09193096c97a427592162322026c633009a09d297cd263027d2146485885084e3011c13852f784c205cc09082950c020c2a97ac04704ed4bce31587d90e894bc646588539166214a977c04d04e54bb62ff86010f614bae2fb85f90f6148a632a9228a5d3188c32580d0a5cf1ffc3fd87f905120dec11482e0a5cb1ffc3fd828b05c14b8e35c883a882320541fe824907b61042207c817081d4b8640f84f70bb54b7e068882510191e2e21085cf0b9a118a3bdc77b0f16203296ec2e1016203cc24f52db814a0aba44cc95111314b66094851486b710041ad442d806a10b403e883f907e2312951c3fd25454b5e01a842ca5ab108403580f308c50a4e12e807105be0a4a969c35f24514b46056849ca59f071c0e1849ca59b17340bd802d038208ca5b8c4f709d62dc2965c8b5111f258444752c98bb64b1e0f092c5921e21864ac886081a31e843cf8612819b033400980d0a587097414952c1815a127a914c25d24514afe31287330ced4af631287850ced4aee10580f8a57306e42c052b78d721b8226fc5cf01e6137a95ac0ad09414ace3d3850d0b2d4ac631186890d514abe12492a3255b176c955c8bd122b245c48a52a98c524a9e0238272a54b1004951c24908254a86022811900594a7e20287ad253b1b04406529b8b9610143d7880ca5331ccc3ef52978e1a04a418552958ae212a47365293863a043c0a052918c3609b2947c64300be1112946c29904d64a2e03f928990e220fe4a9883ea50f06140405285918610ba941c7a510194a0647a896110a949fe14f826aa4fb20bc4614429882e10a293dc03d020a032a93cc1d5028149de1298321058609ba218c417086149d606381eb03e608ca939c3a5046520ce419893f0e4149c63b1818106ed236646c8951118549be30e8039086149b638587af061949ae0888140a4d3187c192826ea4cf08f410a85d910ce258448652658282498e439884f925e213a930c0490875497e0b5874d03221dc492ec85d122e253292dc475012d49664508961128d495e3d18596813302ac06340978132004404b52558ef21e24406525388461a5405b849ea4a31eb41da524381560b5c15e411b82c6008c08c8107018d046608d8119046521e6921887889bf1b4426f524f8b9e1b44271524d80de00b2925c261066e4872924c17506fa06c243ec5cf09bd20e641c887c91ab242c46a49318fda1b844af89611261491e4a888d8919b18c491a482f905e2332922c8cd24872544493487f92a221fa467c8cf11b549060bb823291df20cc47749298c76110a418c8311251233e41888ce867f096c19f827091db23744a288eca47f18a4139523d84b609c291dc1a702c509ce12d8272a473254443c5237913622064a28880a46b096c13b523381fa211e48986af926e211a0bdc17b02fe00b2355c6af0bee1aaa918c17d02f200b2917c17302e200b2916c7a3038e165a915c0d501f548a60388294a44f172c24884dea44b084c1058797073a1f0c911c8a712c22552910c3fd082120ee489883b126a1b7a90fc32d023a0c2a90ec11d0e060c2a90dc1c3038e12828eed1dd0642447a135c25304d5486690c921b062e0c84885521ba2460c4c8cc5219a232464c18d91c0a42f13dc5b1521589e62daa909c06900da08ca215c4170855) (q (ReplayFast.packedGroup 6 0xb2a15d36b092203c407685950a1e00b2a14c92311f21512a13c249255950962ee9423a6ce06429ffc1b9036e37646d187a327fd50864109402a83f09b4a0ec8771195506e4478844a83308a40d854178f3a11ec2c05415a4424e840c85413a4620de226ac0e109a950463d7859aa81f1d440b78544a81b05d41bb540b81aa501aa04c0450191501e91093c301f1501635c9403a79e500649d86dea7ff12449fbc1d10b314eae432895ca74f4eac9fb86a1274d4ff60df879d07394e9e9d593f7077a372c9d383ed1b62208c124840b117a24542ee8249081622dc4438d291b4613cc5aa82e31b064fee15182c8a74f372c62085ad274d4fde1de8ddf102a36c412493cb1bbe4eac9fb8dcb27f62d542768dd3274e16846ec936b01e60b929fdd3f71b964fe606183f8a7ef36c46ef83bd27eb16ac99253f3892237629f8c17506f14fbe2248612a7db019496152bba57607929f5c1af012d4fa60b58190a7cf071c2cc53e58caa11829f1c1b90b524f363ca8580a7574f349d580c305dd4f6e35b93db1b054eae6ee93ab279a36c441083bd18824f3c11d93c9188213ac6e985c1274e168c6ec87a3092216640e883f0a7c312442cc53df8d6e374a9eec50d0c254eae9e68ddd077a377c40983f91b62092491088bb126a4f74956859d0b4237640e38ddf10260fcc3d786df0b321adc9d553dd9bba13dc0618b54a7b7374c9ecc49109bd4f5e12386b7272f4e5c36f52258f2e1f0c9128955111e0b4a9eac5471bad4f4e24893d183a21ebc2cc536f8f2a4dba371c95b122a176236ec6e30fca1b729e7c23b27894f366e58ddd077a207c2788db104924f2e20593c9917a4f1e48a85dca78b208491053c3909222f29e0c2491046488445b82c5910e0b129dfd22105964ef644588baa777010491a53b9a58a0792956c823255a48829dbc6a11bb94ed6074936a8dc34e5c37053b38c4a19ea9d8c9350dc14ebe0db81e4a75b208c20653ab8922374a9d4c0ad019d4e9e1de939c927722fc49d4629808218a29d2c86110ad4e8e35789130bb94e5e9cb85dca743217445e536da6da176a9cfd37501254e769928db0a7371e5c3e153998bb64e5e48a8938a72b238442253938d7e0b529c8c85310d94e3e3259312a71b23bc463538b8f2a15fa9c4c6d505dd257e49f895ea70f13040665385927e243a9c1c84701f54e0645e937f922a4d029bec7950f854dee13a886a9107220c4365379809618a63149234a6ef02bc05b887ca6eb01840318232a6e705340165371902a4dbe2ec936d921e24fc3e15327906a21aa98ac6230ced48ce27b923325c14c0e10a8924909703e436f884b12754bee36284e0a5ef00f406392e98036023a96ec61d26b14b6e311932ca5af159c1c752c9817a00b2957c0d701f54a9640a929d8b5e176294cc16b24cd4a4e094870d06194a4612e9326a51b098498a52858c3a4a1208dc045023549d60229274a4ef08f4964442d882e10b2934c42325b9490e019928ca4570ff49574969806a4bea4b3c7a125392596201930292c705d497b496184ba4ba2207c3fd081d256620b92d692af1a0c96d4929883224a24a9c03724d1254630f92769297094c948494590464a9249bc0392525245e41292989217097c921426784a6099a209c3fd08250b4e20182d2855b095c15642b184ae0ac2159c25705650abe12b82ae920b0914915444188321102222c41908890d76200835c850b0954142428184aa0a02141c25505050b5620182d4891b106c246435988020d62136c25304d909a6129826884df094c13742f584b20bd2206c3fd0819102e1fe840a918300e42154505883a1412221c4190885140620e85008a0710742814869918221a245fc8c1117d22be46088ae909723044254215922e0852431c91710c5239e48b88e69167245c4824849922e212242ec91710b9003e459800e90ef22cc43b48439166210a41ac90b106923c648588f0926b24dc49a48e5926e239244ac9371129222e49b888a913f252c44f48f9929623e249fc95912ad24064ac890091bf256446f48a992b222a2443c959110d24864b08920906f258441b48ff92c223fa47ac96111e923864b088e0914f258445348a192c22282497c92f127d2426497890891bb251446e48e992a623a248dc951123520b64a8882c91d7254447547ed92d21fb24afc9630fd924964b387ec924725943f6492192be1fb22f9c9210be5247e48f85f2923b24742f9491b923617ca436c9250be521ae49185f2842b21ac10a486990da0852433c869042920de4338214801f20dc0074835906a003a416c82d001d0e6e1ff839a873b0ffc1ce448b8836122a247c41b091d122620d84888a0f107428342d984be0b629a6c5cb26994d061249340a66f101499b52578b96495a989c25d26254c8612f9320a61b101498652d38caa4b4a138c25b04e14b8612392e0a547208c95152f58d064bd2972c0ef25c94b3e21192cea5a3108c96852d98e1a4b6295ac423256949be20b926ea4db098493652c188464b02947c419251d498620f9260a567172c9595251880a4942916c5bf24590cfe025833e85c3102417044e38b9e138a15cc25f05710af612f82bc8577097c15d443b883e10ea2c9c5cb0b25128e21184a2893b108c24e449b8846126a90fc261243d4876130921c89bb173c26e44db8b9e) (ReplayFast.packedGroup 6 0x143434d93ef09b919f633e85f50cfd4ede06b823909da211e95b884701f14eae40f93d6a74f05240ab802ca747091c9d180faa74b00f4063539d8c561d129b6c05505094b2634982be91cb134c4728912a577047418352258bb24e143e0521d8a2a14da6efc2a32449377640a936c9bb3109421185949ba71c0c9794dcb838a08026dfc17302e20314964420f841e03ea6d8c75106b5368e24a81cf0b3134a69d281de98831664111887c96ab4eac0f24a87808a031a542c2230b3103f641888c4805f4e9c5438a8518824edc6ee8dbf01fa2d54126802f1b62374c2e780e91a520f6c1e08ddf1b46209c202921c81fb03f46e58dde81fb03f46ee4dcba73a36fe62093b71bba4e9c5438a851b9609340178dd301d21b142708dbf089602e405f9458805f310401784e527c1372e6ee8b551b9603f46ef4dcb96aa372c10d8dd91b61372e0178c41276e2d542768dd309e6372c9d38a87150a031405e8db1257637660178ddd048e102c45e891509da374c2798dcb26d637649b9c5a126814aee11180f126e608026eecddd25762d54620802f09e24f860618dcaa76f31049db939d27c14ede62093b727c317146ef53b79b6231042ce8817049250c43ca85b91bb14e766d883db1a514b8620292e0a45700fc9ba802ca1474dd40474cbb81c20a8436e4c419b62310465d8dcb0b5a4e7265dd0a31bbe4edc6d88c41245634a41ec80bb0182428c6ef882327c208ec01784eb1b7e374c07493ff28e2168c6ec8cbb25594fde2d79324a7e70f64a3853e18b3a36c4620939da8764e729edc85927ab22e4209522b805e2d54915945109e6372a95dc4f7005d4ab63d193e0a457377c851cc411b62375e11d9441117a24542d7934099772a1c54285a31bb212f40e584dd089600b2259c86103c903f601784f328f100be01780fd049a4e9c6d880c31b9612cc65d8ddd104e375c9f98d829baf36c4411859d245532ee07e84b3005e030c6e58101017e02e46d88d29049a4e9c5438a8519760f046d18405038a4c346c1859f1bb2172c91694670465360e411922a997732ec01780fd0186372c6d884b3049a4e9c7ee94270b3e37640e3922d0a3a080265dc02f01fa030c6e58db10966208c12481010b3a16fc2ed8dd9121e244c46f893509621b7c23c847b0d6221f46e944b3805e03f406181051b6234a49d38ddf07b612ca5dfc0c30d5503f662080fd1b9634a411e94691b6103f66208d2901fa0f646d8484b8c6223222e3c2bd05721a549fb40fd988203f411e8db1255a168c6ec88230d424f6c6ee40fd81fa377a259c6ab0dd6424c8f98cbb04e20a7c89540fd988208f462092b7123222fca208db0805f2d5469492bb048e36c46c18dcb005e071c0e28dd91b46167c1e092ac805f360ca0584091b62171c95d90a31a522d549d38a87150a00bc6ee88270d8e32ec13880fd0782368c3d283b9076e1f7c055870301964d3c00a8045061608043b0821f101903f6123840b225622f4375884923e60a7c07e402f9b06372ca0592bb214636c441185c716aa091c69493a710964f541e08da30f4a0ee415080ab05b6032c01780450402087c1258bbf1b7e12cc9eb859f1ba63764270922d087a111c27d8dd702d617742a0945591f224429eacb552576428c123940b1b62208c6c18dcb10964e9c7ee840b255a50b445c88bb0b3e083c06b88f9126a37646e986df245a1b4427087eb09f6142421e93d4a8a31a849c48ddca72b1adc06b939509a5502e95d90a31b62208c5aa824728a20baaa03c44b09c14fce2cf8dd90b9651522e3c5c71b61360e17786a12145171e95d90a310462d541238d29274e16742e385bf255a176c1e089131b461abca2e81c50f4a0ee407c8d83056e0ad406b84a109be374a851cd2916aa377c6d88245102e0f6ca0594071b06035c6e984df255a16ac2d093f31b9541c68519063053641c295dd2bb1bbe51dc6ee947b8d420332a3cc6a11b9551de6948b55188208e436a8db105d60f644109407019a035c6e984bd09bd4aee62092bb1b6151d6480890ea8e722cc2c05471a4420794a02c8631179500e06b80f8a5772d5411c9441117a218c42483dd287e03e495d8d8301ae16c42d48dd31b964f646ec53dba80650149ed546fa83a10baa36c8f5121a1772a35c7070ec951a62d683d9255948760e287a504660edc10080b9017e48743ef52cd817e4b32a1bc1b7286d519e9189296a8cb07040e1802ca86f0f44a1b546382d20642a30c23306d60b82a2fc90111c5517612393a701aa03e442286af111e244c2ed87e5102a0b4c6ef82a10546368ca2dc1c526014876918921ca8b300b4a2bc1c1029a0802a2ac1c7245a4cfc2918200a8a7205c1ed942ca7bf2384269484b81a603cc9ef884aa8a334a49d38d8328160f046d181c5260202ac34b82bca89f1d6c406544d88f6512e35f84d2a5c31ea41db92338e0e203236ec6bf05a512ce40f92e12466243c489888711be24d416384b30dbe1b7414f86210d6a5126136944325f9511e0259234a88b1994a21c83110e151061ee840ea72b4e5407c543f81aa03e2a1ec80105c14ade2d788150bb5259648989350d5e243444780d50d724adc4b2829d01f550ee1ec8d28a87306dca1bc797073950d634582baa48317349205433902e50c691087c3285f24fc45b542d848a501a0a2c151028a))) (q (ReplayFast.packedGroup 6 0x165a7a3c43b080e14947a384a90aca159c7acc38d1f713d5620384091ea3195403882969e97101c20493049e8f101c2b28567071a3f12783c4070812126c24e8ed78bfe006c14b4ca3901208bc203840909c2112422582968a671a2495a40d981b23b5c299852d1e9514ce2998f5d194612b47aa4ca3a63e3c1c01d862101b23b5ca6783110862232c43b826f29fa328c7a34533a63e3c1ca6783111ec214cc7a58621007609bc43a8275086214cc7a58f591eaa036476b84a71ea201140fd93a88a6703642998ed69eb3036476b94f7094a3d8498f8f07299e0c447a1c621007609bc79fc87504ea10c24a9c06708c103760528683091d03667ac80dd1eba254c437889910e624bca678311263e3c1c01b887510a2050409f92f901b254547b240d981b208eca6783112a0e1c8438f83dd102e3d1c9108f4311720ca44518f3f291e0bcaa8ac0dd0a4e3d72a6cc6ef0a0d4be698f8f0701ba3d74310861f1e9614c47b249539ec24c7c783803704a6533c188826f12a618847b294d91e953d8620294fd1e8e378e3ee81ff07ed037698f8f07006e533c188840901ba3d9430f92f904da0b9417386eb020a378c7b052f981ba3d94a83931f1e0e187c7ac8037299e0c4443a887310a224bca8a40dd9eb24c7c7838037299e0c4406e8f4b29b221d4428814103ba4be2a6cd31f1e0e00dca6c861b1ec23d0c3c286eb2a0b11c433e54ff8dd61aaaa6cd31f1e0e533c18894d881bb4c7c7838037299e0c4431080dd10ea536613794fd25f33d1c19e8f429c7f1024a8040dda63e3c1c7ac8037299e0c44428814103ba3d1c3ec80dc959b4be413740d9a63e3c1ca6783112a0a3d8430d8acd1c7e00dc7ac826f10ea214413a94ff1eba545c7b2814101b216c421894d8aa2f53fc7ae931f1e0e54147b0861b299e0c445668e3f006e09bc439892f10ea21447ac95072a2b050439087b301b91f6e0ff84050fb60fdaa7fd31f1e0e54147b0861b299e0c445668e3f006e09bc43a82750a4a10bc7a54f3b83aa542a751c3d11a7138fe76b94cf1e860cb479f833b29fe3d1a6f1c29f1d452b36a6794fd1e8e2b3476b8ca386763d0a566c4092a023d6498f8f07006e53ec79d94fd1e8e54147b0861b299e0c442048ea3053e09b443788991e860cf41948f651e7e541c17a82a3194503760ea840503ba0fdc7a340d990a2533c188931f1e0e00dc7ac8141027e08dc129840507f6101c204873b0e8238fc5668e031bc63614a4781b702d2229410a80dd01b220d2a83c6f32a0e3cfa7acc111021e3d64a888f3eaa2706141c65511880a101ca87c1290e1a0c3aa86c0430875542e3d983f6aa13189c2389260aa0f101420386ef0de20c3c0948f58aa0b1024a6a5237897e10ea001c003000a0ac491b82f4a9ff53f420294ff1a7153f698f8f07058653f2a81c63104e5540608282e4a9ff0e4ca7ecf3b29f710142049434a9f31c0c18454f78a663d2aa7ac407034e53ce3c38388a6bb4d74a5054f1880a0fca931c13f24c6252aa77c767071153b631d94eb80ae1112a74c03729cf04fc931826ca9cb18ec97e54e3977616845e054e1925e1c7aa6fc1f907e1537600a9234a9b7532c1c354d98a563d2aa6bc7d907e5535637582e685db03d436a82eca9a74d742a254cfa99e101c7a194d18ad20e12a67c407070e3d0aa65c7f7080e2014a658790a99b0e141c381550e660fd2a65c1a7070953263c38386919b010446654c7880e1024032828ea98b0ffc3cb8920a987530c6d383c51b35530e1e583d71bf5530645088b4a97b52f4a5fc4f709d62d92a5ecb6b09da3942a0ec03b0852507413552338e1648caa5dd0d723ae0c9488e4301860204ac380834e84cf00dc13354b98e561cf4365544b81c2512a2f9c8ef0be552de3a6816b0a89239612380d711ca1772a5ac081251209b2a59c055006a020441f842aa49b08cc091924ca9631d340b5881b0486063442a885d11ea25342a28771087a52be32c8476a95b07443d78596a44b205491240e381c6039401654ab83860704a54c089010a00b29e1d3c308250e6e0db87970735529e3b0837aa94b20542d085daa417167c23d84e52415500e12384ed2805528e2198536a9431d440b7835ca93f0f941519438a93b16bc0f2549b82d61d342a1549992364a12a4bc71106a15256310842ea927168473a52a1824600b272fc0ab04be4a82729ce5f09d6394aa48c4eb18c94ee611e81b90b464ee42ec4ddd847a16bc6ee548f82d21d3c1ae548d92221772a45d48b1aee168c616548b8b4216bc61354898302155a5c7c5a1171d521e1218190a9071d343b64d3582d205ac69a412782d2520a091c127024608ca63fc5ab0b5a167c63f5485a90a16ac2d78b88a90b2f9c2d68b8ea907206ca12c24328495206120947f87ae103aa3ec8170f2a1694a185479880a0714119540781e21b14a035477838a0ee2a34c223087a13642a084fb0b29519e36880f309c136c60b78db0a7fb0f0415193fca8bb0c4495d9218a8a30e74a289220a8b70924a2cc2a307821e740df840b073a514645488b6a87702aca05c68b05794ffe96582d2a7df0fb4a2d488585460f0416488851116223c45d82d30fca48825b6cb6d09da394a9f0c4e509e62d929ebc1c526194ab645a84128b8f368c0e885c7077119fe2e087a309224ab435185930446) (q (ReplayFast.packedGroup 6 0x10c27dad33d29fa3ed4651951f2a45549e31d8662aa4b491c2464fb59f6a328c99e9523897e3c6a467c8cf09194cf699e80d89f6b37bc06c8fb5267a3cca7dac0d9267a102406c8407052218d430c8ca3094a10c446288311e26548c36a86610ece0e1c1888fb4aa47102417355218ece0e327a5c4071f9e492c7c44f3f9e7e09b2651c0d91e96328aa8fc03b006a3a7aa8ec1f9019d546e08781111e1e54447955517806a10bc41f807e9947036499e8ca2aa2b145c2cc54f991aa21aaa24c76726b1511641988d291071a0c44192f4a67b101c204828f0022101c204933d05213bbe2ff86ac9daf1014203840905763b5c15c4ca399463bbc817d02f0c36186478d502fa00a18847994eef9946036477794c7205d4f1e20482e4a05f3d5480c9005045e101c204828f0522006c2ff82e725f6127c8198477204a13142538e409ebb0444783c1dd02813bbe06c8ca3278e3bbc73794f901b2328c7ae8767080e1024a6382910c6a3c1c817829f0e763b3a817c03b28913c1e20480d9080e0a442fa94c71946402475b8735053e3c1a7aec767080e1024a638291205e18d47ae8eb71f220a7ca228df29ebb00ec7ae9448a9f3036465193c71cde545ca7c8e6f278e3bbc7ae92acaa271b543544f6184ea10ba7aec03b082e094c202840708120a7c1478291298e40bc7ae8011003617d42ff8eab05821bcc753951310de20bc48d86831ec1544e202840905823a9c4a88eb30d5a0fbc06754f999460364a8a80d91946544ca7c826caa27328ca8955198bea17fc354551390ea210406c8f551fde101c7d894c71d6e00cca898f68aa2f036465193c71dde39bc20384092a2e00ec21788cb10ee09b414f8291298e17d42ff8ecf0e821ab2a8bcca301b2402431587411e0e545614f90109e0f03647aa8ca31fde18ec78388711062198c36a86aa9e0f101c204826d00663adc35680651e0d541e7ba82c31fa553f6a6380d8a9f300cc80854e1880a101ca6dc11d061d532e92e818ca78f3bbc7378f1b278e3ed2a64c6d50cc5510e34492c09f6b40bca218f0f030a05647da5443880e0e3478953c78ece531c74f902f006a3c3c39d842f1e6e231c37994e0a0571fdc4028f598e761e42777ceef1cde3c6c7ac902b0f0e3bbc789502b880e40ac1c48f12a05739bc78d902b1e1e06149a9852f1da53d668158f0f080e3d647898389030a069c7dad3531da53d668158f0f0fee101c402879129960e149e38ed29ddf39bc7aa8eef1eb240647f784170076531c7da8eba9eb3101ca218f5929920e1c7e554c99eb240ac7d287f7100a1e4420394db070a3bfc9e3c18526a53d662038f5929a2101c1c34f6980ae02027acc03b0832531c7da8eae9ddf39bc7aa94f91dde00dc7378f55082e3da480c8f591f6b0a7c136887504ea25a27accf551eb13da63888f69080e3ed4a6394c91d5d3ed608793c71f964ca4203818529e53bbe73794fd2a0e3bbc9e38eff29ea3f2a777cf551dde53d47aa8fb4aa0f531c75794f51d3553f67aa94f99fde510e80290110c76101c14f803300ae09b443a8871108220c40408665030a1d9c1c48fb09fcf181c3a24e6f880a0c448158e6f1e363e44a2183132012535c7e94e6f862240ac7378f0f1e263f9c79b831d29b63b4aa66c18529dd3f9e737831120563c3c78994f51da60c5478b8fd78fb253c2737c31129f23da41898319299a53f47eb94f100763d547374fd780763d543ec8e6f9fce3f5c2178e6f298e3acaa7ecf0329b63f3aa66d4c7299a412c14f8ecea99b101420394fd1fce3bfca668fcaa9fb101414f94d71d653da68158fa91f4a3da414f94c71d553da67b48f4780763d1a7b4c40529f63da416194d71f1953e6188902b0e220c6c1928f891dbe536e20394daa8873c6c18d8f90a78f00ec14f8e6f085d40be2028407081240bc14752ad8076498ea37826ca05f00741878601052140ae202840708120c241838601003a0a5a80ac405080e4024a7c8f90a023531c75b4fbd9062198a7b0cf55080e10241478291298e013c00d85ff1d763afc24f84c312513d767aa8407081218d431d829700ca3aea7acd4c71d753d1ea37826a9e0f17fc14b4e6f806618ec02b840911962314421883105db01fc17686629be700cc18d894a994703646518409080e17d41484df1a886198a6f7cf4b01b1363e341848c994703647aa8809045e13847838df11b1e328c06c8f55080e146429285671eba15947378def202a40442b88be11cea37cc0b5948f0e9a534a6f7c0d91eaa08bc40484e1080e37bc7148be11cea399c6f9881d0482523c2628e27a78e22926f7c0d91eaa08bc40484e11c4e37ba737c4071eb1389e2628e269bdf101c7128def1cd62f74121881b291e22849564e27a05e15c48154df181b2101c2048df09c1f15c46364d8f9946363c2b3855d1c85363e65180d91eaa08ac2038805081214642ab8bdf1b1e37c67a3843a9b1f101c11580d91eaa201428c85571be205a47138241080a383c7ae8e6d037e10246c78809045e0fec2b284e11cde3994931948e994703646518f611f7a10eaa7bc8ef11a5533e30d944512954c1630f831b04d93ef62b384070aca0e347de52f9a51209aa931c8a51f73038410a4f65821e0c649314f61880e10247a3c011051d328e024843b19463d1c783cf071ebb1ffc11285190a4a) (ReplayFast.packedGroup 6 0x32aa299cf0f10be3b4c2998f1306863cdc30e83111e2e17941c986f305ea227444d889911e2220449e87210f661eec79781fb12864bd47918ebf0ade160c2838f2a90bf3c3c10e8225025a0d4442f852704013b0e40e876d129e22fc209485f9e2e53ec785839310be1d044a1c405128631441ed8c44928710141ec83e51c05217e2028c1b1a721d041fdc3dd1a850e6610a8f0f1e363c4c202839907f6537c76943fb8732043c42f89411fae3cdc379831d07f5217e202885110be535c79b485f880a24dc0ea83f087331014188833b067a3b4c79b810f00721bcc1fd894110a205040ea839907ed0fee30e8039080a1c843d983f703aa07fc0a08f2f109e231c761843087333cdc379861d0072043c18883bd082e03641fd87b30e4253ec49e894112863c2c44c885104ea0bcc17a8141027e10c40b48399046e016441b885f03ca3b0e2568f2680b3095404e8059001d30c620284071b2636541e18c309d3f15c428345e5822e147479543378e820fda10ac215263e0cdc79b8feb1e250cde10a931f066e14cea7d8f0a866f085498f8f1b066e17942998405080e0c3c08595111e561bc478f82152a224c7c79586f1066e17941888f1b0a6653847698405080e0c3c00a810b004600e47618ebf0ade141c47988531d3d3b0e7918ec3118e49bc2538f269d8700e44278e9f828207540674533aa223cac3788311082e181c2fc8ed71e1614cc78f8ec30e4224f447585070ade4ad479186831d3d3b0ea888f2b0de2181c76b8f0b1d863c7e25284c1097a3cbc79180a50d0615c428388ed091d14cea888f2b0de20c44002951b1da60cc478b8533118e24bc39087b30f763cbc2608ee28a67181c2fc8f2b0de20c4420b8431094a14cc3908ec38f663b8a299c93d008a3b5c78587ff044a3a7c3418f23015a14cc2cb81fb019d3a7e06c8255123618f479986eb0d511796a888405080e0c1c95d8309002a008c38185e5080a3b0a2f2cf371e563c6c76980390dde08741128f170646179477184c11e5e08043dd81dd188517963ff87f70f661f7c39084c11282033c42881d524d50cde10a83370c2e187480292a91e350cde10a9511080a101c7f786191d3e1c0c1878309066a0cdc0858f2b0bca3b4a74fcf372552412a2f2c0390c32178c2f280d904aa10142038703061e0c2400e831106660cd478b8f3329f63c2c80a884d11d6141428385390ade3afc79180a5105a015402f8e9f1e3e19242378460a02b05040ee85271e5d3fbe1788f1b202a0cd4804421585e20854310861f1fdd085610a93c69eab005401180ca9d77006c0654e9b802a008c06442ed802a008c06742159eaa3aec1768ecb01ea00ec74d8215204a40cc1929262a0673fac07a80d91ff23b3a812c0d91ff23aba10ace9b007654442028407204a3f0408882151f9e1c0c1848311066609b47d6887510a205040ee85271f89409601d95111fd6404481f904b042b0c9410a826ca023101c0d7878f07193a6e07a80d9020a3a6c7fcc0552a2d3fae20284070e060cbc1844ecb81b20a64204810505ce1bac7654f559d760bb4a8882f101b23ff477580371eaa4f1c7fc821504da0a647f542158de2044420e80d904aa0fec437887510e623ac428892f0a0a141c935813f0e3e1c843a6816b0f2a16a40dc823710221dc492f894d00aa22cc10a882d013e16027fcc2f11fdf4054804832f1f613fae0828eb69eab0c4419290149d77101420392bb065a3aec7d84f4b88121bac1754ebb880e101495d832d0622102401d8f4b128621dc13695011d753d2e203840525760cc4196831129c2181c37782f11dae3d2c3908f551ee21eec2948f809eab3eb437783110e421ecc01d895110ea09d421884a51dc717e430386ac9daf101420482ba9d77036414c8eae85db0364202840705360bb401d8ebb25760c447aa4ebb85da3b5c01d841701b218f414d84071d763a6c02a8969119623144218877106202044a592fd030a0c443b383891dc53aee01d80d90c7a0a6c21788c510623aec3314ed785da3b5c7dac03b01b20a6c7aad46f12953b5ea888405080e0c44192831f06121c0c7f58ec387e61f7429b42ed85e2101420382ed06224aec80a83251dd50bb6a888ffd083a036431e829b04aa1014203840905da0c1c95d83090216008c77586ef0c0e00dc160894b1eea21bc475891b0a0e1a0c2b78ff51d7f12f429942ed81b20a6c176894b04d200dc77594fb0662541a176c2ed1c7e3ada75dc6d50812041417542ed90e220c443a884101b218f414d840900aa00cc1764ea78c76015c331807f09de110a651c0572031036665184bf01b137be03f93090cc508be417844281b30364a6390111fde036476b8fb5045e186c65184a51eaa10c446192471bde3aec75384bd1d7e3b0c05286831cdf13142464def919621dc06c90111f6a08bc30d82631bde0a7c737894a9fdf036476b8fb5045e186c1318def194612947aa8fef1eea531c75b84bd1cde0a7c7fa8ff91296029434184c52a4a21ba808cfb501b200ec0199011097e328a80cc4c5088508be06c94c71bde03647aa90191f6a098c65187ff080a2024117822508123b2c01994fd097e130425e8e6f200a16642719025206611dc99e84c51b12393c70d8e071196092443b945904dd53f67da82631bde328c25f902ea67b3ed40198ca3094a)))) (q (q (ReplayFast.packedGroup 6 0x3c0401b8fdf0f6641145b98e97209a187c19281431766214441189410f3a1d343914bbb823e3c047ef90450b963ff482683251776168c5c24ffd8fb209da7fac5cd0b963e827f1c5cd0b96173c22d845d0bfe006c251411f84ee1f647ef8fe31f123cd482285cb209a011475f8163204e047c08e90411f4e15c418d8bba9fdf0e7c1f84feb8b462f827f1c1f904ef09dc3fe87f50a5e1f7a5c5c299296509de7ef87fd0fea1f7c5e08fe9208a173410f82270b96173c780820103ba0c7c18a8b8b134e3cd47d3859f25b22e24820869b0ae209dc813801309453f7e7e687fd0fea3f7c3a087de9fbf0c443d983290fb20cec19c8fa7209a3c0479a810f0de6187c01b8fc5827e2ef69a8872097630fbc7e2479d8b96173c5dd8bb90b46167c5c28bb707da1a845d88bbd0f3a24c635b84eb12612e3e5c785a30b5e2fda7e2c15f04012f06822821f044e172c5dd85a10b462f045c2852f0fb208027e0c2711e6939c67a590268dbb038436e4e658b9a172c73685a11ce12fce7d0853697d311b479d4baba5e204ea5b9cb73206a2fa42b38baa97d3173c2e68b6709da39325b9cb7301ea12942e685cf020a12fc98f8ecd200e3cd4310842d00aa015c7b1934b20352dce5d585cd0b9e2dcc5f48bf31c8633bc04684771d9a4d2c98f8f6305323cd25fac0e10d7e4ffa5f9c5cd0b9e399481a8f4b1c864bbc6779027011a3cd42628ecd20360a649a58f6297d317342e78bf317d12dee253903496e740d42e685cf17ea2dcc2728b7a97eb17342e784ed09e639925f9c4e520692fc67e2841297d3159c7264bcd904210325d5c5cd0b9e2fa45d58bcd17e613ac81a4bcd9f8217342e58bf10d422fd42d08bcd04923f5e1ed8f2e9f8b4ec445d4fc18b9e17345f485cb17e23d2c5ef847b204d3ed608f85149f4b0d7c1c24fa1884a4b627cec565071d3e66317833911913e36020930a9f1318bca234f818c5e0d14a234f4b8b96173c9684f3b80ce11723e2c8150f893cde04682ee9e671ebc0e883b89e5f205c3ca94308df31be43cb82f49e5716ac3b6932f0bb13c9e03893e49e470fac9864f0fa92231825c7cb8f17153c2e41392829dff03f43314efb87220afa779c05f05053bae16b92c29dcf3b9c18d831d209d3b9e828832520b13b5e3458ed69dbf192422f4edb91e2227276bc39f057d3b3e3d185929d6f1a2c3564eab8d161aa26f1c2d72815365e344849e9b2b17fc9614d858d2a12820d6c1ad033a08ca6bdc3ed0619328e31d8057088530c631d8ca29137141ca7b892891030d7c14a485f8c7a4db22f2c63b0cc917861af830a866f1d8ca44426f807609ba13ed38d0861099e1cc821504ce0cdc2f0888104fa0c4c18c8ee684fb2204310803b04fa3b9c6bd810f10de21d4475885104ea0504218851b0a4e3f7c44d8fe284fb2204310803b080e35ec437887511d6214413a843104fa217c2f2810f028204fc0c294f31bc5179606c8405081253ec76d83930bc909f601d86211af621d4428886f10fe21dc440827d29f63b6c161839325ea3bcc3ff82250a36149c2cb8ebe84fb1d0444c84170812043c0a081dd0a4e146c81d86fb05ea0bcc1c983d107863e0413e8d849103188401d8edf1f1a0c7c6bd887510a23b3c0ee85271f41217e202821d044a101c44045e18bc2217a440cc311b26365410085c5078a365a42fc621007651bc6bd47db87a21c8219bc2670732085442f8337069e178475b887510a200ec202888107e207540a0810f1f110cde20283370622535a19bc62100763adc43a827508620cdc3ed8efb09563b4c779433780763adc43a8851080a3aac76781d5066e0fc2767c1410222146c7ce4eb78c4200ec6bd4eab821e188401d886f10ea23ac4288275028210c46f1c51b0a4e3f047e2889b8b4e0b0242fc39904ce188401d821501b20ab42f088811136217c7d08f0f1f4a4044755829904da21d413a8431095a3e6242fc2ad10be378a71fc5330ed9378e44d90470c4200ec06c9037095a10c4465887704da0a6471f485f821e217a44dc4051bc522062f084091e16535477f485f8de60364204885f1d9d178676b8edf064a3ea2133c399042a3e447758fb104ce043c18c80d9055a40243798ecf05360a648028eb7020a3d2a156c405067a535a133cf9101b23bac7918fb1021e0c6401b8fd31e4e35ec2f085e329f63dd4161839304ce0bd413d889b11020ab2793cf911dd6043c18c803710ea214409f8185080e0e141c6873b06a13c8e06c84091e460a64a808eb69e4700dc18c810f1e2e402428d85271ffa400437d82f3113a21444788141058207742b88fd31da63fd278bc61f0de609b4179889910dd3b3e01b861f1e2e09b271fce3f1d9d3c7e11d94709e2f101443a887310a224bc0a08f3b0e413c3e76f8fa9064a3c2e3108fb49daf0c6c18c8f029da71f6476542c1822e1bec283427f9f72249213ec0d904aa1014204827f04fa21b4416868101360b02765c62b097a385634486ac9af70364204826d10bf0a6c76582e48b070f1468d4533917e253a1ccc2151e1e3c6c1cc853310be3b4c78b831501b21014203840929f63c2c1c98d7b0b06364a42fc2151e360e642998f131e1e217c78b831729ea3cda4a1ce150b46314242fc40507323c5c10a8f0f1e3614cca7d8f0b0726101c6c980d9081217966bd858384f6) (q (ReplayFast.packedGroup 6 0x3a72819c861121e1762813c5cd0b9e18f431d8ed926963bc2812c5cb0b9e1314727501b8b9a173c31e863b1ea64d2c806501590aa06425f4c5cd0b9e2fa2808c619053e1992803c4ed01ae4e8a802c4c51e513f8e2e685cf0c7a18ec7a6934b1fe13f0603280949f6b3d247a08f8106363c227c2c5cd0b9e3d9c9a5901c9e0317342e58fb49d9b04741864e978b9a173c31e863b1ce33d7c9a5901698eb1f647f246f98d161a9a280c81f272d133677c8ee1058315c416044c783464caa137c62104dd047e00a931681431a242514059a06a31d480385010a5e3c0401c8527208a39c421588c311d6491c28d9041022201645dd90270ae2131428385ef0911016637c901b118623ac92388cb023e13340b585010a5e3c0429390451ce2146c82081111d2e141c2f786f70dea151447e88fb00b2409c24484c70ba2249202cc5cf0b9a4d2c7b18255023e13340b58c75200e14042978f010072146c8208111082e3a5c5d98fe31f0a11b402c8ecd0312015443480a1001d1be62808527208a146c37c9040899b172c7e08c75200e14042978f010072149c8228e710a36410408885710a0623bc2664fdf8b9613043eb85c89f833afc8134e7198ea401c25284ab1ce131d62958500977b017c321844296f71bc45de926a8a0331d48038501094a3d2c5bd902698eb40d428084a50b96173c96890270952149482245018a02401c29290450a32410425f90350b96173c96890270ae2172c2e78e67098a406c2328e448aff172c2e784c50ae231d2280d04d0a0200e4780851d20821bc4002861d0b96173c29490450852230c47585070ae2409c25e92d08a03413430e8431118e24bc2bf86f10a023f7c7e0871ea00311dc2b64fdf823e41342bf86f10c3a10c446188eb0a020444282812d09f6109c3a685370b3a3e9e1218bc190361764483d32f0ee1240e25c8f4a915f016c41645018afe14047ef86f98ae22eec813457f8a02413430e8431118e24bc46188991196047c74b85cd0b96410421292d91f4e2f0437988530c3a105c18e8937021e1c8438f823703721be417a82f30b5215fc1e881691206241c45188af10d2523c02c94388a03413430e8431118e24bc46588530b9a172c2809041084a4b647d386f30a2e411428e8f01063a3ff649b8fe98b5e1c82280d04d0c3a10c446188eb0de2141c0888f010a0214a48224fdfa08a14a478047b982d6090c40a93690bb1140608f904d0c3a10c4463892f0de2230c47585010a0e0444780810b121206147ef8075007e1ee4188816303aa16cc3dd81f91fd11ee608f87210e3e1ee4121925e9fbf187421888c311d61bc428381110a02231c4978427023e06142e68ffd1fbe1c7a7fec61d0862230c47586f10a0e0444780811f0a0205ac46385cb1ffa1eec38c8fe9200215942d781f918f9400608f85cb0486063442c88b9290238727fec92f0c3a109c0c285cd0e3a3f7ea588fcd8ece15b27e2c0670f153cd602a882c963f252443345e38b9a173c7e6411f963e047c2959006823f2c7c5dd90270a3614bc29390411e0241140888039095615c408f84310bc618842838f3511e609c44298311027d047e58f851b20822eec8138527208a15c42978f010072044408f85691186232c47588530a0e04fc09d86ef062207749798fe8963f3f1482285291f8a411428b8f011f8a411429290071776409c820811116f62c7a777c5f51ddd2c7e7e290450a4a401c01c84c1209a172c58f926f03aa232c2e488530fba04fc1918fe89f8b047c7ef8fc5200e18b42b392609f8b16745dd9027023e109c2558fc4987330e42d18dc69fbf167408f84a5097e3f167e29007209a17342e58f010a6e00e4937842525b2232c7d38853021e0c7409f4fcd80ce11a422e4fc186220c947e04fc5834e3f325f7c3912a152fae07a82e4978314747804bbb8b963afa5d9c5cb0b9e02dc34a84a297571c0c1864941909e1336463842a827314f429d84cf099a4c0a08fc11f0a523c04293904d0a2e41040888525200e00e44a084a524de232c429813f064a3cd47e68139163e0f8c7cc8fe896e7006c0634b1f8a52149428b85271e02401c820904d007249bc0888baa9283172c08f81390f6617240ea85290a4a145c2938f01200e410482680390c3a04443ced36302751c8e27284eb17c5037e5ee84f117d5036e06d80df105909de4a48770827304e4294811e8273172c2e781391e96409c13b8bf717de11ec5f342779e02047c3eb87dd209a3fa4191904d023e149428b9007208200e430e81110de23f1209cc4c1023f172c2e79045023e2e3c09c8bf717de167c5f380c3163e13b481a4139a08a1c8c09c90450b96047c5c78fcd043e089c13b8fe904020f841a18bc08c6750bc3df4277a08a172c08f8b8f1f9a04e419e82711e6a18ac13b81f91e020c647d387030f0e1d1209cd0450b96047c5c781391e0207e431947238b42172c5d64633a08a047c319827702723c048268fcd1fd20c8419f8f348c6704e478090450b96047c0af8b8e8273413482285cb023e2e3c0ea8fcd043e089c09682010c660c4419483391f4e3cd408786f3006e187c09c884d10a222644a082f30e3e0d54a904633a08a047c096904d04ee0c9418e8f351f4e23247fa86330a6d09de2e594e2823f3f3413b811f1f323cd208fc2770fb209dc5dd81d5023e) (ReplayFast.packedGroup 6 0x17b42f585df0c7a18ec8208f851d7e406c0018f4f1e821e2c027801b00ce20e475280331be621bc43a884104ea01fc07a81151e7a029441681171eb614842178fe2822b01143fe82270d160afc04c81f9076d000e02c85cd0b9e4d2ca1c863b1f2a0c6c2e58ebf203617a42f387fd044e0eec7bc80a5022a3f641c982c30562000c43f886f12a1045619d94de82270164140863d265618ec7c286390c6e17a42f586350bce0b1c266832d023a172c0228ebf20360c1491d861b04a60cb47fa87fd044e0ee495d835f1d1a3d6c7a78f3d1e921e2c05282c30642013c03388391d4a09a4019886f10ea21cc41a887f108224bc089811525ea0abc040807f072e035411f88690fda1dac38f4305808a016431e863b1f0a17ac31a861b0d1622340558f4f057e1e2c1cf804f00ce3d2441c8ea5064200cc1368875108209d403f80f5019612fc4b48fe285030164163861b099a0cb408e8ff526561ff43fa85cb0be2410c0228ebf205237547b3829b1d02058c0fc81fb20921f7c2b8886b0d1602aca1d82bf059a0c1490f8355050221ec91c8275124e198c36a86a70d5618b4252842920150c16182838490d73fb47fa9043083a094c3fe82271f0e0ee434182c3061a1bbc48d886b10de23c413580050a0d3a0614d85cb1d7e40a47fa9043083a186c129818503463b440198055010220f491c828310be0b341aa921f28761bbc8228f869bab172c75f90291fea410c20e804500b2186c129832d023a1ff4113827906be22347c2921f25763e1c1dc86010dde1a0c0fc93131236058c768883d030a0a7c0198f688be313342f881a706be0cb41c24d7789821f742e4488d86be487c303890a8be313340d385f090bb48e441e483985360a7c75245f1858e133419685f11fea133408e80590c364caca1d8839023a3fd43fe87f5044e172c0228ebf02c607ec0fc83b90fbe0c3437786070bf21ab425f885d1fc21074446485d8b9a0c84161885d173e348c3dd87b8911b186c1298fdb1faa1a0c01d949890bb0c841618d2a9073094c3fe87f50b963dfc02286f102c607ec0fc8f830fbe3dcc19087bb1d7e20e47bd45f1858e1334196811d1fea4cac40387fd04621fd42e582e105422ecc2f88f5b1ea601140b181fb03f23d7c3ef8f490ae20c843dd8dda8be30b3416384cd2656016414d832d023a3fd43fe87f5008a058c0fd81f90fbe21742f886ef0de2487c1aa852d05023ffc91c803b2509217614d861b10ba223420d8d771fca3f842b8852d1faa00ec942923911d60a0c00585069aef0c843dd852d255a400a446d0230f763f6a42ec85d1fb614b41908ff70e4200ec9ab485d84a617342e5883906423f947f085711aee3a045fb885d059120e620d85cb0b9e1c846ed8dd5127a120448d42c7899a0cb408e8ff526564c7c02c87fd0fea17342e58f391e5a011475f8f25208220e4150868b01560afc1cf8f19034e058c0fd8f310fbe15c43dd8d771d022fdc163885d82d6090c0c6885d111941062e685cf208120e62e58ebf1e4a3c3434182570c2e3fd479686f1083a0114196811d10d621b446a883928b248ee0fc923aa8b3172c75f8f25008a0cb408e87fd044e0ee495d830d06aa0d7c3008f0928b20a1414e8ea10346041404780671e421f6c7945459809e017c3c58f20a88f02ac15e54398d16242aa17c1f920953cee2e685cf1e754ec6082808ea747210c46b535180aa52d2995c52f0999247608281a526551c060d181052655133698f80591daa186c48e852b1dda00ec21788cb10ee1c04266826d05360a7c7728ed91d3a48de032803d206b041448fc1af011d1c0648e87871dc9133618885cb1d7e3bd42958eed0c3600ec21788c311d6247c2608efd099a12944638909119621dc31587fd044e40d4979874504d63ba434d829b285e0c4c7728ed907723b841af8308899b1c0438184cca06b0c4431592f30e8a3ba43d9831307be3b842d98ff50ae23be248fc61b0a563bb401d842f118a20c446588771186491c31585cb1d7e3bd481385cd0b9e247c2f786ef288e3b740528ef7094e12342628ef126963b6481a92fd04d609b43b382c306224bcc7744e6f8c5a012491b491f8b963afc77a841b0c36094c81388c3118a246c4188683288e3b7248ecf052746172c75f8ef50836016498f8ed50c36094c8138ef727623bb43168049097e10eca1c891d123e20c446e94471dba029477a852508ca4d447378ef0a88f186c813868b285e532435454398b963afc77a86810d063b7405582bd0d5250c617180caa7634e8c2e58ebf1dea106c30d8253204e00ec25384311186232c48d88770d021a0c76e80ab057e50bc136831b06424ec4770542f8536242c76c53ff8b96173c05684a2a7cb172c2e784b725a14ec61cf8ee8a74717342e586f10de63be47d08ee0a71b1bc481c5381831a4e849104e87867248f2641ce8719054d8e0239502a6a33bf42548ef490cb21943f6533d81fa4bf298bcf7926963cf2981c02302c5490e02a92429d0f168c743528385de1a841fc527f8ace024a931c11d02c5497e08b82f48fb713145de43c987921f6a828c63d00aa0a74141504f8c3649fa826c6190861412e19d83f8a08f1a2c15f404b80964c2a822c6831235410631e863b207f3c249a58f20a07709244119381082540de0d7856ca06b0a6c14e8ed51f1a))) (q (ReplayFast.packedGroup 6 0x43c7ad8fa11e8122960118015018d184601d931f1e1117ae19285eb20163d9c6ea8fd08bd70c64188852b1e9a3ecc7c9835f0f0e131e0d7838a860b13147ab42c78c62131a0c3c32311e1045e5d987fd044e172c2e783b90d120c3401184a28007000c98f809d8b9a173c81f4003813a19640018114813b229408b826900660a7c30d85cd0b9e0c14136886f10ea21cc44c88eb10a209d449794e70282248c08a8187269617ac04e8611058e28444a88f170a363e12508c5cd142225a428c8ff092a34d742a046118df60bcc28294a10ea2534a2f5c5cf0b9a4d2c08b82691fea0d7c1638611083a25a47f8852b1f0a17ac39085070b52149480b48a58222043c45282c70e1a0272491cf4f022e09a414f80330c3609b4438883110ea09d4a738185009a173421786651e9a1d9c232856c860b0c44192831f06323e1408a809d0e061e1c97983048be30d7c1c343058b9a173c2f8411797d20c144918fd9022e0cf408a4117807a2fa47a78065020a023c04989231fb20c1408b86010ad64bca491cbe91e9e019418281170c0217fc2fa8659007a4a9c0828f21011e186c0c28f4f2656242c01b88a5063e3de41618acc919b041417748a58b9a172c08581110a2a0b1a436c7d90d4d21ae096932a8bdb07e45434305822e180c7c285eb17d20c122f5c5cd0b961bc437982c725b20272182c5eb1e42094c7a78f850c2e045c30085ff009a196418285ed099a3c049ff82c7201a107448d868312163de22f6c1151e9e01947c285eb1e420c1444c832512460a3c30b81170bfe013416b8f790bda37547f8463987de03322f6c253082e246c34193ff20190c167a78617118617b401b81151baa0c122f6c659099a3d3c38081148bd7045c2fa84c7808209ca09dd31f1e41045e08b813b01390c162178ff0822f3f147a78065045a200c178811706ee0a52157c89904b2246c17a86811df5045e7e28116831300f40828092822f00f47a780652069013632c86350c7a18ec157804d04d23f1408b931f099a4104182809d06360622182c6350c7a18ec0268269027704ec08a41898a5e3e1209dcfc510d9045e31e863b009a09a415783110c6a3d3c09d9041277623342fc8f85063a045408b809c82770c6404e886b0229045e7a7835f06160074440404d855e0c4431d863d0c6a1964182804d1f0a04ec98f84cd2082069c022831b0642027408e816303f2045c7ec413b8c7618f40268f85060a0abc1888635064a0c74820809d0276004491e413b8f1622047a7409d8b9a173c263404d8c7618f40268fe3006a254431c85df0bd217ac2f685cd0b9e14bc81385270a3610bc74b82c71186044447585050a0e15c42ba901b176604ec0c481870a8a23f44348051105a027498b413b8c7a18ec28d82c70a4e3a5c2f4852f204e04440268fe3006a177c21788c311d6141c46588530b4604ea026c63b0c7a045432c8e810c6a32a431d863d009a14ac7c2404d855e18ec1918325009a4102157c63b0c7a18d432c8305055e3f8c6548f4f1baa09a44528e818a5a13326eac1af08e6010c7e048a58c7618f44528f85055e3f8c4a886390c6e177c2f480311baa4104446886f10ea21cc4758851125e3a0428c82c69d030444282813f0a0e1c7c390816b0ed61e54a144dd58c7618f41578fe30a320b1c31e863b060a0abc7f18635195201344528f850bbe23c42928e96995317342e7846508b501367ec8339009923c60ee87bb16f52296157852b1fc5223614f826c855f23c401c863b0c7a18e42ef85e90b9a173c4468f85085e230c46588eb10a632a49a58be904d222947a08ff5058e04441574ca991e200e42ef83050c7618f44468f85085e230c44c86390bd218d47a78923262609a44528f950e060cbc185801d0529229601c842f118623ac44c810f26520bcc0c3835d114a146c47d82c70a8a1412491c35506be3e5408782f2911b23c401c888d208204b431d863d060a18e431b85df0bd218d410f822726b21dac32d89231e9e1e2c5f48011009e006c134951701ea3a1c06380cb0b860802491c039085e231c497872126b225442e685cf2696375449188a31be63e541ac832b06be32a26f9c039085e230c44c810f05e6523c9944dd58b9e17349a585cb0f2a1edc65b83391fb125462e685cf1d224d2c746488d8bbe17a444648f18c7618f42ef85e90cb24c7c26690410a5e00ec7c2888da6b210bc32d941e90db3d3c435c065110120d639983f88fdb00dc09f45f19fb24d2c7a444c79f2a4d2c7a043058c7a18ec08a42c78b9a173c7ad934b20250ac632c932a855f141c0a085270b463a5a140c03d012909a62e685cf1d7a4d2c7524117808a17342e7934b08b63d240fc856702c504562e685cf1f6e4d2c7a240038b963afc26680450006044c995931f00b21ff411685cd044e200c2e78f850c2e045434580ab057e0edc1de833b03f2033c25f811726963c241bd8f411f6a3d34379803b28920e1a08bc90b1e9d045602c8f850c2e133498f85cd0b9e09a49a581171e4240347ca8f7904a6106c379868310da21dc08a81051d7909a602c931f1f0a185c7848f531e9e3d0479e825308361bcc341886d10ee04545f48ea4822f185c2e685cf26963c848068f951ef2094c20d86f30d0621b443b8115098e3af208ac29f1be5000e089932b099a4c7c02c85cb0c6a) (q (ReplayFast.packedGroup 6 0x77aa91c11d0615547e0ff80ccaa3704640b153cb90464f2a984d30900fd54460fc81630046031aa85cfc11a45541e0918514920f241c2ee55038e9e1dc2a80c0352a013b7e23780671dbd540603f94fd907e2562997d32f0bb953de0e283b6926725244994d438e3247021e5c3cb07ae0efc6a143cb9a720f2c6a954f58156032aa63c8a1298d53ce00d8090a9cf0ee4a3b81cd019d217602a905110ba01faa71c0390de64b72a70c16b28495366379810f05e9535e77f8430a9a7337c1f28c02a993327c5fd83dd191d531e4a3876ca037205c80d48838836220a78bc31b1e2d3d9601b8f6491cb13b447253ab89de4eaaa4ec23d2939171e3d785c6a4d31024934535b8c8a4d6a942c1252509271611e89c49ffb168c7fe488d8c362232a5ac105274921b6315886ca6cb18649b24f0b880a3c2a7dcc4031f715136070944ca82f06fca0b54998c42522281fc763207d4f3e1ec93cea09f00cc827485f853a217a1cdc3d107354ade11d9440a47f08f495b4969882e25a24abc25712ad0106020923ea92303a497d522d8b9648b27b1c0a31ec5522601d8430a8e751cca448aaf078627e2a44c3c507ba2772a39ca9f15960f444f0547184c2097ca36c3f307f251660e283baa893005c00c9332a85318644ac53a9809212dc9d4530789da33b2930c06708da4c1a323c6450c8e2032775c64b1dd5189e3139260a83f16e4a0f435b8e9e0d6aa0fc50927e54ffe5b484ed1c9d4fce0e38596a6bb20043fd870f26654d6e34286230c254d66326845ea6af01ac1195317849a0394119531386fe0a4297ac63d050543268648319064a46ba864d0f106364322863d0c706360c6487450c7a18e0c948d352f1a5e246cc19290caa5e30c6c18c90f4a5b3036414d8fca82e74c4414a817326b54a16113822524cb48cc186523b8b9e03a4119504584820632820c25d08421954068503f8a3652224e2c5a30bb1270e4e189c50c252c6611d824504822c6281ac6c90c25409e11e882327e5409605582bea03716943ca937d28fa256c10194729ffb06e47fe5005847a078a800c24709da52927fec23d03c93f8e40d948296f700dc1928b7a88fb1064417891b08fa328a7e6d02917663e1a7e2c5cb18c616bc72e4fc19036090ca36949a9f6b0c9418e8f109cdb17342e585ad0b4639b263cc5cd0b9631ac2cf8c789f0b16845f34e9f82223a7a7bcc43112b200ec7504f53865e0c2a746c4eb1aad3a1e088810f1f3d17ae087831926510ac632c82b1265514c63818744891f00dc932826c8563123c98f852b1e3a00dc28d8fff0222186c15880a30006172c75f8ff70a623ae42f58ebd29cd14c67fd851b1ffe10f432c807508ee149c812857120050ac624782b10c6214ac7468fb28563123c15885310a563c747d9829f0f0e3ae40d789508a63123c28d8003043e089c0968e871e3a3cb49f285311e4a3ca4798820111e215fa743c12d091e146c0518003043e089c14f8e871ea63ae475a93e50a623b047628ec9040207742bf4f538a5648dc7d94f4fa5e205021a3c631068e232279ec62b0d1621b277dd4831d4b23d44a34e8d86822322247c48f056200e430c842f119621dc051851b1f861e1c74393631e5a223418883190be23e7a743cfc3246e3b1a247c659265600e40018619085e230c475924702224d8c2478e870a4e3cc2743c5cb1d7e3c942b884ab0a0e17bc8028488891f4d8c7438e8d0072186421788cb10a6044421380a3091e3a949948ebd830a0c12247c29f0146000c21e8659091e3ac2752c319063e18ac051803d00ca3a947d78f8b060a04143ec8703012615ac3a24ea5853e028c001843d0cb2123a746c0390c3210bc4628831118e2424465887710a6230c47580a3009a172c33286630ece1b5475f862b1d1a3a5c30887030e8a1ecc3eb8ea5063e17c47d74ea59e4a3cc44788571095616ca74bc62b25e61f64748c6070d4d3a362e58ebf0222050413681d51e4a3f7c79888f10ae253649794e878cb24cac18880030c32109c051843d0cb2044499481851d0e0c1423b4e878b9a1cec2b64305807a0c1273ac631068248d2566c91b0d024ffa508c81b2771254619e838e91e33cc40ee8f188c231844788831f1f1d184618c83151e31123e91b93630a5e133408887871d42123c0c287ed06220c642f88eac891f48dc3c385cd20010c1603293b082730b5c15c40a38cb2028c266931f1e1214747ad861b04a6000c20c804d02723d9c3788f450a5a3d34308842f118614a4475891b1ebe1a049ff8f5302260b047a041398cb24cac051ca111e9a184430c842f118e24bc465885312a23d6c0518f5f0a4e3d9c09c8305064a0c8c7848f451f323d22182c6f10b9649ac39081d50f66172209cc0a309823d7a051c00314223d343088619085e230c475924712a23d6c4788e8d060a028c7a58f528147172c2e785710956140c2838e671c8a17bc37b85670aca123c5f08e750146090c40d8138860b000c5088f4d0c22186421788c311d6491c4a88f5b11e2129425e8f530ae2141c2f78305091128464a88f5b0a5614947af812d00063d5c50893e51ea528462e585cf098a15c42548e4f2946399a4a8c9510a323d324a8c6190c2210bc463892f1196214c2e685cb084a4b647a085170a363d7c7b3831d0de63ff2491c1851f9923c62e685cb0222) (ReplayFast.packedGroup 6 0x2e861ec83c3174114fe3a6853e9c2f385c25684a923c1385e8f684a723c9313e70b83c507ba313a70bcc850786385a997c81b265e3f8ab1ac4ed1c3558ce2999542abdb017c142525d82d64974a41529d90224a72a1bd5ed286d58c638c8811048a51fcb17c533290558b618f90f0ac57090411b8b2498b3168462c562984921772b13c93f0f79589608e95be920f206c3a68906ac4707d41285621a7c22d8ab0fc153261d549611b81352a494be697c8080ac3b0f74af8525f8de6497aae9d5d315b156963fd88012b491b8e2d786e2ac37207491056198b4638a2b0bd61718e60f1462456179bae0f0c7095615a35e0c4c8a1519ba256466c18d91f4ac270f1462356118c9a118aa8ad5150b35583e381830aac1b03a426e554d903a5532b05c0e500e5553e40e954e9beb1d343a78df4ac13092411e8243170d581e6e085a11b753a162d18e84ac0b193422d55e981ca05f40394e3b98ba168c71d4de982d605a46f44e2b8c3254026d6ce2b09d613c47124dab9b5236ac9058dacaba713945694d4387ae350aa02c23b07aa574ca0281dea5432024403880100e6155c21292a0ab1702a405382329673562cb028b38a4e7202440395e92b5249cab02c4e5166d580e035845eac031a3c15e55ff88ee15842314147a45e051c01655fd83d6033aafdc2f71e4608841bb555faabe15b2afcc0110036033aab3c7412acd5686ad08e18abef2ae42728abcabeb097c1308ac12ab22a7aaf9c8110b561762af8c5ad264916962d2937cabdf527caf6d223273557ae2d585a11b8d499e2d181b924cd527621294ad162140ce2d79033293957a634782baabcf23ec45e4bd389d62f4a713c0470131217612195911222252440d81691c4e2174093472d8e5a57963fd87f309821f7aa7bc3e905fe53daaf1c243103655141e988b92759578639687deaa8b05a43a79544abbf167429b55dd897e11daaedd3ef1919576613d94a0abaf0efc64655d5803e117aae9c23b07aa48820a3c1470361574612384ed0bb9078e09a83d5046e488445c88bd10b2218c0f1557d8e8255f2ae1c4e52899306e60d8c1707863462948c8090ff6201c40093332522097c13095c298370f541df8c1aab9f0ddc1ba817d258557361e28d2cab97073415e55b7902a04d42d795b6ab87570c1bd55c9a9021c6471f55c78ab2117c19b55c5a6ce1762ae1c2210775570628684910b2556fe0228162ab7b1a1435355bb838a0fa417b83b6ab7309741308374ab6f08dc2ec8911121e216443081e383c60632adac6850d5156ce019928b209d40d636690348af715ec26955b185fe0eda0c5d367031556be3b988b89b630f8c60e4a438482290a522c711290528ee3fd88010a161cbc3874a27884a108451d8337144d290e09a83d52701217642e95028e1b0984212870d0c2526ae4d589ad0c251f8e5218a450c251dce3a8816f0ff6200447c88a30a8636c427d82f10e1d1dbe3b987e30edd56ae40a95aaab5b16ec2cc55ab8b5617522ebc23d0bae243c4308ffcab5302bc15e55a79c96139472a545fa82e517ca2655a58b3608842ab511182d644424afc95f26f9568e5e884e517a556862728e1aab3f0f6c20746e38dc64e6aacec949127e566e38c9588ab2b56542b655998a32155aacbcd5709ca3552acac509066d564e2df93e6a997532c3b6559190361772ac7c2f724e156360c0837aab1713cc98353af846e20442d786e30f894b1696293aeab0b05bc2a1555180f6049a42ec85d26d153b626086aaa5e3206c68450b3a5e242ccac29148a19343248a190b1063a444a9d1c05729da4e8c03f4205840a5542ac4c7bf0fce1db2ac3c93f0f89561618e83252229560e126923aab034a040c8557f87ba4c92abec5c50fbd55ee27d9579825a14daabbc2f71e4555d617b8f232ae708841bd557182d20d6a9d7c23d079a4eba73ec3d32a6939e673e84e51cf155be1218e26aadb207c2ee50c7903e1752859d2f1216542be86390ae9a5308dc694818caad74d2c23b556989d654d2713ce27291d559e1f787dea613015c9849526aacb04640c146e1903e1b82159c87f0565558e0749562a4bb49740c85563815202b491d954b09b95586284856caabf14742ab555d8066413c02b928aaab7206caa4c19124ba1db2a9dc18106f1024600e80909de7190c7795415824a55225aac1b916aa4df2773c4e519e521963c7867c840b098c7739057063241ea0f4c39f069d079e0f3820303d1064e432949c831f064c102818e83c708240f1513b91460d6a07ec0fd085144461209414a15f44ec857831d222138d6054953a9c5738ac2728e34aab307441dd555780e24b0aaaac33d0f0e0e3a041c83f010554de0369536aaa70154a8048798c7a414443c8662aaa33b9c83354c1903a0904a604b7d96fa13945bb554f8482553691085330ee1552e037854f08c155261d0830caa8f090c3a7816910361774488954590b2228c4a4954490bb00c442e554586b6063418e876caa87204438c876caa83206ca9fc2430bb92dce0088b72aa531394a94553d802254caa9dc1ef018d54460229510aa731e54490528f90f62354947553786ca0a52a9ac249279554ce05481ef019d54c645194a0a9e7004ca79552f80ae545aa60d48f29824882a96c0db127954ae1d282beaa5309049e55369a6d21772a92c18d0412))))) (q (q (q (ReplayFast.packedGroup 6 0x154e2a9806f08c15a2622d96052d0f194440656858c8e19d2b3ed4c32cf95a0e12e82e0ad034bfc170543da87a0dea035c06b08b959fe1229220acfb388c1df8e0cacf705d40d843018c1a183c180802cacf318242fd86a6acdf59bc26d45338a661032aeac6052ba959deb3a8d1d1a8a0f5c6b05675acea369c1ed8dc0aceb0f4c1f08e22ace705541004a33946628d401656718bea17fc353566f88c201ac43e45839a32160c695566d80ce024aa28c23907ca2d52a25c6870d4d4a8639987909153092495042d38ce219ac068420787820a8c41086b911520b4c103820b28a122a6448888f115222d41ce82032789500636e944b11ce225a5facbf52759050e1588058827b2084a00840c800b050c002813c90cb1bac432477b8c4617fc343877b0ced59ae10584d298030f146004cc39806337c1e88cc296f7187c5bd56498f4a5922b15c23f2c55135635f84d4911b00cc44654f78f5253daac9c7a32b2554ee3b1953aaaaf1954aab53d787da4f5a926c421249911f631d847c9e572044795546188125182a15cdd9285559a63a08352accf1b4436282e69cff1b9473f56658cbe598e72d85a318c959863a0834eacbf1f743eb8352acbb47548ad829b2239596e40d85d88317090c0c556598bf256d28b0d1610536448ab2bd15d23b60a6c88f5651802a007404a4d699ac613ac6b4564b980e331c1e18cd2ac7f339c2788ce0ac6f13ac56f55cb8ab60e32ad7c1912742102aa10c6211e7f00ec79f4c9ba842326aad2c56507194f76294835099f733ec8bcc4f127b9139e08284e6a20702b425e80cea14b08ec85250c786560dea41dc81f1076431a832d06522060a7c14c91788c9f193c1485399903e1b7e9cc86dea14b4294b2155698a4a1f7a746ce8d1ab9557e6c18d44a8df360c6684ee78c36015c9454cfb9dce33eaa10c4eb19294f762758ceca79305ac2a0539799c613ac673537f981e0f6464d535999a232441ec8c04a69b42949e25177aa6a323a5e9cbd317b145a6b1f8e46a14b24ecabe4d8f814a363a6a7cc4d1a9d41ce9a68d96a0cb41cc832829b2149453e614914789d6308a881d147053a440a884d22f267144061378621007651ba84bd097071943f6088861d265143de30e914889cf1b9c273509f86a6425e1af8350a0d31cfc82d906921111cfe39f90fb053a448239fc29f0532457a322c64f2585139e39f84e7020e425c32285650ced425eada90970da20b9a84bc4bf09ce040426084bd0176030c342874108ee193421095e507d6425c2a49611003e4f7484f5069853641a284bc3eb08ee1fec2c99097213f2024403801d00de572a84ec2992cad1cfe0838101263e139c17382db0da242741f7873ea13b1a8c316862308ee57e484bc5592c2141c63788720a0d741c484b905d053641aa838d07122620a7487e507185320a7c8b448d991b21232837cce120db1394671505f8782381c2728e049cff1914559c6230cf124e614f928a8e7f1fec3f9873f0fbe17f42fd85f91012201c9f780bf017207ec0f8835104660484918830e8ee70f0cb25472da64a323a367d15b223a0a6484246cb871a0ca4ac6454b8d924ad4b064513a13e41c2273c4e7097e1b9c35187412bca0b9c36786790a261b441f583bd09824f24358854b1cfe15a41bf855b0676582429b84250e5a207c9cb84eb1e1e2b5c7268e1b1bce355c9e795af0d951cb63688e1f0e5a54d428687728a9712fc37382e705be1b441de84c1018202ec98f810702022024403854b02b214dc21281232ca20674039802d15ae2b7cab48ab28a971b441de84c1097a12fc37386b1100258242b696370a3a557cad2854b0e5a207c9cb8e5309d63c3c5088e4e8e5b2b7c57086ca8a271b9c27382e70da21b3c289845a89cf4f243738685263e1ac4354862d0c4624e483686d12582139c3968c5f1c8e355470c8e4107b213aca1044e799c230142d684e68e5b417c396909f1ca31394728506d8dce0b9a396d05f09e2427a289c6cf2a961b4406080c30d46041c2109359003e0074365851307d61cb249cc2df05cd139e6688ce719c63384273957d26fe24e2830d061053a0a7c87b5061a2120a648a7505fa0e24274836829b20c2129c82f506da0de129c836509fa13e0a7414f9100a13f450414c9176a13b4274253909eacaf015494556558c364a2e019928b04d9020e4ac80350105594e01c92dcaca306c41a78261245d593e8bb84c522e9311e6238c531a8a0f346fd564d9c3e13c470c4d3b911e1b72623cc4707b20f0c69d4c47983e0f04623564b836e3c7ab24c3eb07715666acc856c9c1306e40db8e089477207c51d4d4187860f6469e4c4d9a8230a41e08c4cac8f005c01280ce947713c49cb454b8ada152c51d83310a6d24ce4998e1e8ee74eb49928f0f0b461dcc45c564593e6168c58556439042104ab20c621283958fe2758e4086b31d3c1ac4f17821e3c5aabec8210dbd4f261f787fb0fe655f2950d3c92545144e34288090ff6201c0718233097a130405d81d30b26152428992a10c9e184a499c4eb1c3523de47b888705911b6e49986daac7b208436d4e7f8fe620046fbc7350f211dce73f87731bed58ee24884dc9a830f641e18d40a2fb0a8c8be56398176030491856379012201c25f80bb0202041c29b81230a961424ae5c1d30465478699b95cb2619) (q (ReplayFast.packedGroup 6 0x40c425388d912b2131446188cb202e210c9a58f5f057201544199501010220b418880f5030a04c4a888efc98eb04e45d98f8318ea3b2a6eacdd517d2405a6eac467200600ec09c8dd500b2050c02f8f791f0631d47658f609ef304e46ea814300be0164233900300762ecc7b0d0232062129c262904d24fa24a26eac4672006172c8188ebf2046227625384c52932230c4179247177a3d7c32580652586363c16b8f8288cf14ac09cd04902723e0c1618fe508ce0c44192831b1dfa3e8cb128fc688cf3e0c2e58ebf20461a0c0529031209217342e784671ebe4d2c80b84c5113a00f4082806501262364239900291b3129c46c9498913b40c42e58ebf2046131430f82631d92227480184a711b23de244ec0570b963afc811841b0c3e39bc25f889d053e11c402c489d8066094c136928b10de03d441680cd1baa07e477e44679f06172c75f90230d06106c81890492df2187c12982b91066400c73784731d9200cc136886f123618d42334833894e508215cc29b0532016476482af8dd6233209cd0492dfa0c946ea88331766408c20d96f90c3e02ac44e82b91f463d8444c82af05ea18d4233839102723d7a7b0c0ab064a00dc30f884d10de09b481e8f6112163d7a81ec61f064a00dc437826d109a0ae4055822d100617fc2fb8f611ebe0b5c9f682911d920ddc14f80590f1e11c499a4f61806e375414c8ec924f252d215cc0ab064a00dc5d9902308365be430f82531fea0e7c81e82bf05721a042ff82d71ebe119c48d884d10de49ac13681d505325bea233c5cd0b9e01343218059202e119c22d489d81565bf40969003113a3e8c7fa8536913b5bf48248dd52df20c9401b861f208e0e4417a8f6111395bf6824861f10663bf434596fd00b2188c37586a9094a1a2c05581f9121612fca5a8a871ebe400c76480f52dff015414c9500adfb3bf4055804503f2033c25280ab208e12fc1cf90031f460c6ca10829f2df752d47644833a0921ff43fa82271fca1f7c055868b1bc60afc7af83b72dee016414d883302263f1a419c3212df2187c6ea803704da123c43983e510655bde31186eb0d4d31d61618c749bab044408796f68e03016414f829b1f8e3b240a180a320921c0419291011baa400a380c7011df95be637986f12def3e8c7fa903cac4313c4b10559d902e103c45c959d116d5bd63788506ade7555c0798670ade316bc11e9224addf57d495596428e4f1cdc3938612addb192422d56e1839e5b82b59c03d2d655bae3ec86acadd31e9cb668598adbf136cb6f887cadb35b6427056e78bfa1ab22cbc7a30446146c2cb56e583a21ebc1db56e38d9a114c27056cd884618acb6656e1839600b2b6fc22309b2166a96cd2d90c255b7634484a0adb7136c26e88012db308a42ab4a8589b613743fd8a84a8230744a0847a78f4e1eac30956d78d8a21f2b6ac61f0f760c8483856d381d21382b68c2d72aad5b3e34386890b255b363448612ad971b9c40656c9820a025a140c1af0501236e47488daad8f019c2348094ad8b1364b0156c3888e5242b60c1d501ea0332ab6c0452ad958960fc81a72c495afe05696bd808a032ab5dc4bd2d7302b406556b7864a2232b5ac2cd05d13bae0328eeaad6702b4016550d8c5a11cca8656b188ce39bab57c0a7015a21f2b56c4651cdd5aae2398e6ead5303d417756a7897e0332ab6c1f922053fe631082991ff15156ab694550a89588640f85daa6ef1b149bb940aa7c358849f084ed1c81443e20387591019361605b8d848ce301c4887466b8ce219ac30952c98eae1e42909c017004a032a862d213052d1c26384832506364312887c65508bd42b61d392c88e1342b418e910e8e0b1c24382880ca4471d6c40687090aad0e76911839cad4b2f445b1807b19c15a8e37f86fd101958be122881d2c5e104a0f2c23907ca0792ae0c7a72b815a863d283baad3f09141ed9220a743052c0ad9346a72703849c9489b9046092420988b912921d343b888bd122a17740b593a10e9a208c12483fd09d61b5c81d8413117222d442c88f912424114a5b949b0dee15cc08880571135491645c88bd11f22454a5b95d12a4e491449446758c4619d2b4ec7550ea6184ab4dc43d28cd5a663459024ad2f20a49a787530e4a1e42b47c2452d1d5a563a68770ad270e0c33e569187024fc2b47d3c301f55a3603d93a1a90e4e84951568185d603cc368968109bd5a2e9d09642abeb207c12384f70bb94fee35f8403117222f445a88f91f7224842bc8542a5b3009425045478a8e03a4362887d2922173c12680c327f6173c36292d91d7e209c737869d2d154fee40286510d12486c95a82330aa648b296cc82712ce20343d192b4952b101c1c68889a5b23c4a2a3c6970d8a1a84074887d0a8e48b495a4547a9221084224869d0a8e034434b8613104e1b1435080e910fa173c382880d2d1a4ad22a3c8270d8a093437582e32922555c35080e910fa1a5c90d8449088e10f42e7825f004a4fbc250856f245a16fc3d1968d09f608cc40681650e8e151c23682e31111151e4fe8a0314020f042a348898e8e059430784fb04b641a41b48765122e0ef454a888911724eb49fd55e784ca0b2a9fdca512bea4fec5164a9591f2228c2a18a9514ba09ec1ae45479406283c9d695e70a8d5a3691688270d3a1464b45d22d254e099c29181f9267d) (ReplayFast.packedGroup 6 0x108c212823d0b5e17644868915124a5314b854a0581f6294c21084230d621afc26d8abc8bb7281440a85db1586156c55f80fb14a6100c933816b02de26dc546875926865a42502c0fb14a6108421180d501c2544c4c645db8ab62afc2d788150bb603ec52984030842108c21294110b6a2a842c98dd9036e1fec11184e3157a03842b49299136d176e3d986a50842108cb80823d102a2ae42d880fb14a6108c2128abd2bee176c486890f11c224fca268ac328222814550570f8842108cb805513ac1a2af207dd5132cf20b8c07d55f59bba57d44fd551381f65c44b878ac3294a16eca89570fae1e278c2d1823d2e0a2af407d86df2a265c461718ac6aa2717ec30495128dbf1a8436f8ac6ae1f03ec17185fb0c12030c354503d8b725bf2818d03d20615c361b382949547108c2128aa328222b7236fc6b7103e13ac36f570793b60cdc4f655f58b462c42a52c423084a3b3a9cdc6b70a0137762d785a113e103ee07d8a75804e0064065459b884210943a7874d151a0cdc55f40fb81f637744c69705157a13b4123841f084a1a845188acf102a4e6c487893f0b36278cb7e8ac30b421e549be87bd07c21c4453a945182be14da2cdc5af0b354e6e91f94a52e0d3776b828abd131a03ec276859d0d4228c4567859b156b170c4f1459b848e20542ed890f10c2108c21283e503ca51446ee81b315861e4c2cd4a0587a24e6a07dc98d01f628142b38ab481f72b1cb828abd09de035c12380fb0d5e244cafa57058da25c12b85caa10f2a5c26a088ac2ae0f2b0cb7e89e2ae0b108421180f309c508661108219040128164c689b700f62812b81c42108461b1427157018d8a136ab7ec1c71bb1506ea01941b0db9493e079924eadf7092c0a98200adf307040a58200aacb2cb46478bfb193e0914ab241e983d20d4a6a1cc8f193e32746a18c88adcf092ca3c56bf8c561aa2853d0a7064240c2853d6bf216a0c5c85356bf862a0c8c88b47d38fa61f2c40656839bae3012adbcc071bae33daad8c2f7071d56463e68eeeab1b13ac6715587878a4e6aac0c59f196d4a8641292a09be3162c29b47098e1237c2ab2c5af28820f74ac388b6aabb1a14343880ca9bf05a4a4354b587c656da7a3c6211e8d2cae1ec8b2aa8eb323c5fd8dd7193d3f9e2fb8fe6a89f071c3d847318e4a1cc43094b5389e62d4a940c16b03224a042a054439062178a77fc63d1dfd50760fc95bea7e312f4a2153ed8c3a18648ef53e58de60bd29edc6190c7a535a956c62125593d3e0878f4ea76705acac094b6a67b03a4b6b52e388f612c295ec23d0b46176a93cc2472b2149166488b4700f62e9287bc7632b19430e99e94289be337c489c5049888e5b4a34ac6910b0a128205bc0b70d2a0af281ec31b06420c948615031a0620c6418f91a0a063439418990cc96ab16a45aa50238d8a1154270501b853e557280bc6010bf219ea804c5cd289d400e919830e9fcb13bc9a64fd3871e49c20e5c1cb0a1e16527e3c2dd258515562aa84629b2b0e84187490b849a0802391c2d71b2a242a200c40102d221a206fc72301bd3ec611083b69f47205c0dc85a91e3d3e0e2cf847b1f053e463ae837906f60bec1c74f838bb651d42c04f79853a1dc27bac7a92b613d86b3893149ebf204c9cd4f3180aa1864a8b4f1b897a5afa77ec81f2bea13dc9714ec995722adc01649bd937a26ec016418f831e09049ed4e71aaca08ca709c60b2dcd34f67098d6d078a34f2709c3db0782384a6f8c2630e12469418c90e69bab188430d91c89b27186487b4d6988f6406a696c5ff0bee19da686c6050bfa19da352c6090bf61a9263ac25f2d05227617c837290670a6c7b242ad90660ab498f8405042a099ca7d8f911eea0e4ca6f8fd2906708547c8931f1f6220cc3808fd290672274156d31f04ce0ab406c8405081220cc686827b191920ce20288331fa607e463a83f0855b4c7c10a82671f22101c2028d2d10663f4c1568c7586763ec2156c407080a34b44198fd3263e3c6c6c9831b1f620ab48044833a63e3c6c1618832913b0e4c419d4fb1ee91c0619d82668bc718f4331442d880a101c196830685731e0c9d9426f9172252447c885904925bbc40d94b702d65a547f1968d290e185c02b9244827305d4203880d27e20dec1be83af250904c6098931f1e6104c62f180590c3609bc15c8139200604c42e7842d206212fc2788d688bc704e4801846788e239ba15cc2b90c36119a15cc6d5057210b4233c6eb00b110b609c900327ca408c098804d0cc6249c496882f10ee09ac82780011d92178c80b8929098a40c215cc6eb04df04c4380413982721bac09c86d505723b24310813100b21c040268df1209d04e609c8467206104e615c8ec9027218840988959283a232c380829910ee3d7c7e3826f0c960c4495e9049064a0c8418d8efd1fca3e8c02281f905de047407a8163030a10b2233c5cb0b9e129425392d120450ae6310803b0262172c2e782b90e0209ac43a8275086212949689031094e408a15cc5cb05723afc81142b9a062173c76f889d202d04e62e685cf00aa015c7384131826250ec1668c752046375476484672006188409c82d71ebe40c414c8055094e2564461923920a20a0c02c86350dd64af47e3413198ea408c6ea8ec908ce400c310803b082e094c2e685cf1f060b0c05286831fca))) (q (ReplayFast.packedGroup 6 0x16742ec8911129252bc3b840518486205420a841f084210940de85370b3a1764488890d1292014447f94df0322276c4b88165041208440b581670b8616e454b8a911532155c3ca93cd27161d1c490847f08021db43b886370a0a1c5c2f941bd825a057c0c6816913b5014612188150622105420f84251146014420081bd02d21d3cab89503291e06343b68259021e185c14e863d00aa04b4018926b0a6e21342ce92391132246c2ec92f505a2243435e94c4837b2054028840111f2090c188841f084a276c4b8815f0a6e16742e185d91522243c46f81bd022200c40a0884d109e20bc47588c70a0a52dc7f1969526ca1c5c651847d09ca12ba200c6f50e261db20dec7b90801014645188f904860c44a4d8051031a05a420040518486205420f8425025a00c429b859d0bb2243448c8051021a05044268899037a26940df82d108032a5c2ac8a8e85a31d3cab893e50ed906f620a8423084a50442dc89df12da276c0de8f35291d014647f859d0062108c212938b134a50442dc89df275e276ca6287712ae21004a4782d10c6e043c028829d05060504428887a934b2c0c2ac8adc87ff273458b824310360ffc2ce85d9123222fca2f43ff939a2c5c271841f084a14dc096815f13f60ffc487886113492406210842502d605a448049a593f6274c12189a503c1274e0d981b91bb22c424d2c9fb0b4657d4a4e8dd9156206cc52483cd03bd0ffe40d82430842108c21289c52a822c44a4e8dd90b262ac454281b304421fe43c983ff1602155cae884eb1612269458a816b0e9a0b8c13f8a6e89c71c4427189cd162e090c40d89d315425bf45888a3f0bb2167c57880c32cf22694b8795d11601274e2718b1710362734121871113f6274c2ce85d9147f24444a48a3e93a7274c07d8a6f157a253451f4abd9036090c2108423084a24544e28b111bb2164c54281b304421fe45808fb90aae05ac5844a3f903610842128a3e93a7206c1218421084a274c51fc76d1fc61d3c48049d3929a253c48a88bf138a4884a4e83c31561138e51f8527157a138c07d8dd713a5138e51f8527157a20543888423084a138c2c995f50b3658249a08911121e24644a4893f117e50044fb8b0f07ba2b1aa00d441275e1db2271c4e31bb257d438887932a26506c4e94a278e9a1d3c51353af884210943a6874f2e0d138e3fd87930ff220542108423084a06cc11082230aae138c9d785af134e27dc4eb89ed13d6090c201816b0e9a09fa9d7c4210ff2109411085570f261c44a89859b26820f7448889f713da38fe4a48fe2957b1c4455e88150842108c21285af1bba269c4fb94111bb2164c12189df0366088411187f90f261fec1ff84e30aae27ac4f6816b0e9a09fc4eb80fb1c7e567a13fc6bf04fd2af640a8423084a2af41f29401134e5044a7e4abd88461094a8987930f2a164c58789f1275e271a51fc7110bf6182455e88152dfa28fc2d095f7161e271c121859b07b6567c45c88b7129224fcac44a3f947e589c9a0859aac4f20544878919127e22fcb1382432b3e166ab13d6fd138e1e54af687c0a8bf4a8c2cd4a3fadfa205430685fb0c12180c4d5945f147d57deb7e85a1147d57b61ed859aaa275bc49128243134d53f64f8945f84861e542ec9627121d506e1ee859aa8030f941e789dea57b03ec4d84fe58d6e3f9294cc421084613acb068ad8a0670f747d14fb18d62136a764c0e909c52b3e2e089bc9593205c2064ac78f2a205c3e04aa18b862a82561c8bf256d29361fe840301f6293255fc4c1019d2af62e186ac9573089c406427d80761884255827d05812ad63ac8374915f07141d9409f813e22ba529c0d714a629f4b828a4c954317ec30486ac953b1f5c3564a8d902a499a529c0d501c2261c4718a7c946320548194a0581f6295a4f1c2f706ea0dcc3fc8fb0936f1884135498da9fa020206ec57101b9256e32195ec92032a7419b8b088dbf1ae451d46a58b3e517a2edc5c52415166e2ed859b159e00ac01080270032238c55e86a51d92240406189e3047a1b7a480c59b159e008400c802b004e176c47186a51d92240456185a30186278a480c5bb2949238e21084232c191a962cd8acf0d4a2b0c3f0c5b729491a9625295f7157a166c56780fb14a6167c23d944d28be238c4708aa11202243435289e327de0a84a0046a5a5721f8495e45db81f60bac2cd8acf0042006401580270bb61a8476445db8bb62634352824701f6294c2118425146250fca0d884505462384550944d2e1120ee12380f88d4b13dc2768ac70bb75c3c55e459b902a176c4f18a8d0d4a20ecb7e8ac30b42166c3de8ab512b5166e07d8a5308062a3450286a51076176c4f196fd1586168455c859b1592156c55f841f084a1c4429b812d02aa1ee44db4ab9902a249455ac9150ba920ee41d8ab48d4b2ad43528ac70bb6278cb878abd09da030c4c64ab58d4a2b1c55a970f2bed2ad655c86a5158e176c4f18ab52dfa2b0c211970f24162af255acab90b561a9456380fb14a62ad4b878abd289a11ec47184b191be12c255ac5db13c616e4561483b8bb62ad2352c6a50b3a4a64a8980fb14a61ae441d46a58daa176c4f187b32dfa2b0c2d0929901861a92a89c421084613aca89529981f6294c35c898d048e13dc9cc4a8d884610943cb970a8bb728142ed8ac91022166c07d8a530806) (q (ReplayFast.packedGroup 6 0x23d4488949b296e596caa089c50aea138c4f584cb10cd078e9b3965a81ab12bc258820d000e090c40d816b01aa04b49b481e312fa13cc27b89e70d4227d20f1c243103606e44e285a3258d0356121881b0e8205ac20f84250a6e16742e0965b122223e4a5b80d503c61324210842301a6132c26e8ae909e6265a06ac911114624344be84e309fa20dc06b80d513d65c144eb44fd836606fc4ef8f232aee0bc4ab889da89c70ff420180fb13ad078e121841f0e82109429b859d2cb6244447c949b09fe13f440d816b03c6132693383fd0b35078e121841f0e82109429b859d2cb6244447c94b70f66138c4b5813380b6090c0b5874d082a078c99789070266185c264952d0e41138e121965b122223e4a5b805b0f66035c99789070993185ca228928895f05ac258820d000e1f8452689d9095e29fc4c3881b14a6499a257c20d09620064015816313b21d340b5823709923f0440d896f149a001c3d9841511c629f40f184af265e241c099812f0b6e1bc430b8a7f0e4254b493344c9800e10842118533130e583453e84eb09ca138a258c20d000e11f44d984b10992261c299c4f309ee138e53c86a11505132621084232c1a29f406184e514f112c600385c5095f05ac20f84251036090c99793690e2255e223ec5c5083e10943a09450841b001c106847d09621324257859a89931a844e480c309ee25e2257c60d0bf6182430184ae89630834306802b004217ec01386090c0600644de847f0b3612be73e89aa88ff13cc272897911c6270223ec20d000e11f4188802b083e00642128163134e14dc38894a5138e206c4e28e3f122111f610680070c1a17ec30486030b8a16dc4d389c7103626ac1ffc3df277108360b5874d0b362074120820d27aa0fd642c8949031a0c8c3b6420d8482207420f842524424e0445c88bd025a252448a876d0e220832108d48324b20d6a0f1c41f084a206c12194cb031a1c4442c8537122206ee2ce965a800f078c524800703c62a2458b81bb139a240430685fb0e8a107c212859b103a09041e99221270222f40968915041b14dc2ce9340837706ec0f1c007041a166c1fa81e313660904acf88bd122a4d042d08dd714fe40f44ec41e3800e08342cd8817042217ec306874507fe272ca4088bd122a078c4fb903d26e62c3a0f1c02b083e006421281d503c6058caef440182d641121ffc81707fe10042999542880318342fd86090c061084212874d0e9e270c19b89b487ff0904ace43f5902e18342fd86090c0628944d687e3144e5722168c2432be50836003820d0423166c1eb83db144908362cd80070c1a17ec3a28019246a00ac2118425041a504481e830d07ea084490c82d10b3a4c92168c41f084a069c29b4211a7ee2762106c60d0bf6001c3a2841f084a4c942ce95f502aa14da006c8152d3e4aacae84007800e00340ddc56715cd00360dd800c8413159c57141bb837609242cd41bba07a001c40a802b0042009c00c856715ba16842ec890f127e28ccaf6937c801b001c006856713c90036a0d800702b2159c0dd8209001a2b72104c41f084a14dc2fd86090b6a1ab20ddc5af047a1c4491287970f2a2a8a0b3c3e91b9501461fe84031409001e1ff8051000d043606a899c80a316bc40a823d0bb2246445f92b70b3500362d78815047a4dba003c3ff102a138c0158021004e107c00c8425000e269c0af85370b3a170c2dc89bd138e1e5400689c109ca11ec40a85d50962243a006c9cb0c1a17ec30486030842108cb8289b1080626e42ac88e3138625e43a682470bb20144486400787fe138c20f8425000e27dc0af85370b3a170c2dc8aef161e0034583855915c5003612188150bb22434470891110b21e540b5800d0fd6043457e84e51f0611ecb35410d91c62864a43400d902a176448888f90f2a243421084230a8613f40068afd2e0a29ac20180519f622482006c31109ca11ec20f8423241e43acb2991fe800f090c1ff881509c6107c2108423084a001c42a885911ea2444aa085d90b3a14dc0af93af1bba50446ec8593150a277c11087f913d653142ab84c9296e27b2003c24307fe20542718311082a107c2108423084a014419b82d102be14dc2ce85c30b721764488890d129223fc00387490e961d344ba8aeb160600343b7871702ce521c0c68031021a2134427882f1236231c23f842f29d647f2086c14124d606ec9c5400d8fce090c40a85d9121e24fc3b487bc800f090c40a85d91222252447c8421084a0cdc20f84230ee20434003800d04aa09644bb897512e605ac3dc94b7290e0504426884f105e231c651896908f6468c8b6835f2385043640a82430bb224444a4876d0e2e1c4c3b8890d11fe23e420a820d0fd218dc0b39487031a00c4104949b15d62c0c9c5857d021a11fc9c88140841300c431b811124d6213441788eb1236141435d8ca3296d059e20a820902d6059c5758b0327164f34282847f0be5083640a82430bb224444a487710eda243447f88f9122a08342578401032208440b5847c895f090c40a85d9121a06343dc821108fb54e4581420da9362c0c3ca938b041a2492200c0310e26244447c8915082a107c211811124d62134427882f11d6231cb7a850512d21e54a5b892500ae328c7f9848310590b461218815083e108421293af13da05aca43818d00ea04b429b856d037b) (ReplayFast.packedGroup 6 0x228c1ae8a9727d226d21aec60d0bf618243019463138657644d8402b800e19cc20f842100564c6423b402781f6009c23e80190b361084547899129220b8c56c8a5701c21afc13d82d5111e22d44a240fb95c2006454d847d004213442b38b0513921d440b7948710aa216445088b906ba09ec533894501f500ae2b58006804f10fc010859b01ea12c2010c0070ad2001c2b280750032009c57080210c060a545049345095d009e01380210032180c14a800708421e3c5708a0913722a3c171807714ae09ec0159173053e4d1487f402b80322a3c57082e314ae09ec210949115b2108c212964f0c3200aa212c41f084645b4262916e805709ec00387670c7619844939393105e224ca988444804f15f44dc4019800e13f41bf8421084a0cdc21f878f09aa2b8453b85fb003248d42cd84210b4e52441718533004e182415e9343048200ac0108019084610945048adb1466295c56c906102d60f4c13282a308162a8c45e88b51f72223c9c9829d228a15dc89e4533848200ac010802700322b6c519816b0a65169e2cd824128be22e442c857d032205ac56d457d932201ec504457b904622a2299c3d32b5d13f600384fd0aca2b8227ec59b09fa14cc003857d082a4d0cb8293190842109419b843f141226e456d816b0af515f698c816504525c0c21f8a09137215ee120857b00f626422bdc42108464204841819110b61abc56c84c5255e2642299c0070aca001c3ac882909fa14cc37587908a6700640108095268a001c3c182e3268641a450444fd8ad2001a271c8e72b8512c64c88245037a208c2ee84b112262b643579705120a295a26ac007087e15a44dc44d18abe001a264c8251bed12c606b84ed27065742257c6eb20d111fe3fd87de88fb282421fc565000d10563ac837887ff20542ec439d806a26321adc40304fd08263a7876c84071fe43ef41e18372169c1ec8f1e8377080c1ce412f8cbe553206ac2412c85014627286a4800f166c028860d0bf61824301800701aa1f8a003c00700a204bc57e89a12a6a13dcb878b12825f014400389a109da54d2093c43f09fe4c9a003c0510c1a17ec30486030fc6001c02881271396090c2cd88232c520354991400780a2001c21084232c1a2bf427584e516261a84577412780a2082206ac051000e0f4c1ec802f08fa27da028c0510ace0354028855d15b501460978559084204bc21184252db6001c02886a12ba61b5419b881b01aa1f840dd835b122224344dc899115ba2a3c56c8ad3129223843a795512ade540c093944d0eda185c43c41bb81ea26e41ff954080a31084212812f066e035400387e108460784b6d8051037603d440d87e100560084013801907fe55042ea89c70b46167c4d380c313790ffe48688e11222252440d89b9151e2b640b4874f2ade540c09382131ef200c442e93a309a9014640d94bd06b62644486824713722b8456e8051151e2b6447081690e9e1adc06b88370af624821add54124f225e2109c24326d107862ac812f81aa04bc58286090c0617ec30689c30486078457a820d89d64e6a0f0c42108465c14b068a5f1dfa2662097c6090c0603542fd860d1386090c00387e1160625d440d8415083e1084211812f0d425c3c5758af50b3e482c272847b0bb2171490391ff121a27b42b684750a5223fc95c920d21d61e6c3cc861926ca18ec9bd412f8c12180c06a85fb0c1a270c12180070fc22c0c40d856d025e16742e285c10bb227b4575891103722524121881b083e1084b87847715ea19642728f830fce1dc2097c7e11606108c350970f15d6482c57a40d5825e035400381e1041a264453a821314ae3bf43508ae0842749e448c88bf254603ea106c56701a907862b381bd932213b427b8ad92e1e2b82097c00701aa10842118567025e5834ae986a103774a64570412f81aa04bc00341338b8a14da097c12f1036159c3f08a7715ba04cc4f283ff146904ce20f842502aa171429b87110b360924997412f8fc2107c212874108fa05642cd85370b3a159c56e89e500560084013801914660f642eb40d5800e1f840158021004e00642108423041a12c406a89b3138e269c3a081b91036168c086890f11be04bc2738133037626f49718ec9138106ee003841f084a170429b812d24ed04ce0158021004e0064210842308fe58344de89c10d4213ac4e4412f8fc2271c4d3810d121e218411e85a303721d040158021004e107c00c842512f20784097812d09e62b3c29b412f92f21f844e389a7021a244c357823d0c1a17ec3048603142226aca1f83d92579043640d89c481ab12c400387e1083e10940b584af0e8203544f88237021a215448681bb0a6e04b40c6410d800e1f8425880d513e208dc257816b041a228447a810d025e2be4b828a63080620dc0d981b7155655dc7918a9905e20d6a097d49b0f6604bc3f084e509d62bb43508b0c825f206c11b816b26d24cbc483812f2dea185c475893d20e10436a5b949b000e1f8406a8977096227c40b5820d0e9a14e43d9841f0426206c2b681bd2a82244448a8859021a2be426889250dee138ca58812d025e04ca086d70511c6043453141bd81a6108421184cb09ba2be206ac007095e1d040b584b10e9a14e420f8421084a206c12180d50ada238c26484e3031a04b40de853689c701d4a4344c98486206c0b5885510b2)))) (q (q (ReplayFast.packedGroup 6 0x64a35dc7e10736098412f83db07ca1aec45789e08fc30e6c130825f15961f841e083d9155e22bc4fc47e194361f844d1825b0c16097408296f720d51f8609e82cd17d51f0640b967f256e25ea0f3c26104b6079c3e2812d292d1efe46e8d8e8f7b04f416682e48f33096c12e916522560a6c37591f287370e6c09e82cd13a21d241724769849659ca1cdc76903aa51cc523826104b628b45148817256e1e5c0db85af117a22d445b8863114e24fc802839b0f8204b418e871106a228823b9c13d059a0b9a3b4ca4704c2097c1d981c513a21da41ee8a2c8ed3098412f83b3038a03ec5168a3d1f462742339c23b1e5d15f6130825d04be0ed41d987f92ae515de0b588150e9a556ca4387bb2b8904f62bb813d0ce615f43b984ed12fd15f62be82e3141a13ac50a4673827a15dc3b4897f05c6039c63a89fd1406285435887fb049219cc50083c1269919ce07d86730f32284c1de89cf0b46509a3b4c769027a280a3b4c7690aee04f43b980d7104627f41e0942c8ed304f42bb8769077a19cc50047698aee04f43b4877304c2097412f9427275a22f448a87bd0d8e280417080fb0446284cb50900114351ef613085fd0c162ab407d964527ae1a9a3b9c57d14191da6123857d04c21da4a138fe5154e03ec57b85a30b4227a49eb8afe8ed315f41de867327562a9a09ec577027a0b8c3b986eb0ed2007c00b825d04b6247c28947738aee04f41718773131e1594171857d132a263c27289930f7a268c171898b133e4a8c45e8915086626041ed88b7127e22e44a488230afa007c3028017264a14cc2ce85a112f6266c07d89890f2e1bacacd87bf130a1c440af94a30a12159c231808f08ed1ef64ca84e50d42264a3cec3ef2df51dce12e825f0aee04f436382e1045215f43b9479bad420fc23b9c4ed15ae2aec130825d0ee643dc1bd8af30eb24a8c57d826f0f351dce55d8a930ee61e6e2b389be8ee705a4b46476984b60974b2e45bb81ae5a3a09ec13d0bf50c9e2fe860b0d4d04f617785fd0c161a9c3b980fb0aee039c63a87fb0fe615f412d84e70b76030c3b483f10fbe1c4409e8abb158a28b4539826509d644aa09ec5770ed21e742bb876901ce31d4358857d04b609743cd8bcd027a196445c88bb20d6227c49a87bd09d628e453d8265064d1ef62bb857d0b4e27a453d8ad7026a3cdc4df479d94822a049d688b7110e579a3cdd63d12762f323b9c0c30ee51e66130825f28b11dce2bb80e718ea1ac43b487990aee039c63a86b10afa1dccb22882104924d3427589e927722bda3ccc5770afa2aec56289e1158213ac2d1823d27311dce3b989f3161606e48138a408ee715dc2be93ad284e22f4275886313d23ff457b4769877a19cc3b48a2d13c20f3454f47698ed227441e18a288ed30f041ec89dc8e970914b2146f584c2097412f8221044650f235dca2d15960f3c54f467384c2097c1d983b504461fec63a45fb8bfa182c354457d81e61b4463a457785ce15dc2fd8a51284e15f4b23921314b2009430585ab0b3e29b45308547093e564a2bbc0070afa2964528860f0bfa182c3028e13104613cc272898314b64cf42a392d901f615da2d3c6b709d655f22bec57d0bf629442d38a6d102e19cc4ea83f7047603ec5aa8a608ce729442d38a6d102e17f430586a7097a13042be85fb0186260c122967f117222f445b88f9109224fca018a5b0d8a21f426d8a55088e297433983e9149e561c2d08a6128d2159c0b589ae8ce729b42be85fb14a20fcca3880fb0f2629842d094328b4f15f4130825b0fb21a8453285a713aa07e41f786732192292a2d3ca1d14a21a84532857d0f9a12f42fd8025002e075411d93cf018e22f44318ffd14c203ecad683f10446139c43e820d14b515f62fd8a1d14a2009400b86bb13aa08ecb238abf22061d2c2be86f514c2169c53693ad0f4622e445e88b72b5a164c48b894910c6221c0d9850914d20b2c0ef8a5d064a3f8a3a2c6a105cd15f6130860b0e8a29b48f08a510d7615f23a5c2610c161d1453691e114a21aec4ea85a30af91d162fd8a51275a22dc49f88230d762754130825f0b5e00ac2be879307691aee17286bb0e8a1d260618e128d770b942fd825b04ba44ac8b281050d76424a3a2c2e505ce1a842a38a5909ca296a37bc6b702791bd62fd8a51102e3e8c53080fb149e16bc3b946bb853227fa339c0c309ee260a2fdca1d14a20f041ed83d3149e29b42fd8a4a8c1b098412d91f9225e0c6c8ce46098a9a1182301c26104b605641a740fb83a203ea2d3ca6d14961d042d18a610f4616743ef859d14da209c5288a650b5a29642d389fe8bf7098412f83eb266d169e3d187f3104a29a400c8a5b0b371244620457d949e27541e193248aef29644ea8a4f0b5a1dca0a2c0070172051200cc65f003114ce11e929c89fb1ccc2e283ef02be0dfc98f891726920d4226ac3030775134600380bf28c912c673584eb1cf112be310909c88fb1524793443f876e0ecc34994468033092427586b700311096b4a8ea5296d108e3ba877f101910860fd80ad2811107e1f6820086bb00e43ce41bd8eaa195a07dc26104be1ebc1dd402b8b5e1f0a00cc82117e1001e00385650031009e120968b208900662cd80190af64a640de4021852a144a00cc47d0042006407d80270b36134401582e30ace092495188b910b2) (q (ReplayFast.packedGroup 6 0x177c33349738c9a5a1a2d4c1c7018a16a2398d63328fd001e00387308e4f001c3934971800e5ba24b7c0072d651e9e00387a692db001cb70496b800e4b324b0c00728c90b4e00382d292bb001cb4b4955800e5a724a2c007274124ee00394128cd7001c3354917800e4422482c0072c71051e00381469203001c81a48e3800e4d7246fc00726b5237600394b8915b001ca5448ab800e52aa071c00701c522a600393a6914f001c72f48a1800e36fa33fc0070cfd227e003922a913b001c9a74895800e4cca449c0072519224600389609107001c96f40d1800e0342430c00724612126003922e82f7001c0bd402d800e00b2309c0070c2512e625c92d08bfb12441cd41e5ac6e2b5a0ddd0db053642a207dc26104ba0df499840258f7a04f416681930bfa0b9c0dd8025002e033c0f2833d0676212430780290d420fdc43080fb0aba14520f2c13d059a064c17382e5037607941fc45fd909204f416685fd05d21bac00b801f04ba096c93f90688bfb04142fe484f8aba1d922fec84904b617f412e860520d21bac33c856b0ced2126427884890cf168c81347e9827a0b34130825d0c0a097c3f4484f827a0b34a6a4849827a0b3442782e705ca06ec4248007027a0b340c982e70c1e09842fe825d070a0e3c1f883f90eb24a441bd822d1e15212609e82cd03260b9417381bb004a005c06788490d420fda424c193109e0cecaaa88490c1e00a407d851510c304f416682e505ce06ec0128017019e2afc25f853690bb0904ad7484f803e096c12e8017276241a2424c25d003e096c00b884920d2156404a484984ba098487b95ca8fd30dccae782210ff20eea3f3d0f707191f8e37386ed0e93089455c41bb83761d222edc23d0bb51f8611e8a308f8b0ef485347c184925bba2c0c2db0b010d5e285835689ab072426a4799807626da2aac6510aa91dce07890228e8b04946ca46e38c42364a35dc17911391a96260951e8d1f16d4ae04673815642b2216c11d0859183600382cd027a4d1a2edc8150dc5175e2cf85d68b7b090c79545a98b6a50aa2a5c54b2da5160634792728afb0a7cad943578c02571a16ac25711050b1614f8ee683cf08dc94e41bf8ff20dea0ddc193077a04f40dd87bd0a8e079c1518a2d147209249d68823117a24542ee84e5037d079e3de826127ae064c1de8a9f04924f2c13093d70a8e1a842de41bb827a0b341728193077a04f42a381bb145a2fd451c41bb8326151c1f781bb04ca151c0c983bd027a079c55d86dd058a22420f3c193077a4f020ddc193077a04f45398bf514f5064e09e82d506ae1dcc2be82a3037616a42c0813d06ae15f4151825f05aa462450584e512fe1dcc0f381930a8e28322c0c13d06ae15f4151825f05aa462427985a9141515f64fe81930ee6079c2be8547130216a451b84f305aa1e622bec19303ce182c2d48025093e564c1ab813d146e28e40288a3c86af1ef43b983570d42064a1abc5fb04c2097c0c99337154a0b540f380250c16151c24f85bd153e564c554859f284d0b560f3826104be064c99b87bd0afa160406182d507820d5c2a385bc85ab1ef40f380c3032615f416a8ab70a8e139455d45bd954e139455245a9832604f416687448b031ef40f38581018628da2c0c1e7032615f43de84f109ca29042a38a388afb079c3de80c30afa1b542fd457d8f7a079c06185fb0afa079c0c987bd0186098412f9337004a182c2a3849f2b2616045538aa50bb62aa22bec1e703261ef4061826104be4cdc09e80250c1628a45208a370a8e127c2be8a388b0304f41e08ab715761a94560457dab261a9451e439b81d221f21abcaad09e22a9216acac509e22ada167d3ad25960b52153c733071d081e2d192b883cf064c3b981e58d42591a0dfc6a1146d06ee12f825b220e09748a6829b0dd646320c9c13d059a0b940df81bb03261f841cd813d03ce081c15181e5064d081e2d789dc83cf16bc4f041e58fc206fc0dd82cf1c26064c35d839b027a4eb445a888f114e1b749da8aa7293e27a20dfce13027a0b3406182e48377384c09e839b03ce0a941538193037e2a7c0dd86bb0fc2096c0f2912f097e12f406191f123ca47b44c484ed11b1079e0c981bf153e06ec35d87e104be462c70981e58b7a2aa41248f2e837f1aec1cd813d04be0a8c8c584c11c2506ee0c986bb0fc20e6c09e81bf13c227741518797102e561c0dd9432837f06fc0c986bb0fc20e6c09e81e7153e0a8c0db949f115a22ac4538863112a25540f28f5f13162b14103857c83cf0e6c09e87e1256e22d445b88a7293e24fc45e886306ae1aec3f087c50e22064c30681e714e10d5e0df85b51c25081e074936b1c2506fe1cd87e10d76064c1ab813d13c227bc4ee879505464ff40df8207115a22ac45389f31166225445a85810dba1f0423c933d13d10d5e0c986bb0fc20e6c09e835715822aa440b95ee86af064c35d87e1073604f43ca81b906ae2a7c151949f115a22ac4538863116622544aa81e50b023d7c4c58479158a4cf42bec6dd15750d5e35d86730fc10b3e2d782ce8327064c3f0881704c2097c1d983b50f26071407d86bb06ae1f0c4ae88bf15910d5e40b93ad116e24fc01582cf8b4227ba0c9c26104be0ecc0e2964713c21f8407d8ac10b5215f454581b3076a1e4c35d813d08060974260919d2316459c1ab82cf102a) (ReplayFast.packedGroup 6 0x87c11381550402169c3ce85cf13ba159cad049dd8ba2174c1de84690b9e27742b393bf2b2d27762e785672b2e33841328db493b736041718b508b4f0ef423485cb13ae169ca9a49d9a92639ea4ebce290b4238ba2d3c56708d2173cad385a10b4d274e67b85a119e1274600d8092932326442348806932311a44c849cd834e3c524c8c5a30b4f172c2b38e448937159c33e4187830e075431384690b96126c2d1823d273639ca0c3c6ab030e14bc2ce81870b4e1ff43fa81f90fbd24d60b5821292633e145f045a788d2172c3138c6f0936169c5c488078ace317a2d3c469103e189c12185dd122624d42d38c548f1711a42e587158e2a31cc2d08c6c8e2b168c2d78e768def57ac6e645f389d64cba20dc4690b9630e2118cd670b4235b20c3c5cb08d216743fe87f50b9a1aac11887df077a1e2c1f782710836095c7d081868963410c1928f2c84af095c7828ed506363b8220dc5cf1b92370c47986f71b51095e7da8fab06323ce20c3c6ab0ffa1fd42ce82310fbe1e2c1f7827107da5a641de85cb0b9e4b4423485370c5a39bc23885650ace1aa402c84cd030e12c406f8681009a27246d6881b0482586c45c8949100e23cc19287151e4a3cb47868e9f0836095c2f948f39b9213ac6e148078b9a172c814904329064a523c5c397046216742e685cb05da145429b950904620bb42e585cd072e145431385cf25a211a40c3849b89d631bc2d18e72872f181c2fc86a8830f133402c859d0a6e39bc2398ec5030e407a118c6ab0b96173c96884690b3a201c3fe82310b9a087c113862b0fb21aa410085ff0c0e1a2c17695f9077214543c58397099a050c13c82e109363f6c7bd81dd11e5126e24d87fd044e0ee423485710b463dfc479cc4918420a8c617449b8ffa089c1dc84690b9631b46b38e111b2207741518f72872f167410f82270402172c2e792d108d219641cb849b1de23f6480981dd1c1d126e2ce821f044e080431384c50935189e23485cb0b9e399c2d18c6889373bdc2ce821f044e080432c902d08d2172c2e785711ce631b473386b703b61b821cbc7fd044e0ee42ce821f040211a42e78e931dea3f6c7bd9021201a077463c8c4918d231bc29d8397103e24c2234c8f31e96126c23484710c4e11a2479c4a90956274c25584a91ff611c4234cf4b08d212a42558ffb1e9611a447984a92d563b12479c52b1d0201647a58469095214640c3c031207240b430b85710222061cb7a8fdd11e621dcb5b8f291f323efa234c46909373fdc256901e88d339bc24d86810c0e1a2c7bd8257132211a480681051399264624d868b1ef6095c3408059009a3b04232852b0a5a14648069029099a408420c86170de2246c43796b725de3c9224dc49b0c5a1aa224dc6eb00b201344e885cf0b96264424d86d5203e12b47fb804913b203d4082930b1d823c9414f80330c36275a4ecc5cf0b96126c024862d13023dec3568e6f263e5a9c79289d908e63b024ecc0590c36013414f8663125a21dc82782c31fb61f640fc90292d6e13324ebc6631256210403f89d580aa015c00149d193a212ac25489d39cde3fea4e8c4ab0952106c4c886d50dd63fec316804913023df434189d113a64c7c79449d3809218b44c08f7d04ae1ab402c804d0b9a172c30d8663124e24b448d887713a63b1482782c31fba1f6481c86f30de23e6c7d0902c93a71bbc40588070ffa1fd42e688030b9611a408287bd1eaa184c28a8657205a264c9c649d1809201649858f29053e11cc762499193a212a42558ffb1cde1a2c7be80a504ae012420d85ff0c0e1a042e685cb0dd6016402689d31eaa032c28a801b205a1e2c807852b0a5a11cc81c84cd13223b124e9c059009a1b5407a82e3020a4c7c7628f29053e186c01986631256210403f804f00aa4b0c7b149d18d161a242ff86070d02407c2568ff71cde1bac4e88ca92019274602c8f7b04ae273407a8105263e3b04792852b0a5a0b1481483250999273620c8059009a01242e685cb1eaa032c28a809b204214ac29684732052133476089918c2e1bc401881111321272e0088eba9393185c30d8f38938f39b463c49c38b0a37c24e0d61318a526fe3a89584937b505c27288ff121a56aa4dcc6ed2d9526de34c869f0c2526d62e584e7104a1e8c40689b38d361a8c4aa49b1807a428a39ccd050b3e33d2394c7390e52184a4d7c0ed01e222a24d6c11d283926ae187830b06523cca4d3c1d10f5e3ccc1db80b7252e50424d2c4f30b56509a4d1c325218126860b59380933f0094505499d8daa5ad2333c16902d6199a4cdc02513f922160708884908b188c35347e580de4d5a23dc5ab2c4106feadd82f710c206fa20fc1c5083d03e606b8245285a11ec07c87e527be21124ccc1c507da242a4cbc3c12a69265635082ee932709e4988864b0285264602b9326931f44cc18e910c931703c401645bf87de071c2df96fa93130f64a134987817202fc42449858b72071c3b44983aaae137c3384981815650eca188eaa92ff064c2988703113914860e3852092fb12dc96092d10f5602b402493a901964b3c290c5b9121614849f9497b815a012425b80cb275218b434486ad0a8e1aa2000c001001604fa4bcd4f90885141e088850692ef009450149758c0a192c32480730059256e05495fc8cd320043f987908ccf4a3c4ad45df8cd2))) (q (ReplayFast.packedGroup 6 0x167478e8f1111e2186421480391e9d123e0c38433094a2504743861b1e7e123c0ee8fd48aeb3c744198f9289ff044c19e822d10064bcc381837b0ace0e22154c1130ace0aa43c289508997061c21984a50b96173c7848ed51e3a3cb47908f2904aa00e420b811100be10ac461882f105a1f6c04d80a11e490aa6154846b0226146c297931f0b3a087c113820109963b547968f211e5223c44a086110afe1c0c08b8f2489970aa42b3894308d6044c28d852f0f0a1964388931f030e12942659499118620bc27f85750cce3ba47a48fdd1fb218443ed8703022e3f6a333c187094a5264461882f0c420c7c76c8ef11d3a3bdc02f8bbd09da545a2bac9ef063e27ca27fc187094a526446588530076167410f8227040217342e5802f255a1dbc4f789f3129a077447d8b85187e30f40a084ff2935132e2ce821f044e08040c384330b96173c7478eed1e9a3ffc7ea8ff11d723fec18f81dd053200bc61d8b85187e199c3b784cb0ba615d458f42a9928611ac089851b0a5e061c219931f0b3a087c1138311065e0cf4100894104a627e47768f4d1ffe3f547c98ff11d723fec01b8e87083a077437d805f0afe0a640a08ff7109a2ecc91c8899105a3ddc77982a905e927e60c384a5293200ec95688cb10a627bc4f989f59d0e3c1a4f9cf4905323ad24f7ced905323a724a0c187086612942ce8ed51e3a3cb447881110f1700e44a081408e3f3f142d185a118cd044e089871f045a200c4f7837b065a1e2a4f7c78f034e0e324f3cd250b4234aa4a1c475035e21ca38fc803045a1c7c2ce85371fea0dec089878f13ce2192258c5cb0b9a095c7d084b11df121ce2e6878f0ad91c7e08981870866219216ac5cd0b9e11acb76426d8de21bcc4f78f2c834717342e58f971f424082089c943022600dc09680591ec60a6c98f89c9030e12942ce822d100612fc29b8ff506f6095c79f826d20163e4c43988330de624bc0c295210e3d044e02c8f6312860a6c98f89c9030e129426682d502263fb40fc84bf13ea402c0c281a329663b42089d31f00b227247b1894305360b5426689f90636133408989f31f1d27e60c384bf00b23d8c14d84a51e7e3f544f9c1f9034e27d216ac059009a061c25284bf097a27cc1908f3f1fee044c1de87fd044e3e4c1db86f32d323ddc161839305a927ce0c384a520163cfc18981131f55250e98f805913923ce44f88f1d13e613344a181f91e321eec26689f7030e12942148113118e3c4449783170e41250e98f80591ec627c44f984cd04aa272402689431e3208c44fac33b008a08b4401926306f60e124a1cf3913ea16743fe87f5077a1f7c4a149f78dde1bc47808f2c9287011478e84171e7227dc79681a712863c44196926292871bc478c87fd044e172c1788317076e41c44a1893d0726246c7868681204927de78c87fd044e172c7fa8f011e220edc3038943204a0e4c78649f58f661eec8258f1893e73c7479c89c9030e12942ce812d0a6e27647fa88c31196231c78882571132214c497810f0de624dc17a872103aa2fbc47849f1830e10cc73749ef9fea3c424f6c0230a2927ae0c384a51d6a52cc7ea46318c621c0ca6e830a93d315944f3c567071927064e08c6693cb53441c349d98c3200e421849cd8dd63d824e3c27910720a7475049a19f2e3e6c2628f94932318749aa9488907709044d0473184921d3439842cf81c21afc167478b834e1e3c1c7462792261abc41d45a79e4a15c479644698a6e106e2b38e6e8463273476a418788d2061c11889c70b96169c4c8878b0836189c4eb824302d6172c4118a43184231b473e83d309da4eb45948c5f0aca31c4171874d27f630ba3c5c231138e172c23485a7132205ac3c58627030e16743fe87f50e8258243ef83bd13ae4eb4a9a88b9117a13b442c818d13b231b45ba81d91f720b8c6c849d98462189c3fe878b0fea16743a087df077a172c23489d7030e54d427683eb0b4630846248b2928b60b8c61749d7ac3231524c8cfeb171108c62ce821f044e26441188bb108d2167410f82270b96173c4ec815f0402275c1de95350aca569c39cc5a11c8908c64c88469046200bc2b28db4846311a42e585cf0e7208c44f285a113ce569c73e89d693cf1ce423485cb132215944ec49e58e72172c234899113b2159472249dd9dca1e3c26647398b3a1ff43fa821f044e27744c88469077a1ce4a9a8e2d08d2159470c4739877a11a42e7873913ca1594ad049e5a75a22dc44385cf13b6579c2b2959693b7159467047399322169c23485cb1ad609c41c7873904ca3c524c8c9db0b9a11a42d3881b030e16742e585cf192633c46768cef1732274c3a6816b048626446588cd307a639f49d68b3927f60b8c65349e196f216845ba49dd8fbe14bc10049db8b3a11a40c385a70ece27744ed82491036087c2e5815f02ce264469e8e65046224c488893ad0e9a22dcaa68887053e0b2a4edc2490b9a206c3b385cb0b9e09c41c78f1513b635946b18d67174e1d340b5968d16920b8c68993fb2545276e12485cd1036172c2e78265254637146e38dc3176e1d340b5826f27f6276a4eec5a708d216742e58d4713ae26446d4838f04ca09c478a49918ffa1fd4ab345a788d2167410f8227132205544ee85670402169c1de83ef1b6a09c4a9a8d4719a6099479449df807a3aec04949dd8b3a) (q (ReplayFast.packedGroup 6 0x3f0c7c58417291209f437d88c3159a3eea09fc9f102160164244861b022a02840c384a51f663ac47e8803b2912232c43b813f099a0ae47c593050536247405142b9830e129408580590c3602847d99489118e24bc7e885cd0b963e847e181a52daa0ae47d7413f830e129408580590912186c05089f11f665224465885300761674096813f0a6e3fd47c5413f8142043c09f831d1fa113fe79d8fb689134c7c2444231863a4d4a08ac187046210cc085931f00b202842528fb3022a3c52118c10b09fe1334281931f00b202840c384a50b9a15b42968fb3046204564b48035053e2e2c465811510863da2281c10b01421fd4401852f0f2113fe08580a10fea200c28185310ae213fc28d87908ae3140c2988ff502160164050818708663ecc7c58619021e0d7499481dd063a0c647d78fd1068e3c5227fc12d09fd14c60508fc28a07087c1168075014204b40d8810b00b201340c384a509f6132c0a1829d0a0613fc3b390c30a563eca281c10b00b204b410f822d00ea02840d884fb0996050c14e8187094a10cca598fb289ff087c1168075014206c42e6856c8997042c05081870b3a1fd42e688030f22528c2b6410b93e202840858fb2894716bc2d08c3e85730cc44d642b1834a041492d410b821614bc0508fd105720c441588eb1034a18a478a848586360c847c589ad1f5d0ac615c83110216028415893791e290ac60c384a5021614bc0508fd10c3a2564463892f1196210c01a82b90142042c28e8fc30a5e3f44b6a8faf06363e2c18882b1090a15a44d64485891e3da40c289ac8573042c29780a11fa2187428e8fc30de2061c25282b91d6200d44ac92dd118e1d9c49790710f66273215cc52f01423f4428e8fc30de2061c25285cd08ea06942b687671322010478a410b857202842ce810b0a6e3b947fa80a1030e12947e88f8b0c3a49bc379831d021e1e2c463892f1fd10ae60508fb28217042c15c8eed006e4aa478e42b9807200ec9548ed4844f089c01c80351d39089e77680311d71042e0508fb30f0602840c384a50572089c24284890c42522479f88cb10a6042c23a8eb1091f0a6412c8f4482171e0c312851b014208b42e688030ada4cd480b818506f23b943f6810b1d0e0ccc185448981423c52242c2b9044e028478a83110f0618940508489063212147c5448981423b92242c7d90a61089e0508227066b3c54772831f1f5d089e2ce821f044e080428d8335090a3b544a088f1186d121628d80a1030e1294242433581421e0c28d8187094a17343a083350ada2504242d4991196214c7728fc31eba3eba19ac59d043e089c10085670e3d0ae60c384a5090a0d1c21588cb10a60ae419a851b0142061c2528ee51f5e3a1c0ee878a8573028428d82b90c623b944fa8fae890b02841888347057218c47728faf062a3e2a15cc7830c4a0284116880306ee0de4325897f26590ac616a80a11f6d0aa67d09012850317e474841178c9619e2089c35f071502860898117014215940c384330b9a173c9a5847704b3192c0edc6eb2629045e91b81128143044c0508065050102860c384bf0226076c02c81170b3a0aa430c80a11da2096409682b10a6e3fd475642598226045c0ed8059055202847688187094a186421488c7125e1734266931f034e1474750856d1d8e1d9c37896d50e3a3ad43d9942e8143061c25281db00b2186421488c51062231c497804d0226045c2e680a1099a4c7c0d3856d0ece404479c89f70e3a1ecc3dd942f1e31028602c8187094a186421488cb10ee167409685371fea02847d596b7263e3c42050c059022609e40018187094a186421488c3105e328c01a8057083201342e685cb0b9e0964087882d01360ac415c891b0dde145400e8485014240a2242c0a50e463e1a15cc09b0b96173c3408485094640a2158c187094a10a4463892f1196214c18e86f3126e1c840ea87b30e3d0aa60ed8059022609e4001811720163ae402b82a9263e3c72154c05905520c4418d832506423e4c26696251fa90aa614f8033009a17344a594cf10ea1d9c42092870ad9076e089878f0c964cea08bc27910161ff43fa89930572050a089c5cd0226045c0ed8787206d076e0ed931f1d423c2408b8113030e12942e6852b0f0e15b478e8185055201644e394b283b7044c0ed80590f0a045c154c6eb0cf9076e089852b03b6044c158829b022e061c25285cd0f0e15b40c281af10660aa495694b306220c7c7568dd313d50aa608b85cd02261e1c2b681850a36076c30d82b105364c7c7ff857502220cbc38194e9063e4bcc7ea41db8cb24cac089411782261e1c27f82a91ec6016498f85cd0b961dbc26681170536271c24486111f422fa4265411785521dbc26684ff091e01640c3843302264c7c252859d0b9a172c31581db1e3a23c430c8429118e242424486111f421c0c29887b3022e169c2d94489830e10cc4a08ff50afd076e089931f055213fc247876f0c56167410f82270402133402c886b0c3601343888187094a17342e58429255a230c46388c50c220c7c92388eb121220c47d087030a623f8433186650f66045c0888fdb1d3e15c42f785b30a0612240ed85f290d7061c2198fd503ba0c7c5ff476f855221ac08946678b423032247c2a91ec601640c3843302264c7c1888343065e13342bf829b0a36123a2bfc187094a) (ReplayFast.packedGroup 6 0x145c2179039205a230c46588c70de2044441788eb10a624bc28296f5028241c429e81b9046e064442a88ff106e4f8c02d84cf1251061e1168427013a028409885cd062a15b40d285270a2e06140c341fd83fa08b218ac10b0ece028409885290a2e3bdc116809b2072594c378902c85572eec7dd422d855608b216acf8d01390a9602d9266845b08b408580a10262130408a809d007a3e34082951f01960d4c00d891e845b0a947fd809d17d208b47f842a5813a01d404d80a10b9a173c6e782a51f6606bc5dc824302d6508cb2d42a58136173c6db8565005d08b60508131098a240c7fb41fd81364ab204ec1fd013a3b120fec09d014204c429281fd263e026c11680591ff609f4794422d9e52028409885251ff6188408a809b045a3bdc134807b255909a604d80a102624d84816851f1fea40e41188f9a845b026c310909d0f1e09647ab409d977602840988525263e026c04e8ec11fee3c94310822d00b201344ea829f111a5084945887109ea3ef204ec0a1026214941168059009a4c7c1348ea11e3a00d415284a70c3210c446188c5105e48e4923883105aa13bc2628663138e027216ad31f1d42328c6c7809d1e1a414405582cd281509a6026931f0136186c16a84a7007610c4a1088c3053e271c41c882f248e09a426284431b1e013c3918ea885ab186c026809b1d720b5414f888d10e220c427b8662845b07f40508131098208b216ad31f01363ae478e89d512710ae6121874d17810a9630c804d094e4c7ca1489d511865404417829f138e406404e422d8c461e3c3758d2d0d51089e43888312a4d087e01994ce83fb087c11681fd025a06c415280a10262149c11342a59d624c7c78a82ab1f660a941558fb301364ab42b2848e854b026c02c827d853e4ab212bc03305324d42129c315111908c630e8230844f3f4404d80a10262173428b85290ada3f0c77285250ece1bc4b298fb2830f026c77b9039205a43f47fd4113966613b466a40a39fea3daa04dc27d014204c4294810b05720ef40c384b10136028c79c8ed502261d9c3c7805913923ca402681111d1609b41558f1d26ca230c46388c511d624bc41885070a0a1c74330853b10261e5405086d712bd044e0c38311022606141c7413f92063c92089c0a31daa042c25881111e720ae41558f1d0c3a0d740ea813e8147042c12b81870622028c19284cd13ba250c15584cb0946044c12988728227042c0518187064a133415584a30c3e250c113809b099610bc461923913ba095c188856702263b644f7864326da0d541c34253830a0cd42f88ed88147028409885250572028c08584a31e0a095c0c3831100b24d9446188cb118a210c41882d51da206bc129829b1f4a3d8a129c10b0946016404d8f0526ca230c4628831247220bc026803709620444129841d04ae3d1c97e8767090a12247b187db00be3bcc7e682a510590b56417809b0c42042c7828037053e3a9c244409b830e0c442e685cf013613fc9a582d517d23d8c02c84cb009a0aac2518969066a230c4628185247220c442f901106aa53ba155c0a10a4a04c204dc10b0962107405081311e7209b4790809d1daa0b545f4811100b23a844e4829d13aa00c404d88c312d2149478e409b84aa20b404d804d04aa48e448d882d25ea0aac166940b1e1913fe0858ef1064a4072265c10b1da20c9474e44a38216402c1928eec8913122477b433580660cd4a4a4489821640e41928f28890b061c18885f0866b20fc0404315a512020215cc10b05724c7c79c8fed063e045478242b9a63e028409882b91e320c942948ee8810300cc02a829901010ae698f83210646045476a427d862209c20c3c10b1fa2061c7d78321263e3c520fec1151dc9061e18881fd030e232478a418782163f440508187026109ae01182be83fb18bc0858fd1014204c478a8187864a3b940fe813f814204c42e58d76822b028429481308217028429381308147028409884c10fba53fa050c13f0a5e09ac09f852d02164c7c02c89c9022a06140508187094a3c547d98f3f05360a7c05183051d6109ae09f931f022a061405083111e2a12147e8413f84fa061c252810b099a016405089f11f6627644628831027e186413582b91e2a3cfc18883350632374c7c542b98142146c7e18111068e0284401822d0216050c13c8379030e129402c89f11f662764465885300723ebc0ee814106220c543188f8a84d7042c02c80a104d609f40a1829b1f1a3c5213ec187094a042c2668059014227c47d989d9118e24bc46588530c3204540c285cb09963f447fa8f8b126e0c7437981d50e42128c98f834e84d704540c285cd030e129408584cd00b202844f88fb313b22314418813f0ada173c758829d2ad6028a09fc10b00b202843fa88030ece1e442b2873b0e6e050c1358f15027e0a749dd8eb0827f02844f88fb3021601640268187094a430c09f426b814227c47d9810b00b20134808829b027f3ac4a7284fe822b04fc29580a10912042c02c813f02860a6c13e8f651f1604b4131861b0b9617347d08fc3022253a419a8803045a09e41bc870306220c241cf8f6f083a00dc08a8eb104a6061c2528fb329122fa446188cb1f6e48e443b805f1de609ac152800e84fb0284401822d021604fc0a1827906f20164244861b04a601340c384a5099a14d4291924b1f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fc23f6ce170fda478a441d2ff2436043c9904873852a2584430804c90d7156c793485f8446086c100483f8ff21fbc3c8477b907e1dec629483f87b60f6463341f783ee07c402648398aa2194c1b881830ad61d9241ac3db165520ce59283e516c120b601c81a89027425c1c7480d98ca0f6470f480ba9a60f641ed8c129007060c02647fd8c562a723fad1c1064a433a3f6ce170fd9190e32191f48fdb47c425591ea8fcb255404e47d38f9e09b23c2c049097e032a06ed107225e44a4886912d01ba23b4160477b87ca388a3b7c54f08b906a630c94d6833306a40cc82a88ed754dc96181312bf11cde02a863d1bdd1c8e0cd81ab00991c8615480ca8e3f027c14b471592c20132382c11d00591bee083810100991b5e111822902551a0639d88348c8f191c5a346658f4e164a323c4ed1aad190e19290de8c6304fc1854629879e0f046d9461d8b1e1d22308cb5909da381a116d3c7045917ce59a84ed19c517be5ab84ed1bcd17aeb1a8b5a8bd31e9c02045e7a5264f447d04495892a16522e7cdbd09d636da2e6c5af0b42318a2e5c1cd039200b22d3cd1d1b4e36ec6bf945b1b3515fe05a84a08aeb061cafc4571849622ac07f804c8a770f646d9453584365062298c40702ea0132291c24f01ce013228fd031131e42aa282cce7166a5b4cac6450386fa587a27fc5090b6a52b2277c60d05c1028e03680690099018e031808700c2028a267d4a702f21452266c6210bd5132e0f5804c81bb12ac06e4009801240ea25cc0f325f512c6059804c8947188c448944a891f33e42d08cfe800300043f2448d800226c2245c00112e5122600089b88847000421144858002546a220c0012ab910a600096e6879300043e9435d800239c218ac00124a906b600081ac85eb00048014139800204e2179c00124450b56000926485570004b4242a98002562a152c0010e0909b600096a284d30004b44423380024312116c001273d07f6000877a834700048874173800205ca0c3c001262d050e000864682830004785413f800248ca09dc001249904c6000947882470004453411b8002048a08cc001113d04560009460821f0004970410b80024dd2051c00124e902860008966813f0004988409d8002220a04dc001253d0176000811880b7000408d405980022032026c0010465010600087052a0d002e00087e508bd002663f87148007179c246400180062eec08a822d0c4200040a0809d0b9e133477a8edf094e3bc4a4484c5118620bc92387db1b1e3b647758edc8007000411680030c3a002498f8ed48013028409881fb263e02840988fdf1e71000e00080a10262000c29484cc8007173c04e8edf17760504116800300ca4aa409f8f211e4a10a426288c3248e363c3918f0c8007173c04e8edf0012000c9548f2080134aa4784400397764aa40a0822d027e3c94214927d0fb50006050813112060024088822d0006173c04e80011dbe00e40a084170136028409885cd0b96042c8148e99203a129c262842b0f16230c23a8e4f1c9a390456a853d0b82027c5468e548013000c05081310016000c026822d0082410c7fa8fab0012230c4604009821e050400185cf013a000476f901d098a026c4178899248e1f6c0048f6700b20bca020c003009a173c04e80011dbe050405081310a3e404c262805d118620bc92380090082016c7cf40098bde17a4004405d80060134460822c80b7043c2e7809d00023b7c8098141013620bc44c87db05e63d6c02cc355271d01360a0822d014204c4253800b977604ec28f902080070504116800b0006129c5dd804d0345002e116861d0002027404d85cd0de24d8423a89232ca5000e116861d007210bc4619247105e173c04e80011dbe050405081310b9601040268f950972068c00587db00063bac7a0404d845a187401c842f118e24bc46588531186226404d86f3021e24dc17a87210792176a020d247105e173c04e80011dbe050405081310b9a172c1788fa1202612e40d1800b0fb6000c7758f5a801705042e685cb0346363c4d084c50551002624680090885000e0518f7e800302840988903013a09a47c68001028208b401c805903fa4134461882f013a061c7458141045a00e402c81fd209a231c49788c3248e20bc30c804d0136000c0a184c51e72110c13680090016017402d872109162a343c54001828208b401c805903fa41344658853118620bc0268041013a026c14d80031ec613142218ebd000109a602c804105aa3c9414d8fbb1ec648dc04e41fd845a01640208141013a129c0fe8f63060a06bc15541fd813a0a6c7c6813e8277028409885cb0b9e12e48144041845a00e4020813b00b21864217413b808208b401c842b013a11d409d413f828208b425380a1027e04c209dc1410b9e41b2020c13b008204ec461882f03fa050404e80a10262172c2e782d51e72050c25c8f25030f1f6c5f48f208083027402081fd02163ce209dc09d04d201041348187027607f40a0809d014204c42e585cf09723c94262847519c509a60fe88c51062061c09d822d0c3a230c4178141014204c42e585cf00b2013497e95270ed60b5474584b91e4a45e426285170b8611042218cf91e5a302429e82a4830f2fa404e413b83fa04ea0a0c22d030e027423a80590c322fa48078e9500ea026c05081310a523bdc01c82690a4e) (q (ReplayFast.packedGroup 6 0x256c4f580e501d2118a4f5c8270f9a122c44e86e7020e000402e89ea978333846688aef20da57c42a38c0497772b5452b4af599c22bd46c340fd8c3203f255dcabb17ad010e02196c697730d3c1fc4bb3a84220b23afc75f0cad2ec64bb8025133e26a4a948a0c970b101c52b802d10c22e140264b8ba2b2446c14d91c8970b25840e483f694af101c37686e70d2e295a5bec34f14f20fca5bcc27b059d2dd6adb8cd2960b2c142984b61960a1c8a5acc40500992d565aa8b59053a458c85c915329c645aa5acd1e723f6467ca7190e296ab4264846905529c641e25a4d0b90462454a5a3d2ef2132423483e833f065641541189078866307e419883f8966754ec1bc893b00de02b499e84629657431c1c64b25a2ae2c3c8da4b1f8c36427258bc27b29812c5617b83ba96270de4ad8837a962300ec31e829b035129965328ce3194a334416182ce9603186c5804b0f806a1cda516c0f503de54cc1fc8a2d0622013c9454b0da61200c429690a896171dec0e28ace961307bc1d083f6960f14ac23b4b0180662c02581c86110920e32532cce3194a33445818cea8e6f0a7439b433186622992582c085115619862e583f681fb03f43304b038dba4b2c2084b01853e4c2257fc6212dfd236e26284f911b6363a57ec0b907ed26c637d83bb06de26c257dc0bb109224141c648cf8d06233a57cc3f907ee0ca453c48cf814a131446787da95ef21845264af584f6379256ac025140d0f961f28ad5188a0f3c62e4af3a07636a2578c69300b12bbea9a8cd095db15ec6684aeba64a369a574c73b107d2b9ea9a8cde95c70eb44bd476f80021dbc0264ae18ec606041bc832b21ed2b7617a834e95b714b41a94ad9a0d2222404f829095af0a1c0164ad587820f6c6284ad39a7a37f41e78e2e95972b3c56583b687cb0f641f283cd1c052b3e5678e23079e37ea567c3db07823832566c3db07b231da565d6750ef60bf412680bf01c604c2564d5a107b6569a29dc3e50a752b1e136813f06a12b161e983df07c23172560c6970d3a034452a4abf8f9a1a1c35649bd9c36388c70c8dfb137a387238fc7cd12f508ce13c80d90e3e54f41194abd9c8a361c70c945b1c092aeeb048b8f178e3cbc5ed4ab982d22172398ce431c9636d470c87311c9119ae09f866a956f280c1bb4ab1816654aa557c33b2a212ab6501837a955715743b28a0b84da282a10ec21d045606c2546c3f9151a0fda50dc0b3057d00ae0f3881b270a00aa509ca17139e286c509881b047a2d52554c62315052a9e31186a8954b0dec7c887f9113a299254fca9f07f115c605c81f9017e099c48b88490ae12a8e40c87709543030405d89168ceb42bc384952f0409175e70c8c530bae3872155c6230cea59c43ea87cd0555256e022895a953f0bdc1fb45e98bd20162095c329067604aa54ecc830b5e168463d4a9b8f460fda513c40500b2026e04d8a269533053c01642c1a3a246548e791d723a6497c76d82c0952f2014202822b0aae1474a87851b069d2a4e18182f907e12a464138a6900b12a3e39194f2951b0ca41dd4a4989822922545c0c30172384c4b54a898b5e3162542c7d90c562a0e22086a69503046c28a4a7f817225aa15dc693057529f6a87853694f704843184a798f5e556253bc4410f6127de0fa89f694eb00f471a848c94e718ac7f386a694e30aa40674a6f8d461a6c5014a2d8176030c01683f7039228b2536c26d2739272600d89c894d715342b64a69891611843ad889c94cf49c479342bb874e0aea532c3bb07ed124e249887c94c70fbca3d445f940a564422f4a618002118252fc0a3051d29763fc83a306f508ce04f823289ab294c26a4a5b8d8e0b3409e840914b31a5c4138a578d3a1f3452aca0300b1294e3fc83a306ed29461fb84e707e1293e891910b063a42a2526c37906f6292e194838e94930fdc2e485172821291e668968319d527be1388e27254e0fa44f74a43904a068a520c5af0f7128fe36382cd027a1024414895500b128f61be940c9473304c66f95f119ed28de04f8294946b016404f8a03052928ce1b38058946309441c68365009920b6890911b105a42a2516c2fd077528a63438a278f52184a512d0090ebe184a510c4ed1c49287602394f4943318b475b4a158d8e0b3409e84090d3a1f92508c243163526f62d589bc94170a9429b4a098812122c96a49f1857e17fc4f84a058916117a501c7610eba184a4ffc2cd027a102415a83a5109201324fec7a712da16624fdc54d269527e62ac876493e72dc44f949f79eaa032c0c182a893eb1a4402c49f389e62df20c5c18b2a7d27c6303876493df17dc81249eb809a40240c149dd8eee1e0402c49d98eca01624eac68b0c2527260118182938f046c29b49b98aa215b24d8c059077604fc3b249ad827e487a4d0c3a507e1264e1d280b3208d2646166813d08121f5434d86a3054a184a4c7c551030525fe3e687d500b125ee3be878d00b125ce2a6876492cf139cade495f88821a9c27388c09297122c44e494398b60f347004215842a0bd24a0c6ad0f3e184a49cc9550f2124de0cb81a1009924a68da91b9094e46ea491d18122fe129c8c1491f88820f24356491d8a9e11da481c765079123c605480c691db18bc37c48358ca65c32419c835106523063f286a6914f09e406c813f06da1104309489f92f6) (ReplayFast.packedGroup 6 0x1e4496488050ae21182134c1050e02005c777942f04ce00ac3be8489157e08cc37d954b29224fc437581650c2a041c17185d728760ef436a80f50576144cad195a104d209042059061116e221caf382cb213a0a7c8b8917522e6129c46d480388821ca23abc91d19ed1c062b2802a84d3568c42e95a084670ea41fb810b838e4baa00fc10b1005005e01588290dd61f6434b869d0f9a28fca1d801f0dce005c49c856b034e1c7c07dce6f04cd005e00b8261027a25dc01296472a665a842a3824914022214506401f805615943e6802b0dce290c34e86970fb220a437583bd1cde007c3c880fb0911007e3aa875712aa007c0128461057503ee3808384805708cc34f86990d4200ac13480c307f2254407d8a0292a30fe41fb884f85ee28f2134c02b0ace08cc34f86990d4200ac08283bd097a030c05d80c109824cf41fb840527a225444cf822307521f8c0e482e30dce1bb44278a25005a09a403986530521267e35080c307ee101437d49519092213e0128a12846700ac4278233049e04144cf81ef12a1267e015884f02ea101c37d484f8056159c1198ee31dde00ac1278e6f109e03a499e94910d8a55b475f86ed04ce267c2c8924114c1267e4b98058909f08cc777884f0fde1fec3ff8abf0ce60b8c3158291133e07bc586499f820208cc7778e130056093c00586fb2482261c08286eb1cde0404119802b049e0ef415d9069285e41a457c80410b9214da427c2331dc63bbc015899f109e1f8a4cfce6f0466267c4f5d4fb06630cc4133499f84663b8c777802b0df605dc3b2848892a30fe44ad9248846700ac2b38bbb0056159c11947e9a076334c66a920b19b108ce737802b0ace08ca2b8c0112a660002119c6eb104e0b8c3e6802b049e08cc3ee8105077a15c41c383ef0676139cafc964704ce2a44a4882bb0a264194ad092a3116a223c3f484e50b5a31823f4caf51b0e4e4c72045718dd6209c17187cd020a0ef456c82bb0ae24cf436285472ada57e4b238267152115c61de86eb020a1f3441382e315b200ac15d95d50ae257e42ae845c85775244086cce120da2bba027c477091657fa015c2bb097e041402782bb0fd21a8420386eb071e267c3028761120a293432a847709120ef43c9895107d21ebcb048abb021a3884711802b18a5043620588bd122a04344d8c5cd286504367318e5d021a319a4cfc04f05761fa41c7833d06760ca4350899f04be0974014860f21ee030c2608af92439267e02782bb0d3e1a6435084071406184c06183f70f5212223f4c69f0d321a8420387e91406241455b8489074625423f4c7e912a3030c1fb491d99a62e6412094331e5e1e5c66545d7a5860044a9980a28577013c2eb804f080e25443168abf020a0aec244876105c624741b392c306da0dc400895330a5614b40c38bb8923b18b43568689267a28647098407157e12243b187611362118c4cf8363123926c650c8e130c5a2afcaf484372a66101c24487630ec21bb43738101020e26c457e8b8492a3013c08286eb057611dc4a885d794ae00942eb495185c6555c7098eef1dc6267c1c7895106760ca487b882d123a118c074933d0d12292457c85c9094227b429b491d880e00440be891c933f3bbc70982e32aae54ec416899f08c603a499e89eb1493093405c80bf170927ae1fc83f705ee29e475f499f880e00440be953306e6061c54f482da6ee502c00d84628baf0ef44cf8a568577013c20381050dd60ef441682e3004a295c77789eb292228b41c7832914920d9c1b292c30912004415d9533030e2be42eb80092b41175e2bd85d6949343dc2b64a2d9dde101c83492c30022006c03695332816061c1fc83f714a62c524f5c02505c6013c08286eb2aae27ac525906893d7295c77782e3080e555c87b846108b600440be9377123b54cc0c38aa4905b013c56a8a5714f5013e4f584bf071a1bb417189eb0d42129408286eb0daa03d45248477245241a425e80c3018250ec99e83f907ee0c44202882d07521224245854d0eca118c307804f123a416c88d8e2b224124766ea8f3f145a41fa416c107020241a423b80f50df6000448e835d08c618d45d9882d22b2472458f907e94930e34375810513d61bb417186a114922a548348ad9051e01b40618b0d0df529266688ceb1bae030c60249eb8dd604141c689eb1dde0b8c14890690dda1b9c07a8a7b14922c3c06c94f11d5e3c4c7e5805506225952587c62d157e01647778ee313f129261c686eb020a1b5407a8a4901b23abc7e5902f161e0ab2524c10513d60e343758eef05c60a448348a7b08ee1bb43738ee30ab21d942448abf057618ac5248101020e2ec429b80412536543c5be4bb192b600041ae4a4983fe29240568694961b0ea41fb4a7b877a338466893f519d527ae3e68827020a1bac1de838d05c62b644f5899f92ee267c5d895f10a8e273a4f5c105071a1bac3ec86d501ea27ac06c8eaf1e263f2c7e780330c3e1cda4f5c3bd0dd604143e6838d05c61b9c4138ad917821a7434b86d5091227ac2329491086e54cc08087cd144a1464296838d0fba495c08387cd15b21f6407a804d1302272406783ef27de29ec5e38205216642bc58091230c2e2c325e3ccb1195632cc6508051196d27ae41386970d3a1f3437581050fba0e343738489144a0ef41718ad9178211dc245889d1416))) (q (ReplayFast.packedGroup 6 0xd8c1cc86fb076a202c4ad8ad3038e0d444f5871110361db44a6894f11f622fc9518b95296e335a085c101020e0b8c08286eb08ee555c77780dd080e1bb437380170326122422086ad021612bc022832d12a243dc2c7d6af08c512be06e840709121bb422086ad0c563b8c00b835106c20bdc37d858f0f610e6600b8565071e0784171943b1dc63bbc06e840703261fe41b483630df60ed44ad8351045718acb6685270a3619943f689d30ead078617181050dd611dcaab80dd002e41ac11592d70dd60b8caab81050a26005c8358101020e50ec7718eef01ba101c37686e703260e6424484410d5a18ac08581e106f643dc1a88463008a5abc43041e18202041c203819305ee07843404399a0d63b8c777840703261fe41b483630df60ed44ad83e515a60d440f896cd20ca12b4254913522da0a6484d422b8202041c17195571dde101c37686e703261df44bd855f08821ab40858463267a5abc75f89512536078605f83e481bb1c04737822b0e02041437582e3002e064ca1d80dd073241a46528ce103c2286438341e199a233a440e81e11005037600b82e328761cd411587010dda09e414782912452036400d801d00da15d4afc8601013e52446cb895b03e2071c9f787c72692157412983510a2a169c13287c501ba1c221ccc017020a0b8ca1d873504561a7434b87010dce064c07a839919a2329467084af070625544cf8caf02820f4c66282a31ee112be668838719d20c4440e81e1198a0a8c1e084af20e907869f78f33180a0784672499f8d3a1a5c37382e3032625540a084890f46094a1ccc0170dd60414171943b04561a5c38086ed0dce064c2898399080a4fbc0a087a523c257e41768a69027e52447a987df0b3a40ecad047358e6a08ac34b8701020a1bb437582e3002e064ca1d810714321c1c4f6906915b20a3c52f87c70f4a1e8c00e895b269259844cf49ed997e33446528b9719d2090440e84131172228cab882f123c2200e4f68cc48e6b1c047378017071a08ac1c287350dda0b8c401827926260a3c06c809f003a01b42ba9349147f256c1a84803802e0b8c11586e70d2e064c34e838d12aa0504a1a838506221c0407a8399198a32fc6688ca5172e0a8c1e08ab9095f441c8c384af22990e661158701020a1bac00b906b0a26311c2a3905f2b41094e6628cd1194a516c672422b8e0239bc375810505c63bbc148822b20d21c0400b86d501ea33ac66883db236a41f488c91bf0c422c92115c7011cde08ac0c282e31dde0a4438081050dd6005c0c9810107320e1c188880320d633a46758cd11022103445b888705964ab48f3908d04a6458a401c24f0ef62b3c4c38130873308ac1718eef05221c0408286eb002e0e0cb3a906b19d6334467085ab049250cc7eb879719ca269c662422b8e0204143758017032603d41c28311100608943ff822b01b239bc1cc902f1596427475948038e0239bc00b81930dda3bbc1c6838510060b8c1488701020a1b9c3758107020225ec2ad8a3f267a52445d889b0947f28fc8378aec947f41ac5648512947b33ac1ed8cd090071ddc4014701802e1c04a7d89e914333eb47b682c31e2527e64ad89368e03159c3804929875e04941874701ab4a24a438084650a56005c171810513f2524437686e70dd603d4ab487f90f4a1e8c3e5865725a20a3c00e93490a5a0d2490c8a0d14260f046d54a139b4236749058d9e941b46dc83e9119058a46fa503c3c107b230ca4fcc1930d3a1bb437380d1113a09b4ab447078d3a1a5c37686eb12aa24e43e384888e0324a4ad281050dda1b9c37582e3002e11dcaab90690e021944226848b07921f1c3d18107020201045d885368e031a7434b86ed0dce064c38080d1113a0164383826d2012478490c882d195632b465089ed878245f2494c6ed1dde3b8c494862d0d5a11042b289f893d72e746858cdd1a0a090c1ed947c92531bac08295a505c63bbc14890690dce005c23b8565020e04044f59049089e2a2c9f8880b12522dd24f5c101020e3b8c77786ed0eca2ec422084890d5a18ac085846313624cf2085c06f0aea57e4098810a9363270c75f499fa432169a4bbc7af2a2925462038861005a0134092837a8e031a7434b86ed0dce064c3f280d1113a0e3402c87070dfa0d2a2c7c58f0b1214da340c6ed06c20d8c17b804d088212244b687b08b0b0e34187834884d316143d8402b980a2e5c67594b5195d005e00b85690055005e3758269020a1c0400b825d20d2281a00bc269002e1a7c34c802b10521bac49c80c30d01247684391db053e447a442c449292109a6015801710521c043c3877d0dce1a841de855b01860fe41fb904b2c120dfc202929b12f61e4c44282691c462a249b8426981860b8c35083bd081609a445c88f9123a40ec20588230b9a37a472c8e551cba37b46c6875127f5247606186a1077a4cf4a4884b5087a14dc27d89b11bd2150472c4885818658241de859d20764dc47114269971e40ea086c4532921005e0158269049e005c77788290dd60ef4171943b020a22142b58e6f0219221601580171c2609a41c194f107f207bc3f1c9870df50cc611287ff13d509a601582690577159473742698dd600ac41482e32876041400b8eef077a09a40838701021b0cc43c8883f05761d64a488ad902190cc63158775157e12243f183308577) (q (ReplayFast.packedGroup 6 0x1f3407d836904f20a4404fc0d9013d03ee127949101f615c239ac5670c511c7e2b48629809e005c4cd862914ae0e12314c04f002e266c31483390676013c38f856501f515c63e68017133615c4548471f8dce1c7a380c82712965242314ca570719166652b83868663005c4cd8a56809f013c1988629002e06742cc83f70aba005c38095970d951c06202824f267a524491d857108c207442ff92b48d9715ec6a246bf83de1bea314c331034e0674027862907e610140e286fa8d0316742eb4629867207bc07d86fa8b9b122c5304331802e0cc42e6804f0b330b8c2cc85b08baf40ec6a2459987ee2be40e887af0b6a02dc2cc45cd81860cc22d8cd611a8a307c8198d5a8663013c19885cd071a0e3c17180170ada1d8c365955729225654acb85b08b9b0cc41c7838d009e15b43b186cb05c609342038eef0bad16c629d955e86d3565c289917686630cc40278e6e86633e64373804f002e0cc44bd87931ac235146aa82490b564dc2033c0671dde1182027c04f0866159c027862d157e1bb43738565071a101c02c8369086e54cc37d44af896a385215ccd4b1aa20ae45d1404f802e266c17186eb0dce1bb42d894f107f20fcc12681c5020a11dcaab8001095e0e3c1c3819d2476297402744af849a15ac3be897b070a0e8c1bd8229095d16c67cc86ed0dce1bac00b899b0676041423b86290b6211444db83310982282a2d8c6eb08ee0b8caab86e70dda15942e68f99002e266c2d88651020e0404a1d8331018602ec0608af909120fdc0168b0300820ea4095462985c61bac08284772aae3e6477785650b9a16c4008806f2a660cc42ba45cd8ac2153436545b18dd611dc7cc86e7002e266c171882d08c64cf408383312d5e3afc57c81c7017e2c0c91d4017a63e005a2d2d1e721c647ec118919e89a3185c39b4399a11a0a748b140dd904e2b041484017802e1b5407a82e30dd6037425286a109a212f425f80c3098250ec082933d0ef60e6413c95570b4a16c42e6829f14c91736883912b224e236c89445b1a3d246348f988db23dd169684790932122236c83a4399a0d614841cc453b8b9a319c2d18e5c8a4333ac2d78c04812b02542e5872289a3037434f86990d421bac1718017032612fc06180c1020a11dcaab84d110160f9483485670aca0e3457d8a031625134617180dd097e1bac08284772aae040408380c101761a7c34c84a5002e064c07a85670aca1344501890512a23e4422889b689a30e348da907d22322bfc8ab443f92da16521ccd16723ca44bc57f909483c344bc84a829f23ed042e29d8ac5186a0f6c62140dd8dda1b9c37582e3002e064c07a810501ba101c085862d020e39bc1cc8697158215945018885028212241e4897d0f8e1e8c0f0828d2aae14b42b385a7213e0bb421f82d5071e16921ccc10b1cde0124171943b0c5a037420381050dda1b9c00b81931dde1ab434386890882539c99e85250a420e641f280b910c21bec4ad84d10b620d9c45383490a5648643148a128b631194b054399802e042c3168eef0d5a1bac08280dd080e1bb422082e30dce064c07a839906ce555c453852b0b4b486450643998dd6041406e840702161bb431686ad088214940838049002e41ac2d295e90a5a14ac2d38a7106de0da490c83510731169e0c984d104011696b56810a8a4301240c985212bf227f221fc43f07a60f1c1ef8c44887f284c5038253879a30d20f0c4650cad042e06e8407020a1bb437386eb05c6005c0c9810b0d2e1a745608a03028212241e494350f463afc0f08253157a1fb462380b9017e218437d84d1051a144c21f906483c3042c06e84070d2e005c0c9869d140612243d18ebf267a040408386e707920b8c0a094350dda2b0408286eb08ee555c22881e1095e1694b2587e9087e167c2bd8cd88b4b144c832843f13ae0f041ec8c48895f02e405f8950887f12b425491350586463a0f0c7ed20d6329c6698cc728b633c2085c0dd080e041437582e3002e3bbc08581e12876041c21f84af20d254ec6758cd1194a338440b85a529224fc467187ed0d7e35a42ce8ce51bbe3ccc66245a594c2118422d95f9267a071c75f44af85c6555c961949100da15d4afc93f103e2071c0e287ed1579078608580dd020a1bac17180172876078421f906b19d633446528ce1102e103445b8887127e0b241518cc51e661694672443f961659d4567822b85ee10fa0f0c101020e3b8c77784070dda0b8c1b3953725861dac24484410df6513cafc410b81ba101c082810b020e04040f089f92cf5078600b81930dd603747778105021611dc171955720d254ec4168101020e101c0f0880b017202fc43086fb026207c40e38ad31d7e248c161911b223a12b488f41e1802e064c37586ed01ba3bbc082810b0aca11dc17195572a7620b437381e1095e02e405f822b0ff224ea257cee3273a0b8c777955701ba54ec41686eb020a41a420386ed0dce005cafc82ed08c64cf475f8f3305aa48640178ca1196232ac5ff8cbd10220a8c2d8943687332ffc6588cad2c3a28e2115c407032602e405f947710c20dcc94286fa83c3005c0c986eb01ba3bbc7718105021611dc171955720d2101c4f181e106a60d2c4ad80450df60dbc59941e1832608aa085c5670aca0784171943b020a1bac23b843d01ba101c00b838f02161d1c3fc876306d2) (ReplayFast.packedGroup 6 0xe34203801f077a005c4cd843d08ca002441384e70d421d043ef8ac10f4a221422884390b4a18a403e84e51ac916965d08b82801303941c6838f05c6555c21e903b0b3a15ec00f8017133616942cc85d7067e00244828f91020e040405d80c10d3e1a644db8a0308a22542314cd6f296e35c2004c57b2076166495188b5111e00246b18cbb1a25175e12680c302be059c69e45a581ca40ec2ce838f003e0ef400b82e3267a501c05b8439067e12f4004d2a3117223e481d83bd00123ccc6279617296e16b4612459989ca16ac6b9456b904e2b0221cc24d02be169a1ccc46d0ad90cfe5d783dd170506c61128749038a29da0c5c6a12b2d03962ad8565002e35142b2801701ca52442bd95970186007c35081379ac20f7460f40e58aca005c21e8d450aca1e1c00b81371cde039209bc0171749039695188b911f2216481d859d1ab201f60b584012af61502027c3d707aa30b200fc6eb003e005c6488567002e007c6488017003e2e440278c9d191e090420588b911f2041403e846529223254a9495dd192501f623b843d296e156464b404f802e007c2b28c90803f1bac00f804f020a051497780e5030a0b8c07a907d237e46d414e803522ae555c8db805700fa210c465896881cb1bac082804f003e0b8c36a80f50316007c02786d501ea039409b418b826e555c23b92ef028b46fc88c829f20f904de83492ef237e46d483e86191649013e375818b026e0b8c00b804f04f2555ca488144809f013c0c28105003e41ac97781b0809f1bac09b838f06220e340c58105003e005c072906b25de0cfc570832b068235640278d45174a1d340b5881d081a553c42e88b90732197414e88a322d642e48a986f31be5105640e840c83171bac0828137003e062c23b92ef20d6159c1a2c47725de0e341c7852d0a56427a0c5c2e3003e041409b955708ca41ac0c58185036309c4835833f06560d042d28b4707320a745a4916a83170b8caab838d071e2b840c581b102fa118c2fa92a683630e3c19582e32aae0e3457094a708c60044985418b871a0b8caab801713361b142249407031605e402396af0059062e99e838d080e0e3c00b899b16563e443fc8701136e1a2431786ac828b357c6a28d111aae20749c992cb081904de00f82e3002e04dc1c183810f1e15ac0d781452aae09c48354145a92205120bfc1c9115905166a28d111a622de46ab41378dd61d9c00f81050f0e1594072906b009e09c2072c2e3002e09e4aab94911aae2e946a284391a21013e188906b25de0cfc1958b54803f013c0a28137002e05fc64e801f1912093c4cd818b191605d41a281b114ae03920c5c017191e207420688b912921d3caa18c9f0e5a15ec0c583318d42324a0c5c01709ca16b464a854717f505fe2b48137802e007c0a28c89191e013c36a80f51722090420588b9116a223c198818b193a2074aa2813702fd062e0a28017191e007c6448b910482102c45a888f0662013c0c58c930b3205940b48415191516666448241081622e442c818d026a18a2198c01705c60cc46434137903a090420588b9129223e441d9483296e5a5488881370e364c220c5c017191e2e44120840b117221640c5818d02d6156c64b418b802e323c09a8bfb0e5a15ec27285ab192a151c64f41458dd6062a072c3f907e605140728428868b040c12780171336295c1a2418b803e062c35093f88317007c1388105002e007c027899b05c6062c52b82e3009e007c0828a2d031741a414782910316006c00e85ff0c02085c12682bd061615c63cd83f8887309049c992cb08150cc613c95572726524464a417f992e54ec6454095880a025200fc6eb087205fc00f8331002e35146b08dd70186307a21cc17f003e0cc400b8d551ac216ac2eb434581122c120bfc0170b3205fc219857082ff16642198105009e16649779069003e4bbc203852b0a5a10dc1a7953306d61bea033ca030cad007e00f804f002e266c0338105087219840bf8159154105fe08286a125de005c4cd82e3018605fc834947482ff15b4aab828f02fe0d12330c4390866019a2d8cd15272635c221cc0170ae2013c033810525de0b8c83488890522194c2fa8abf09110d162b6959908722a5c3f887f910021a645124067803e013c00b899b05c604142cc86611922019c12786a101860fdc2028aa1068a41a452f81d10b61198617180171a8a32446888d5f1a622c5c5d2418ba0d22224147953d14bd019e2cc818b07de019a2ccc5990d42041400b804f05c611dcaab81090e5a327c2d7862981862fea2ccc2e3020a11dcaab804f002e04242b8cc930e5a16ac2d68c9f07de2fea264c9610cc1062e00b8d451aaa57c460f4067802e35846a293f51aa9007e37580171336013c41480fb003e2ba40d1401f8ab6013c00b899b1052007c34c869f0e7624e200fc73b009e005c4cd83690aca007c1718eef0522019c084d31f20d1019e6478c9f27ea324a00fc8290f22201400b899b06d2040c00f808916c1007e00b899b105203ec1b4879102063e3426483f700ce5244acb8d61021201d44028ba52ca234d400f83a1069e2054096818a899320141f484c911561c8a264c8052ca2057c56e436992ba1d5426440fb8d821b0c3948668809f013c07d801713361c7c2cc40fb8e6a1bac314837d0672013c27381a7035e209c17180170d42)))) (q (q (ReplayFast.packedGroup 6 0x43600b82e30012321c00f8547192a1b747dc82a1072a576a03bc0170012323c00f8c9f07ae0f746448bfb00ee3242070c23b0825022e0ba86fa80a305d408285028013005c02880090ace3512028c6eb00a101f617b91e080a3022c004824f002e266c171807d104e0384086805101d2524436295570d3a1a5c09b8531140604e209bc69d11920b8ca489557070e0414834410d80fa209c00b801f01c21d041de805120764cf42ce87df0f463afa072c2a11a7501f600f801700fa038409b407d8012007c1de801700fa05544c2903b077a16744f3890b038a0f2a03ec009049e007c00b815301c240ec2ce807d02ce030c69e40e18ace002206ec3c307f5022e2b48008810f0f7460b40098dd6002203ec5ab1ac101de81d80870af5002600b80770012351203cc7591eb1002603b8017001201e406e8051104e007c00b899b0d8a043444e869d0eb6289c62340798012582403b801701c1002603b8017068a0022028c18b0af5002606e807700f2005c004807d00a2090420988b910b2022c126801f077a0b8c00b80e929221154aab953b01ca411409686810b4d03960b281690262573469b40dd80f201dc2b6407980ee002400b899b01ba01e4b0480e1a54622f448a8d61254a307a06ec82906d203743c8884b11121c1a06ec8050e0d01e62ad801700ee01e4045c57b0186565a03cc01700a201dc00482e32922555c6ac816b254622e442c9487263e1cfa028d03b0186014203bc00905c6005c2b2808b1aa22e8c687824300ee30740708d5301ca596c06e890d2d8601e444793931a9103962d6819081bb005c6a58ba3048635441718d0f2cb603744888d4911f2524421e94b681c30b8c00b8d0f003e52d429983d101c2346c4888d391a96228cac78079291e34ba03bc01701162e8c12185651aa2206c1718d0f001201dc6a985471a92039403c9393112e24542ee84e503231a846a340e5802e022c004856500ee354c2a38d491746090c6a8881b05c6343c00f8d4b02d61d3406e859d0d4206dc6a38d1b09ca0fd4a4640dd9746352c0b582431aa2596c15c8911121a21644478191053a4e4a03bc017174635441718d0f00ee5b0c6a480792726225c48a82d10186351a03cc27904f654ec6974077802e2e8c1218d5110360b8c6878403145e28ac00f86d501ea352c2bb874d00ee01e40618d470b560b442de82b91222243448a87170e261edc268865b11f2223c4929393296e1af44bc408b802e1594004801f04924a8c81d857b011622e442c80dd03ae5b0c07286a104fe07741ea85ad051a347a0eec27f03ba16b40c681691a65075e00485650116037400b92a31172228c42c857b20760924411801f05c6075c0f380e5051a0bec1ea81dd0802348a17dcc2b184a305c0b5874d07e90a362038827003e005c4cd84e70d422b043b095fb04fe16b46a0427f9846139461040e5802e1a8407241e78b3a09240f381dd0b5a168c13f8d35031909fe1de8ba1174e171c5d641e7984a3054aec8c1883af00242b2808b01ba209c00b903b0b3a007c1de899b05c65244224955707321a7444e906901a2578446440dd802e4a8c45c894910b240ec00f833f01ba15640ad40dd904610040ee8c2b185a1eeca41408b849a005c004801f077a266c17192a3207615ec45c88b50b3a228c44781050186022c413854701ca06dc138888920d209e4aab85b1291e11dc29686e701ba242c2d389990a560a3494292191a2d06de05f80c3017204141268009003e0ef400b899b05c6139cb7c931f005a50ec444906901464fbc06e895b0c020a342c240e5974e13945d4408b803e0ef400b903b0b3a030c082857b05c6021c13890692aae524423b85990a5a34f40e2890a810f007c1de80170b3a10e42eb94070b3101465d785ab174d002600b80091a8a0b8c00b80091a1e2e8c0728d51071a101c1c78087183a06dc6a587630302022c6a9882709ce1a840a0904900b2351c69c8d490f4601446a6408b85c6005c6878ba31aa2007c0f383d1121a34e44478b1304f2555c9c9808a836f090c40d82e3002e343c2018407133605ac3a680e11aa6209c2738ac10ec222140a080591a9234e43c981b704fd03860b5824305c6005c6878403003e079c52089111232075c47c8869296e038421e808ba9223522043c01700122e8c0728d5110360e3c188838d080e007c0ea80871a9605ac0458d5307ce1a842a388b11a8e352442884e51f82509449a807924d5022e00b8d510e9a05ac126824310360b8c687801f077a266c17d815f0b4e059c48594071a7206cc6a4879706b50026072808b071a0024203838f003e005c4cd82e3089e169441384e70d422b042bd810d2b2d169681d838d0b4a565429d45a5871a06043b195571626311a1a2c6a10a8e0d12227c0e501160e340048407071e007c1de801713360bec06184390ee60d16acb857a811715640044087871a0604203801f077a005c4cd824d010e040405c896b089e0d14b054087849a040c043808b0e29056e61283dd1ae9052e0a5815b00590bee05c80bf03e22c0c37d407d903a205c6bc400981ca15b4072838f020a0e34203801f077a005c4cd857b2076167400494912bba0d1423b95e925de14ac21a852d08720d441b182fb05ee225432b861301421664b0b4009a54622e447c885901ca40ec2ce857b071e) (q (ReplayFast.packedGroup 6 0x29a632b8a2687eb323c59683f5192929960a681eb000200b2530d18522fe452c4ae93da94bf00d49ed4a5d8a1e4fca52bd1bf20fa10e48ab4a559a02337c685962f1681294e1f083db1959292e83494751016292688c91bf236a2c448ab4a41943a28e602384ee856f0adc35e8a03075a0dd2517c5290a4e0d4a516d1c528424472515d1c72842447a333c5af0ccd289688c94212369043608683529443472483f829f2235286674d95be942b1cac39e8612941b33446028ce50b46360a192d08b064a414a503c34b29b60d4a272c04506a50fee27283fa93fb01c41a2427f84fe01322c7d229051206042c7886093f3035ca2949f58d8a0024b578a8693db4d6457749eb850e0b924f3c1430c25278e75595b505c1275e25286aa93a71b444d349d199c226de2798b34934f03cc170499f980a2cd467593b719c5261617082e492fb18bc755496b80b2122c3b2496785ca0bbc07382e092bb00d401c905292a3074c00045b58756074a207c40f2695166e2da859a9297058454c4943a3aa421414f911c92771edc1fc4935864246ea02dc10100b524a66968aa6924710f4a2a48e785b6580246dc689116324041cd484580122d3a33cc6490cf119ae33588448feb1fd488c48ad82420c3244ec90109b50f8e2e48a810a6d0f5e1eb8e2307c6314a173c40905cb0b9c1724897a5fe137a0dfc1bf2d91223e0e290469113388432f8e1e87af0f5c1ea8c669023204423048859cb2168472b487989e216ac730486997a604d4787485da98659f46e048518d8e00243de86990976280c144865690972ce441dc57b19a506fe0df8f9c90730c84b1646438c8644aa416c03d060a13ba272c4f309ca2d7a0dfc8cd0aca0e34082811f077e1ef437382e5007a0c149d2860d05c206fcb4c47c580121aaa173c00905cd147e3e2851e863f0c7c8984811a5da122a401c7cf0f8e1af23f6cd8509bd1fa634c87b109111f8e58d84ed17951eee26f934a8ef758fc57641398ef604e23dbc1f503de013219fc5f526bd0486090833e8f5331344a18d4e8f37175c35546c389761b0c32b47978f4a050a3c0c8050fee1e423bbc319064a45523b6c5b710551dae86d91210632465a3b0c62b08821f1c353475b8af632b23abc57b1b4d1c0eb078703024b04940908b5906111d1634684a08e7f2f2c2758bce8d1b1a344fa473596e22ddc2768e688e4f13cc2788b3c8cd31c9c334472d862e0c848894729996613ac65c471f89ca374238dca4307091c5e0d18a368e2b101c3ac84408ccb372427b8b508b4b1e042d240b78cca02da389c5ad18cd1c062ad85148de7209449c46dd8cd62a9a360c8250fbd1af62038a548d0b139c1e4468183fa2a9a335c5ff0bee19e2332d46724a509ee34990ad04f60afa330c3e904a1197627088010ff61c3c480450d8a1a19921eec3dd1bf5196e48084e08c6733cc27b8b368c5331bc32f8c708bb71fe458945d78c561f3c22086a88b8f0a2430945bf94060d122deca6f0b63139c4bf431f8b620c7c18990ca8b63467c18c90e28b4b1ddc22087268b330bdc1da458980da20e2031c01b00c5087e14f821e81f313a407c45858b0a306a027cac5009d16161e98a068b071a5c50a44958012259a104c81d04110cc63d4833081cb1c2c07241cf839e1252291c4090a45140e0ba8502897714cc4db4421897610822aac70b1251151e03785548a6700243de44e38d3a1a5c00487bd0c25027e13c809e89a30024172424184824e02227c243250107f634281fc88730a7443c440f89be555a1fdca2116b90fd6276857a87cf225432b43c5863e0c8486e43bf80264ba20adc15b1a950e667998fa0872b0d3c3a2835286d3004c4e8435b90520984372866a86af0d5c2b64345ab7224ea19fc12500990cc617f83b485f720a43c842e38b5e392a168c2d119860f741e18cce85a3304c6008c028573205c319840e851b29f41a8427f8b12172213dc3ad06a108ae1e18e0c83cf090c5e441dd986e369c1ee8dc083af0f5c64f41b7944a0162043cd2b010e346a0d8c3cb0b05013e0278db11aa506461e885da83172e8c5d78dd71705059e1eb959c8273307c6b08dd71a8904de022951c821b0d3c1f5830e81cb0e8c184408b81464b0a03ec0b9017e00b203bc6230d590146017950b173d007e2b6851d066d005e0e381b08013005c171801f077a0024647807701ca04e464f807d080e01440458c89038a575a072c077002e0024647801f077a0b8c5c88137193e039403ecbfb07860f546468c890d2e01f2072c009002e04dc64f8c8f05c6321c00f8547192a043464483bf191a4a8c9f780e51169043600b8009191e208c12084130012005c09b8c9f09ce151c64a8827191e090403b840705c6321c45e88b511ce223c086816b192e1d8c02c87a31932570c198413780ee005c0048c8f05c6007c1de83d707ba0f146448bfb191a071411540778012005c00f8c8f00ee04e464f83bd02ce2fec1e183d5191a32243d28827026d059e0048017003e323c03b8139193e0b8c64383bd0a8e32540b38c89077e323495180c3134e22f464984e31931059e2df8c992076167c0618c928273266c1ee83c517f6323420281c50fc501de004801719162e440b48c8f0482007c1de92a3117a22d44478077104e04345fd83c3191a1e941ea8c89026f1d043ef859d2075) (ReplayFast.packedGroup 6 0x270411583dd07220f444e04317928a0c8418b872d21f20a7488a498b9cc213ac72a49258ab24d2a393cbf90b5e2e3235cc6b9124918ce39386328da71b4c02c40ed81da262a503c06909c127de90b8e4693df0eb4766872093b7138407696dc88ff1fcc23f42f582420bd24d3ce1907aa317a4cfcbf306a1080e3f8820292ef37d46fc87511d05257683992d092a3114c3af4945a0d60c843d647218e42466a33cc6230cf11b4e04f86d28db7206436d8aa2927348a414986bc9177050c98a488b81a21f7a427d2bb243e1c2e3859476875f01341d788ac908f21841bd461f8dc6187c30d920486430c4c190907b053e46ca41cc29f212508ae1158e22900b071c2ca418f80f6063a3d6d06722920a74882472da0ce0c5c82c439986a214dc1cc828c8e431cb4b0a46938ff2200440281b68aff1a242bf4125824a0c2a348d4672452274a332c37d037d190e4e99229249d185624586128b33166433243ad875a190a2ccc4f116a50eb641c9143064642c2180c2f7109e1fe41da426b8f5a16620a9c691258105460f9872082271a4c1d6826b05e900ae004802b0226092c18086a102a605440cb84b185ce1c820a9c02b0226054c00483010dd6042413885c526360fb4b4c87d90d4212c459c86e714f9054e015811302a60c041f785c526350c06089802b02aa00ac00487bd02264c3c4508eef0c2a552c375810900121ef40158113261e228429a86eb0daa0c0497d93e090233ccc92981d112ed102e408801b003a254211ac247108d044e004947b0012033425e802b0dce1bac0848939046a086cb6b84d115160b34170880b05420b2444588bb00121b544a2840b022524e61738009019a12f43a980090a6a5b5c2b3899e8fd333446758b3519220034671417782ee0bca3c0c84900e512c636794bb0eb502be05784b08ea7065c383c2a9150d18562b3802a89cb047416a448f8a9a25aa15bca3d1921059e00480cc821f156c22e40798e0e1ccc3c0402b80f209c424780790dd6043c41480090f7a1b5483486e705ce1c1c01584a507f20b9416689451672519c4d384df02ce361430a8a7b095a16e415b402b80121ef408782e70e0e1bac41486d513b61a7c34c89390aca149c1808ceb0056297c2f985a10b523392247c4e5021e00243de848f0dd601e436a906905ca075c1668a4a89cb01e4138448f85ce1c1a0ebc95d1912075c64740fb8f221d4c3aa84ba80f31bac087882900f21bac087902b021e1bac414848f0fd21e443aa875300121ef407d84bb09ca0b924b9c0cd0196006c4fb44e5819a3d541f481f905ea0d3c4f78a38891f1fa4004810f10521bac3de80fb259220fc3c887530eaa12ec0668f5509ca51dc50382f5008e0d3406581f3091d139650e84e529e9220e72a84ed16dd212e59184ed18451fa639d810e8bdb156c505921c891f272415443d796422d040c88b3083bb0f5c0ee43f5a9f62bc48124301a3aa47148ad90850c323bfc4b4410fa63e043c375856d2a760b9c83486e70dda2e5c6748cbf06020fd48ea91c5210a4474aa3827c87eb00243528b3509e617cc67096af097a17b426d8a0b08a612ea180c10f19220b940048b350daa0b345258aed19a213cc1ed8ce10d4233aa15cc0b10099059e75b86ad157e0b84220854d1411043e087800902ce129406681ef2c461a9437584770dda1b9c3de86d505ce0b9498f8001059a41a415b82b90f9a1a5c34e83ed091640940db89a708c50ae62d58a48856f471c8ed9087056e45720b3c009021e1a9437584770daa0b9498f906914be059c52d86a114c6330467a8b991926334caf18cb082cf0b9400486a5077a0ae41f98301097a33d45cc8cd319ee059c658430189be4f442478301165a13b48bb41678486059a180c48f0602298457343018b422cec0068cd885730b9437380090572033442583e92d5e411c4d342b9a63e0b9417380092c461a9437686e70f7a12f426f82b903f207bc1f480c5017a0004823802d05c208a418084bb0ca2072c3f442b9877a58245b983f70ab24f44231848b0f2619cc1d182e101d617b41a7871114aa0ae4544410f8dd6043c1fa42158fa61f1c24584e2821f00242528f55019a11dc37686e70f7a1b5417382e5263e0b3483488830d3a085408789a7167225168ea91c522b6421415bc6190871043eb4c82b727ae0714087830a842b1a7434b80090f7a25cc17093ef0446086c4a28215040125ce34e80090f7a5a6415b814129ee19444b948838daa0b34525931f20d212940048883149229b45298d42949746fc8da861914ad29265a08cdf09e615ea441ceef08ee220c170855925a9220e004868b29ea1ab4022862b06a508560fd87d70f960d3435e821487eb1bac52584770dda1b9c36a82e705ca4c7c8348a4911060fd45368d4312bb294c66f83d31979220e00486970d3a1a844258449134e220c26f43f58daa1bac98f8a4920d20fd46498cd307b633da1fac6eb263e41a417282e714961bb437380090f7a1a6434f80c5017a12f42df84df02be0fd423b8349158e25742ac9699075a25aa525c0090daa03343508a4a94bf471c8ed908714be4572525d31f14952a2e5968c9517f64edc64f4a81891e199c530c4ed1681257636a8a4920d2298456382c30976446c890863512ba06a253ec9a705c929ee8e4907f0872456253bc81b200d))) (q (ReplayFast.packedGroup 6 0x139c03984c8839b0fc41d281c9039a0e8456b943c8ec31cd433246038ff21fbc3b04395850e529c3f042f5869e0d4c1ca82f50faa0a02130c25f04c2064c301857091e70b9c026488b827a222616682e4906710a44198201044a0704456837d061d20ce19481ef0a620c22408c2e70f6d1f8622d960a8e3f23cc278871e8f570b9c53845b59266501478740b3816616d2386d4ad25fe0afc3d58592875b0eb43ad4665a1921d5a318c57b111118763559519111518562bd83e886630cc4309458183660ef400480f513da3c3c2c087e119d6139c4b38f270a09160600480f50b022ac428285ff08b517a635583971d562a2a2e4c62d1d550f5e1eb85168b73148c172417f839a05fa2a2c1e1225e46748708f6523ed145eade96710d69133e67285a3180913367428c80868709241a144c7944e1392249c1f91431114694d83632dc9113e64c85a1193d113626f82e487d32a2471d43e390220f8a033c69d0d2e019c2b543d7aa320e5cada876512fd0d0e1238a10868328f43184151819a01140a8432b85ce2a0a17cc2e70882185210ad141235a1334877415b965e13b4659414f8aca0bbc373814f0c561ef417386ed0dd6056c5368697042a200c263847682b7053c3a0815b0cca27a20adc14f0dda0b9c19e832f06860d04188826d0dd61c443de855908ee159c293851b087a0be425284bb141219544f48aab294e05941108ecb0b2a056cab2880b15762a0452b415b8a2641ac8328b8f153217442a2815b106613b4b468e3085f30b9c136862b1dde1ab44ea96cd2d9e103c172858514c5053e2b3814f071d09fe17381b6829f053c33281af0719053e2b386eb08ee1b9c173814f0d421a7434b88270f7a0e341728a030d7a15ac52c814107921e8c98f8f552d3211320a7c14f032306bc0df414f8ace1bac0a7838e83172a5c29b414f829e057c0a7827f071a11dc3de85590a6e062c34c869f1406064425e80bd018a103c57b4191818a4c7c05e835105f21144386418b84fe15640a7838d08ee3bbc0c583e913965a642318161080e0d94aab92d50f6d062e29b85171dde0d4484f89cb05ee118cb4c816193a60b920a7c27f071a11dc3de8559029e0cec1fb8537019a1a6434f8a0302c22934114817d097a4f44b6b84cf08c5058623b9557097a1eea0a7c251071a101c23b87bd03160cb428e8161029e033434c869f1406238c249892506f608a40be81231309062e2ac827f071a0c4423b843d0a6e13ec2dc84a50d321a7c227854106560bdc3868a09031641ac1eb8abb09da3024664819119fd062e16883e50315150698f8350889f1ef41c685b90d3e1a64501827f0a6e09442ac840708ee555c32a86c725aa1bb42f4418b8316056c0b5844f0a8201ec47e8b4516462b0c5a545b984fe14dc1288559071a101c23b8eef0a2e0d444cf836306c20b9437686e725aa187402645179dc63bbc985862f00220054a2486ad08c614543448687188109fe35284c1071a101c13f931f0a520d441b182f70b721bb4373848925d6247a13fc38d080e145c9ee836306c23bbc23b855904a20b9424492d504fd145e7718eef261618bc00894490d5a1a2434384770ab2145c23196df0b91123e343848f08812b66152896a95a71a6c50a444b802200742254acb96322e1a504c66d14112b2621f87b08def1bdcaf5859f1bb52aae29389e90432529a3e1c245278603da2bbc8150aee1f0a4f0c9e10b56167c5bf46d785c21b5c27745a986463b3490c456b880e15aa2bac575139514cea2e8322879714cc2d443c7878e0f2a4a8c6cd12a129762dc8a5c8e0b098438249d584be27524bcc7bd00122b7a20ec7f11555049e20e812692bf00244af487384ba21ca20cc41912f1169e12685a69477090c51d48a784c2229a2bbc2430aed25c631589708d6b0a04a25882b13b11ace35986b512352b162d18d048927112c2494ac1a7a21e8c6d1904695332a6464285a118f9112e2258a52889b113432a84ef008a267a512c14514492aee8f1942122552ae60099302956f239c02c43c787a60f1c1f08e02954b05740a6802c953f2294adf4a998b5e168c7444a97840207040e38514952b1a2c16c411d823a548c38583068fdb307461487c11645044e08980588b0b1fb44e942538b0a36641298d1a857315fc15c96dc8feb435c8eb911d16f647421e2c59f17ed0c8e3fa83c522460c8c85446938fe21a4a548d191072646aa545d649061d24d68eb8935223929f68ee91bc94f7048418346db8cbe1b6a18bc31720d529961228f2e94c74b549a582e094c330e42cf85ad187d032642f80c894bf297c307464589be555c3224a5f81da240443e45458e9a05ac77d854494b700c478b49af935e1382371c5e10c022202048c0150121187e30f86e32272185c89b4a57a3ca50848974a5586c60e8c02c4a5381da1382525c74f02d2552251ec405060d124e01680ed0925176e328946a876b0bdc2ed83b4947307cc53247818f0200b250ec55918152826224847693ef342c2d78c1093e70a349e8899e8c4f27dc27892148bab189c2ea49c1850e0e1a3ddc7bb08ed251636886bc899f18047d084ce8e6b45a42788e508e5b37046d38dd7186d191626e84db01e21912307c9f30e691146228802c87bb08841d0837a87a302c46cb43af8c1e1452190c36106c60ebc3a4804c8457) (q (ReplayFast.packedGroup 6 0x126e34496be83c7207c978418d8486078c0c6442983f6016a0fec1fd118110762b28928883742b455b41e78492079a205c02106220c8c90c80c324c50fc602280210186058a1f1c3e30b5e168c68085091a0d0f8e6058c130a12199a15cc4db09c208a415c43df80664be215ec25f10920afc15e860d08510f5e309879720490c7618e94d8852f3d4450382968127005400e8092879b15243af43c3871a2b8c187429186ce0a421d8c54f0ad90ebe23e853680b7008402d43ad976a3704b0387b91b7103fe3d4820d01fd0e962968476863f40ec18f8af2872b236c3544349804200242788bd8866300840048868863f36bc36f8d7c85db16dc29b42c5a24a458c84e908c8567149423b42738faa1f3434d81b68277074c09d418380de060a130c02305fa411a120c821048103fe07f826118960f0462b4261879a0f646ff425b8a6e15242f3424f915a0dea112c97b14d508767518d5283bb37a45ea816f178507364e082e4832f0e5ca8c89028317286c170417f89161182086d2190e5204320bacac51821055e38f815682e7015483e4103816a040c3a44171934e36d20acc8970d21055e90890a124120b1489f414984ba01c401641478ae20eca086c34b24321d6a085c0b5093d038e13c80d90882038a081c591094103fe6a48c23078634fa071c7d50f9a25fc16f86d2812b0b7c519408d8d26155a010c09505ce040c010808d0e462b544554095804202e405f824f02aa157420d809504b6261c48b82731f3239d42fc818b03e216e204ac567004202e405f8155012a2b5448b40958202106c010815504ce15a42ae8009033a06b43db81f7038e02541be84c9133d025601081550202106c133819d0f6e07dc2d381ad038e067408085690ace0084061824f02aa15741c382e5050e582c2c2839508b618044194089957a3552010c105004102168f98839225501ce63284f118bd00862b480090936222c010824f00e605240ab80e30a6205d420382a91152056413885670366056409682e5050e02140d3906880e700840ba84070df60b9437a8021049e492413881750ace59ec1c0855d080e0aa420d818500121bec172809501fe01cc2f88f2705be519c04480c102161dea044c1b3001203d4016896d03920854623851f063e149c3f085451ca659942824073812a00841728175080e1bec080824f249209c42b3855d05520024039808928ce1dec39a8512811311844c285ff294e0eac15f4073804205d4127967b0aba49242b3827105ca03fc04a84070df606cc08082a9030a0304016896d024250f4044804f00e503fe20386fb020200240e683f907e2268406083a9074207444c2943d0a960d9c16f87490fa21d8204ac02105ca05d420386fb0202093c92482710ace157400882872bf20734b0589850112013c8358a46811305d4b4c8a6f07560dea010c1050041021e9288330809f013c043408599a232bc6028823280900a60428c1f07aa3512010c0290326106c12780090aba159c044815900422a8429a821d263a0bb4afc8095008e4d8c1398147069a17d42fc80ab2ac60c3cb2483e2812b0bb41a483530e8617a2010d31f033a093c20d808902b2099c15480090ace5a4c2b4855d0052040417286fb012a519c26482e504ce0d441d28555004204e44158a4720d6027c16f813f13b100862e085b70e6a00845064095930a239c04a85270a361cbc3a0870d1056102c1d8896a812b0d441d2827b0242176c1d580590eda074a044c0891f1200a40c9808902ae052407181970836093c00482e70f56013425285690ace19f40d382e501fe14bc0d385670aba14cc90c80950756261207fcda71a3a30dc1ec8a24812b06cc2978529034e04b42b48567032614cc49a8a7d03a2145c29d95e5135d022613885690ace00a40c9800913ca2a8499c82ed263a19f417282b303ba311c98689632c1e41a4b1f83ac810b0f4c1ef8c5280e714ec10a85450a4e147a014c10500e600a40ab8159025a0ef40048f810ace15a40cb867d044a0fc4202824f0012040417286fb13fe1a440d985170b9d00a62ae841b021a3e341338089220603fc046808500e600a47c680ff0112093c0cd872302fe29c2014c3f907e21f743ec80950a6e4f4401483ae821b01cc004855d043a15a4086825b0c5e2a841eb410d80e605cc2b4933902e24c7410e855d001213241308aa10d560e5c0864173801201cc10e85690ace0aac98e824f0aba106c07a83f90fba1f643ea87cd05ca14dc130861f02e61734a339297154241a433a871f0ead0ace11287352c7e519c9149068844b250c5774073834e01ca0d7c0a50d060aca039c1af083601cc112833904ce067437d42258836093c13883f904ce1f743ec8537033a4a5c29182a9281615c2039c24f0aba002420d8221044608944c985670ad20aac7cc89e5067a0b943488581004213044e3807280435464afc8735004101ce166813d0ad2159c4c980a9044a08842ae841b001213040608537005a01cc14582df13221ad420e882b0466016228bc5b51036394a10acda71b7634744338c3682171cd431882152405021e0858086899318ac3a0851685eb0b9c391417f82b2022404282250446093c00482e5059a04f40bf84c914a21d042de82f4930b3c9c17089d32c091f863188aec874b14dc4cf858d13e501ce07384ef2c0a) (ReplayFast.packedGroup 6 0x41ec01b861b02de0206040883d108648e44969051133a198a0b7c1af22aa120483d931f222e084c8d9861b0c7a0a6c1088663125609d44b491a51cde084c8d9931f222e06bc8aa91af090241ec0b7861b0c7a0a6c1088663125609d44b491a5009246640c2812d0a3e0c44493923926da0d541c48037105e3ea4232855f234e25cc3ed84b523510846240907b263e445c0d79155235e084c8d9829b0066015430d80370daa0bac16692f510f648e446a884104ea249c4b48ea7234a5ab48d3416f8c3618f414d888d04ae087c4378871247220c49b686632ae21d3c36c94c6808718b425a86a8806f041410991b3235e00dc8d381af22aa017c07a863d263e445c14d861b20f600cc03f8737274620f442186d9247224b49b685e502de084201bc0370086469201bc0f5035e455410991b3263e445c30d91af1f52041483d8037213a2bfc18884ad085246c2021c0210a5a010c01bd31f222e433401b80f5035e455410991b30c7a0a6c83d805500fe20f491c88890505084e19a80f504260ac41374335873a0cd48d342b1a63e445c0d7915505623fe483d439d842609bc8d781af22aa4c7c88b821308325264461882f177a1f6c26193f123510cd60d79155056241ec02a931f222e0a641098fa908424694310841928420e741888185084a48640a78334884314b410942b18562084a20cd1af095a129c8d884212351084e20c846f20f6084cb5891a488df106423783358dd619e2109c1af22aa4c7c88b8299066a4ab40c2919906221e3c10944198dd6469c20c91a523321e3ca824419a63e445c86681af22aa466420c8299032241ea20cc0370c4210bc461923911123bca1efd43b22f50196032818883fb1bac31181fd03b506be0d791b30c960b9416f8fa903b60c5437584a2835f06bc8cc41a1834210620d7c48120f60b9416b917b05be0b74166931f222e3ea41ef82c3234206d48d88483234e19540389537106a1edc4bf83f915f20fdc1888ebf072222348d481af10dd120e8d7931f222e41ec14f8659087a519c9f891a90952131467195dd19d90f7e98f9117090241ec14f80330c360b9416b917b059a413c437887510e221fc41788411062255c24191a7044e406c1ef8ca31d4e08fc9ca4483a63e445c240907b053e0b9416b917b059a413c437887f12ae46a464886552a6e3ea444f8ebf097a46940a78c93235e1bec2568587236112060c89198844f186c14f8227209d0f7e30d829f00ae0f7a02dc05b153d0d3698f91171f5207e4212831104fa46941a696a6884b07e402d9510883300843a9434da63e445c0fc8fa900b60c4413e826f8a5a4692109c38f233106d635284c10fba1f12025c04b069906660cc83be833f02d45474195955e07e40cf81950e0d05fe0db817e824f226c0174051871e55dc1c64031900220242eb847e801f2e7c121881b0ece288c50f85390e9a05ac1378d27084a55040289455265e53844838213121a18ec30b86f100ae197c018811111c223fc269883d109a24f403f926b20e216bc0938ca30832235c469800f11de06d428384872799049e27d8a1f0d6e2394a6284791a32504469284830902049a269c111006218ec41788eb0d66246c65185070902036c269442589ee13c42758b431a3e3484212865f19111096074874d103610943b8843d129a030cb1d8915041e2714692426f9a3a15942b385591a462e7c0178009168609bc68d422b845614ec52b4147828e29e42bf44918fee1ffc3ef418b844607140c543218642049223dc8270c4a1f1c34b86e50fa6279a223c009029d093e098824e848f1d542c1420f841e2e0c2b38c1e841f111c614820f185a20541218c1d082622f448a847b18421244123857a8923111c3f64247983e111c614820f048e13ac61184db01d2489ca454447888e1242107c20f183d12462bd8c1c841f091c2b28c2b092230941078523001241248a7420f8aca30ac5fd881b048617744888949041e30a432f8aa30fd61b82107c5651856206c12185dd12261abc5fd8009164601ec107942489232fec40d82430922241ca70865f00f6145a248cbfb1036091c29180091852197c27584908a472c8c29184f718421a846144491884a308c21e96d2848f307c24882470a6600844258c230a6a2c8a299c5610aa9091e5c182470a6630aa123c24718521b142a28c22848f307c2b98b2309ee14d41234573848600242b28c2918562fec32f8559184a15548a389068aab309435884c30d8a1b446148c150806207c2aa852309ee3084591802101d22e0c2b28c2b17f61d3432f96951f4e10944a68947087a23ec490963b293615cc6134555985212443a68247164600845c1954112222fec4a4865f1545091e61186d1182a1b146148819048e49e44b28bfa8a6b091c2aa92af0ace14d45c145558d5e244c93c454580122c8c40d90070a6b01ec5fd44db888e30a440f84f716460084b699049170610f461282430bb2244447c94b7092315946154447983e148c22385671705111e60f84470ab23092223cc1f0012212c61084470972305420186c509b6124461384e101a62c8c5fd807b048e05ac2998c2b27d2215442b86a111ea20dc49f8c2d2916526c2bc85768a67159460f444797f600245918447184a05acb468c1c84df09bc951452389e213cc28bcc2900122c8a264d03b1c3d))))) (q (q (q (ReplayFast.packedGroup 6 0x84c09d811d13de1bdc5098a9123e1084e16082e702a208a402280cb015a1aacb6b93e11dde552c0aa815f03e607e4297931f003e1d64414871500ee0bec10987210ead0b064e581f305ce05540f581510452156402280cb015a14b40a782ef2dae1bac24682b3874a00ac32a8462855b460c1608393232909f617381a125ed099e9a5837484a705f41b94205926216ac1e241b185de0b9436382e0831b21746e08da7169e26946da41838e3a1bbc46f417390121fcc40086e51551051e1e381471b6634ac1e08da4828f1ecc0d883cf07b6366209dc1c5023a0eca093c7890ef22aa208ac11520b6448488d8f3121f504566ea8f4720fe490c8ac40e382e6455a025c62f0096232206cd211214244fc13e9200816754d4020c02100120a445ca402f816610cc0048041072e18b4354860b072a10dca9985650ab200241cb9519020200bc3ea800904f2038c06c876506e21bea059c041001202cc08a84e707d60cec19c969904ce27a42d8836712cd04561a680b38ab2009c2b28197016601041f58021020a1f343ea840507da045404f805b0a6e0b94a1c847705be1eec914899112fe0db40a3411584e2187c082802101ea04242ac811500b609c429b813b05ca3fbc2f389d327e104560108009024d02ce0138041020a02cc2ac84772d32045209dc709040a545c02a90fb0eee42da08ac2e7020e0024172896713a6584452881ef000102ce2ac8027020a11dc13c80d904ba002402080b3072e5a642b287d50f9a065c038934b072a18bc207956d1d7e135c29b897f12d61634287836d00fa0d3c2b840b380821f543e68027020a1a6c35184770166097415940b3804e041423b843d0ab212f4351869b0aca01043ea87cd077a065c0108109022a02cc07a80d9055a3f2c7988eae8167122c0594115827a266c5008a0f142e26a415188f7296d02ce08381010186030405d86130b7e143408a94a30a2204ea020c027032e04140c9820308fe0404083849105e202cc3ef84410f4a1e8c75f804108661a8c05d80c10186156423b90410b7e045419a40b38fde02ca08ac101020e017408283a50042060c37d82a903a6147476740b3820e0bc40cb84910202009c2b2847f032604140108009263e156408a896701560634022805d0246147411083a507e228e48818ecf000202cc1a542218202041c09181050012172423b895b000106361a98388822b0bc408282e5263e009c0049439022a48a43488477074a577421b835306460e5ca7383090e3e250c0864115a8720bc40828559020e0b9498f819709220404013856508fe080c0c98009031a0a1c1cb831f0642169c08a822106ee29c4456843703a23afc3dd411586460d54980811504a6446486781452326470452d907c864304141d2895b008a163c37d431f86960d4c4ad811485e3065c24880270aca11fc10181930042002498f838d071e0634a8c82772a6e204c4ad86fa84ef259caba9698831b0b940828021001210cc25e89050ab21eec589969912cd010675f839b0326041400495190c3a18b423b855908c60104008801b2bf228e429b41658202059437d4027863e12f405d83210faa064c06188250fe61fc44078659032e0084004802725b6259c2ac8ac1208e06344bb8905162506360108009031a316c71e8e39179e168c7d3418da54640ec45c82770999009e1908021063e04143ea80c32c12083408087f3097a0e6c06080bb104a1fdc3f78623032e002496d867712ce15645609047004e08840b2c1c912e9009e0c980c300421bec1db8165120a0bc47d094a3025a0634951802711722f1489d8bec831b38cc62b8e371796168c0c64321863e0c84311869b07be159417384190ff61e7c1eb800912cd106600488ba854b0b9c15243df8c0a00242b293148643224413c80d90012159445d4197832e170418fc00908390ace4929557128a48a20cbc1050566149400483210b8a00843ee83df2c12065c0c985c10b6e167408285590a524d2c1ca862f2cbe0c8c75f87bb063d0e56004839487bf065c2b2827901b200841ce8685071d0e7601083670719065e2e081050012065c1ce868b154e0aca1cec00906421f740c9839d11be259a1cec197020a0aca1b1c96709ce0e3a0cbc19706c614a423587dd032e04142b28559004200241c4c27120d20c8c093ccb5172632e40938cac86c71f742e0800909ce0e7451741978fba1704004834d09ce0e2434285590aca14a40cb836306a20e763178eab12cd0e2600494fb12cd0d360108f9c866b0104a514321850217041cb42eb827e0c82021c689008500be4f182e4801f00bc0078d2285d3172c98042b18042002439f429199b63354121820c84df272405742578ff21fc404f8290843f1fc41b1834084270aa40558361109d08464ed92d0835f06143ef86ac830b1a1c4a0416f862209f2040c62b289656f44ee8a72806f02040c2816f219a4c7c88b8213236606bc8aa829b0c7a120483d861b069a468401b86d50cc610e449682cd10ee413c16183de806f084c8d9848120f64c7c88b81af22aa186c1088439059a00da108c2132366120483d931f222e46bc0d79155053600cc02a8037059a4bd443d884109ee01fa01bc03705d1020698f9117042646cc0d79155053618f4240907b006e186c040416fa63e445c10991b3035e455414d863d0902) (q (ReplayFast.packedGroup 6 0xb5c16d8409000e073c110906505220ef4027826f05a10a46992804119be04749ec8cd8844353b417286ab2d3208849ec93f127a1088617286f90c5a53b40e7804d0502039c2048007044214dc1f185390a2a041c08d4221809a0b94b4c82b5039e0a0434596f711da0b5c16d8409000e00848348291077a08840274291a0d22a74b04906b074e25ec4158a990836197c3a3954d07d1073ea7686ab009a0a4c14886150a3a073c3864291852653b4026802105ca582434596f711da0b5c1509699056a14743868ebf153a2e3c26f8297053a113c14882c9277a4f1214ed069285e41aa14bc3e9291613ac56642938d560b9416d8293097a0e6a149c2e511da1a2cb7b94ed05ae419402086f90c5a1024026802100b60c4406c8c9b10164c92137c35304430d4413082f7078506de18a92da82f71a4c4aa856c809b50ec5df85c5036e039c0108bbf29f60934003868b02f61f34558804d030200bc2b682db148506de5df80e7004253ec126868b036e05ec55883ed009a411c137855105b625fa0bdc0e700422efca7d824d000e1a2c12f80c32d3202ac05f8aa70f4a2664098817b0d8208842b641b78b8a2efa003c1050d16097c0db96f729f61f1c3e78143000e076a0dbc2930c561be439987cf0f8e3aaca7d80210d16097c3e98059036e275432895dd0ad90a4e16d82e4850b0b9c34042838e72392a13ac3972562237c1cd40438c5a010c458422b8662173a113c62d095d084e672852119d63cbc66841fd9036208c71041af8b86217a0d4c62b0d4d049e01e81052d7500ce98f803280ab049c4e640338066233485a805521b901fe35583971eaa35ec0664055a0ae06bc87390f100663c0c02a90f500fe0a7c0fe80f50042084c23b955724524b4c1498367044e1aac0d483c92c8212b48794227894a12f4a1087bb0622157c7e94213806609d411541fd80660bba02ac033035e439c3108f0303fa42ec340805505321294b549500835f18b4024803321e239bc25f95b50d5600bc06596af0c1d06a678180712da20a4c41a90bf058625fc87240338426415c01986eb21ea0a7c98f90b480671bac87a821320ae43c436a931f216a00cc03f861b287242fc0d482270cc6249c496882f10ee413c44682c321ca06bc87484771602328c25f84c309d24c1a0d7c3110dd643d41099057263e42d403f86e700121ef4781865500e248a47e3856b035e24ea113c6eb21ea084c82b931f216a01fc37686e7001218d431d90e92aae48a411384bf0d3e12f40a781190f7506a698f90b521e239bc64890e7058643940da90f3095a06a4670863b097a260c874427d807a59b2109c00921ba084c9f54227850a002436a827d044e547c879905705061b1c14f90f1167212b4b57878521cd089e82b82d7217e098c87282c3052e43d414f822721d248a484f8c890a3e0d7c191429783fa4372141c0091eaa1b1c1418297148242d214bc283001209f482b807f050b1bac87a4283801209f482b82d7217e4c7c85a828321ca0b0c649829f21ba07f487a4283a63e42d416e82d7001209f482b80cd1e061edc37590f521e20a7c59c81af0d2109f610989de83fb0b9416f864b059a04f478181fc84eb39bc87384bd21da129498f90b529322bfc46190bb2872260c85f90e9014a000a115d0f1263e42d436e90f50c4e041482b829f2c7d084e109847321cd084e0828427029e437203fd0bb21e201fc873822b094a012410986d50c5a39bc44f86ab072e1aa4017860b1eaa297a109d0bb21e208ac03f90e700660a7431e861b00aa1cdc2f184e9124e20bc2218212845742ec878807f21ce012431684bf113e260487690bf119e084eb5690e880ff00cc14e863d0c36015403f828506aa084ca1090c3131a0c44a6690dc8427015414e863d00fe0a0c166861b095a43cca1d81b5217e439416187990afa21c427a944280ff015414f861b006621ec91c884104ea249c03f895909ea178a0d7c36521b906862d58712832b027c14b41638e6617b208ec7950b424dc208cd271114e54ea001d247105e015c2628003088501ae79389d300d62612046c119011a03342968529150e0bbc35089f5008a229417381a102c60c4428e81cf094a0264478931f023a53cc0d78195065a0ecc29d822b0dd607820d7c6a10a5a14a4375853b01b224742f9411d811a14b417789f516e615640a7811d0dd60aca08ec08d04f9046604680cd0a5a0bbc34f86a113ea011445282e70342058c5b9852f263e0ef409c8559029e0d2c97b82b300561b9433686e9114e0a52046c11d132a14b417782e703e607ac3de811d017a2a94051852903f2515c08c802b029e011451c815502be147498f96bb0d321a7c402808d0ada1e3c0d7408d82f602320d7c52d0d3e14bc015814f0f7a04b42ad877d075a04ec30086e710525c043de84c70e420c5c2f9413b8d3e0f9c25d411d808a032c16080ad0a521ef44e582e702a208a4a7a815f03e607e40f5852f263e04749f7847f2d5e1dbc9f0813b072e27bc6de8b4f275636da09dc5290a5e11fc10193ef045205540af869d104e02843ef84e5035e1c8409d801f05a60bec1b2865682774fbc294852f08fe057c41384e502aa14741ae855b07160ab48dd411d8582011406580ad0a521ef428e89cb087e0b9c0a8822929ea057c0fc852f263e3b8c35596d727c2) (ReplayFast.packedGroup 6 0x53c98f82472dca013a123d31f2d32051c4e9906b0fd1087e3fc80091eaa03342fa8eef157e0d540a0969909de0b84022885e84271bac07c86e706e9068e172946727c2044e28982fe81f300244e586e71052044a026c6e70dd620a4004804d139603e4089c83f07ae109401540f9801201347aa89cb0dce20a409f931f0dd6053c0cc80f90dc60d04186821f03460e8c228814105ca013e2c29677009d03e63738829027e00241bf82e5061e03e4123814081f304fc1bf830f0652053c77788810efa0b94089929b13a6013c15b82f10a25013e8358ce3166a339467080f919a101363738829027e1bac00487bd098212f4350869901f61a7c25d8955066201341bf82e502264b9402780c5017a00b417e81291591013e196837f027e22944d583f0809b002441486eb01f6053c34c87bd0d3e4fac4aa83310d424c7c1398b73114a4a0c371926d0ad20134027906b042509ce00487bd0d321a7c4aa83310dd620a437380fb029e04fc25d86a1097a130406280bd002e09cc1af82e50cae137c181836103e6096a181c54908b210fc016830325d909ce13980e5056a0802227d3e10cc91106059875685d70bac28f419f805e39ba058c0b1033d05960748164852741a4004800704e218bc14944399286030c1268009014601c40e3854b0e6910de23084d9062d10b60108f54883727c420d4361800211720a5c24d029602fc2a0812100590c6e1b083348633028c1c44037949e0c6c0198319006d0c6e18d89a2885315ec66e4425820a02a693d80a701520b9e17a83be836f0b9c0db42b385ce0aca211c2e72b05058e173816288430b9c547405585ce01520cfc2e7033d02be17380ae82ff0b9c0bf424f85ce093a20ec2e708f5106e173841a85730b9c15c42eb85ce0baa112c2e704490256173809488330b9c53d440b85ce2952204c2e7091d022e173808a880f0b9c56c440585ce2962201c2e712e5044e173811287eb0b9c45d422185ce08820bbc2e702ed0fc617385ec83ef0b9c0fb43eb85ce25aa1f3c2e711590f96173874482430b9c090416585ce05921f1c2e70c050f7e173868c87af0b9c38b43cf85ce2a121e4c2e70f350d6e173835a878f0b9c4bf43c585ce16921e1c2e7158d0ede17386be876b0b9c50543b385ce29b21d6c2e714610eae1738a74874f0b9c22f439585ce24da155c2e705550e4e1738a0487130b9c51b437b85ce27721bac2e712f50d7617388c081470b9c051435585ce247a1a8c2e70ae90d36173887286730b9c4af433585ce1bea005c2e700150cce17389b480030b9c000433185ce1222190c2e708810c7e17383c8835b0b9c0d642f385ce0bca16ac2e705a90aa617382a884db0b9c136431785ce49020c3c2e7030d050e1738142827f0b9c09f411b85ce046a04ec2e701390176173805c80b30b9c02c4315965231c453b8c68861306e4433430185ce28d20e7d041039d087617381eb029607cc000420f8366495c70440dd87ca083c06e821c85ff51bc67585ab19c10bee173831481371fe404d42f18e6a00249f0408185ce020211dc4bf04750ba600380cc85a712dcb5c42d182820fd20d4c31104e20c8a0ccc2e7033103fe07f81a8805300a468e8da707b230da160c4030d710ad61258384809b0134b158aca856718ac44a8422856352642188619224106ee0dd90b681c3208407042ad801200845cd42a1a4520b940d886912c0505660ac82e4853b519c1724199a4f604140cc4297966a13a46714293892a259a148c00712cd02862038763014109de1998baa84e710b44d6426f83260ba20cbc7d7032d0546173815080c70b9c031412385ce048a10fc801043d09860348fc6847753d4003c009000d08e602280c703e60b9c265405b85ce016a11bc301076908860228a38839f097449c41818d3e21420b2c24d14fd043615887e281ff18ac40140d1847a16b49629620816736dc2e784ed108901462db8ebe809b08dc11c823b1635012e00382ee804f00841c24007800e013417282db039e059407f802712fa012c010838f071a0144010960925fe0e6c67d80b28097009c3458aa701fe05940c0963f0fc24752013c0ff02ca073c17282d705b61024003802104be1a8c01381810ada09cc068895104420984025834b0219098617282d70042073c07f81810ada0884a9d80d1004e0b6c3af845912a2180412f84090d4609cc345817b02ca001c08987ef04de0054130930b08161ca43ad426f8182224a110c021039e03fc0c082e505ae0b6c12f86a30d1605ec1c68277071d034601082e501fe073c0c0856d000e013420480e70b821a8c4ea850b04be0344345817b0e1e0084b4c8107097e030417f84850a6d06060e78007005d009e0e780ff000e009a07fc165039e0b9416d8409009a001c01080f50d16097c412818104421a8c4d996090fca1bcc02c86490cde1e94b698505016703fc059422182ca01342b2963f13d906060e782e505b610244bd87a52d3105960b2969880a3014417b83eb147d009e013867c82cb0b9415a81cf0f4a041416b82db0812001c010868b04be4c7c11081810df62ac41d5816502120e341c7837b14de28fa0b2c623154e19dc0608164830304140e782e505ae001c010802f0cfa15b408481810719088618a897b0211073e08294ed009a0084172960905021aac34596f711da))) (q (ReplayFast.packedGroup 6 0x5084484883111d20c442ef876702de00cc17380370e32435400193f11d7e130c2b784f92d8216ca04cd31f012342a4213807f20a60244b208f43053e0a6486d90b70c96076c01287830351024685484a5094e12b486a90d90d1206d43fe8323220101fe04882af00fd0246a1c90bd1f1a42a4093830521ae435404880a50d06434c26288d92d56434203fcf8d037601fc86b409188da008413e407fa1b601fc85e96ab21a23e34854803b024a52644619247020a00f4b5d90d51b1e130c26290d308da19c485b94bf27b501feb5590d11f1a42a412f80070d16435c0928183219e50841888323062618ac860803d015650e4b4c80990b7e42dc0e282392c1e01fc0484183932606dc23a8182836f50e485b8f8d21525aac86890d7024a2a544c99421000e00ec86d807f27b61b5479e803708423b5a0c1ca9505ea5b2203fd0a921ae0494a4c88c3105e11b486987db00fd0496253807f824e435201ac46521a5009637590d1004a129435592b10fba435425590d8804b1bac12c803321a2188401a8431118e24bc03f80250532015485b87b30f9a4b6c0db8767030501fe86880350c4210c44618325217a1bac12c826328420c4401b81b500061aac154839700fe0f1ca0a8101020e0cd41b78124800712f486b90d5014a000c12d90d2864b1bac12c826321a250e485b82990c463aac252969928420c361cf8036860743441a390a902de1dfc3ba804d079d05be181816f1d2d0c0e3ec86e70dda05bc1d942598f06096403a802b1a5a21b217fc6ed016d0b9e13182e7064600dc18882ff060642f217fc2ff062a0c348694315986213143df88d0861b06d423c96ad04b50c0e1cf969885ff12a40da90d885fb20dc80a42e7864a416a16cc65500e20d3215ec04500ba052215dc4bd1e36256c19a4267a4e2118c3288266843f087c10141f183e202fc05c886106690ad61db817900f908fe008801b13d60d1207bc24d28ae064c03e40d5904e1e8c99f821f00b101ee4038b89056a0af463580d500122ca4603807b047e4fa442d86af276610f43b3831525f6034c07b40d5856a1d9c603862918de0af4635874d1546253c45f8c550e96035415d8b28857b156462f42bb80422e2215acc5f0aca31c2159d16123bd0a6e8a8829b232d08561068c08837336ec10a81b9186d0aa63f9880106422a9a153c01b13f9094640888a504a223cc15483a91536074a150c3290fcd0a2e40d8770813700243de83f3013651b213fc4f3050509ee010832f054d04568348114848f15341f5423984960b642988702846b1f1c3e7821f00b21f640c988dd05c9087e297823910020084315821f046a3aac3e387cf0e66091c139c967012a0b92123c7d9047204143eb85a70c56087c11a8eab10021f1c3e7873307ea4a9c1728967050e48a458384390ef508e610f82ee846b030c4ca421f8fb2064c3e787c70dfa138c04f862b0d2e14ac3a08a030d42002439980a9070e00aa10ec3850512259a109c7c70f9e10741fa420b8fa21f2402c40af849602bc15e41a181460a520acc97909e22b4204ac0950719042e03b86890012056424f810b07a20b9a0acc07708da0a7203bc009044e1a2403b8477029e00ac77181a1019a3afc9f881f51eaa3c6c0f784d911e616244e18330816f1b9c0ac829d02b202dc00487bd0d121f34202849f07a2006c1c481b0834710ec01541598d3a00243de8689078e25543e6827f080a1f74914840712ba13640ac8d85036105663ee87cd0d3a00243de8689078e255413f8405080e2574a568158834318acb75418d8fde209ca3640f98c8e002474640e5847a26247118b5b247e08d4487820b0965013e29d81a10272002402785af16de388c7258823285a034c06b936b1ca9013e09c953518a5013600487bd009a1bac02787250f8e0aca027c04d10521dd4190804f0c561ab40c680f909a24c7c25e84df0e7620a431580090f7a1dd419086ad09a212ec31a82b3094a1d9c36a85690a5e159404b802b05121fa4b3b84411442051407e80e50ed5063602687750dfe0cc2087c3db0bd503e63c3804c809f18ac25f87330d59013615d882900121b9c02784c1009a12ec04683b4809b03e400487bd009e1a6434f895506621b9c41486eb01f6053c35084bd009a195c17284df031a2dcc087418d8cae180498f80c5017a005c423818d043a09ec36b83cd00d506361c282b50ac60d8207cc8290dd6013c07d84bd009a191400486990f7a20a434f895506621a8426086e705ca0b740c684bb145254dc0d1821301f215a402d83b48427002405e82390769068e40883f6831b0b94a1c80090f7a1a6434f89550662053c98f92e705160634350942f05ca0b74a1c800909821b9c41487bd0346229457c83f08347031405e81f5005a046c29b418d81f20e140d3851f088103e60468540809f013498f86e70dd620a400487bd019a272c7aa80f9029e013c1eb82e505ba06342fa86011dde195455f865b27c21c8427e8440831b1bac07c80091396013c17282dd2872053c066804d263e0a542c1953706fe0544408851f115e0632027c6eb01f20664004814f1eaa013437388290426013c1bf82e5043e160c0d18541008a53d427741a380124c7c33982a10345013e375821301f20664004814f009a4c7c373882905ca087c2c1804f285e19cc4e9844e809f) (q (ReplayFast.packedGroup 6 0x79e09781e31a12037c608823d03ce24642ec41e7917e4f3c66e40d1999a04bc68480df182232740f380d119e9079e6668c9d025e342450b8cdd19d2079c33f8cfd09d6265a0f3c0df18220c24682412f80122cfc06f8c11193a1a8467a84f30b5a262466e40df825e34240048b3f085213cc67a80df025e34240048b3f085213b467e84f319ea33741248c9d2b3e22f41e589151a0a16841ff412f8daa0bbc097842882db0b6c15f87a100b104be0048d0909e2030c67a40df8d42342a012cc1119ba342c4fb957e803300943558bd101be079c00c855917bd00665d38bc9004a2f8c00c807b07b215945f2874d025e2e620a5c00f0a6d037e5e48025163a1f045f1401980321d0406f4019979215945f289bb01be0fbc273801901d2112c05c814a803300945f18bdd00322e6206fc16d176e2e9c5cc826517920b941e98207071e0e143ac8825174e2edc5e483d3004a081403d95350e66037c99f86d109be5abc1f2420784e24462102cba7176e2f241e9802517c6208420688bd116654d406f86d109be024423c87930f46081c5f0416d877a00945f18bc91042103445b8887176e2e9caf38b98804b2f445e4882300122c7495188bd122a57445ee8025001e1a7434b814f104e0b9425c846d039e00aa012cbc9207616744dd9485040a071c95982590dd62f445e4857b2076167495188bd122a002458e88232ba252145f3800f1bae22e44a488f9116a0ff42b2855917ca2f7c7f1874d2c621ed41458921176e18dc0af874d0a6e111c27d80250a7e150c002816d045e213212cceef12e10906375931f0a2508ee17896d30c4d061637386eb0662195c0c241999396066441a851284730e741e441ff8e82057c1f78540810f59c437c808683c3299c55a41db904a26cc02c40fb905203ea093d03b1c45003672c8e4d001a2d9a03bc4bd03b61bb405b8eef00120334093807703c25b14aa5881083c30a749f841db913e12f409392b103b611dc25e81db072e1aacab68ed327e206d426c84d7078e00bc7aa80cd03ea107c40885892d01076e25e86ab2a324fc414e93f1097a5b14aa584d710220f1cafc860883771a2435682ff0d51015637580548373189cb8093e082c720940b141b7aaae193c27040ab8c9202aa0cfc64b0dd611c4559419d83c2295a0cbc6ed0dce1bac6f18a69057d06368989107224e44a418a905c83071b9c2b5416f88ee1eec7a840478b8217140c1816f0fba1f2c3eb85b70a5203341748ebf035206e40c684e7008e0e6ca7382f1188e46ea0c6c529145e0c8c0dc4183801217149c3416f832e0bba0abc58505ae1a42092cde509e237aa090c02106922f42064d69b28a902ae235954a814f0c4401b941d2431029617d81430cf501b625086950b161c34934405196de2d6c6eb8b2680970a7417840498172218440840338f1a20aa007c52500920324a7a8033001e14b405381b0801f39bc019800f25de14ac29685670aca204a019c00f024a012404c8e6f006602e417282cd027a21844f440338092049404c822929ea003c737819d0ab2100c1b281b0801f14ac028804929ea02ac737852b00664bbc09281f9001e52ec0ff809903aa14642b3855923a6100c0ab95eb0fe900ce295800f25de542449a80332a1a05ba019d2ef15b5003e019800f08e6277a007c52b25de012c296832306a6012429280a7006653d40928e6f001e10d42cc806d1eaa06c41b686ed0dce0c8416a86ad139609ba036c04929ea3d54183870b061500ce02592ef2d5a0024055854b0a5614b4019404ba5de5424b56804b00da048408280ab014904860248125013208a4a7a81b080db012c1778049024a0264036825d009614ac11481f503f24bbcb56807d015604842a5834f006e1c7a052d0690c66152c67d404b8a3214ac0248125013208a40fc92ef2d5a0024a7a804b0196137417885670ab210d44e4815700121ef411480a503620dac471818d157e01620abc229069e0dac0d84125819a03262958050801f012429296ad2a1239bc1d280a7032610d428c80ab0a3e19740078a61019a03d40048156801f014429296ad2a1239bc1d280c9015614640c984350092029c32e85670aca1564968851f009253d44578a13001e05bc09283fb078205120b7c9430eb50326737856525ad029e08080a70191054e18882eb064502ae29280aa824b2ce4b80863281575ab4092851927e620143fd80ab02a5049602496472bf24ea428c843e81575b4c02540a584520dc40d84099876e07d425840918e360e3a041c33d25e501fe2b585830719014e40594c880a300240cf86aa80970124169403b897e1aac0cf8638806b0e8c13440038006435a019c32306a61c7a001c00321a2119c012c00321a2227c86a8049047642f403f90531cde436c01283150069009600190d1113e4354254852521b1000e98f80330daa000c25284a7095a1aac86a805121b1000e019802521b642a4048807f20a60a7c30c8427293250844618311247200ec85e82c3219e06d402580f52a02020c1818053048200dc0018cd280974e24019403b80fe414ca1d9439059a414485b4025a55242a403f905300661b542138091004a433c161804b217900ce03f8427006642f4a1c802b009500ce213931f215200ec04c82c3219e01fc0da905321b2009425690db05620a7c46188c7118a) (ReplayFast.packedGroup 6 0x209405c816d056a0b940be828712ce59641274075808602bc172803d049a008400484a50b3a03dc018945700ea01fc143829080ff0e1427e838c80eb167401e804301ee006c057821f00120b9425280b1047e055c0078cfb093a471425591ce807b010c057859d018e0b9417786c7094a02c47aa807507de124c01e87cd012100f60fa803d0d8e209c252800f076a058c01582dd10220f1c2c489b880eb02347aa82e505de1b1c10f8141104e4c7c03a80c905aa02c475f821910be06c403f83850c862ce411a81a90eb501fe36382cd027a0ddc144807e81930b9417786c7104e087c02c879f028207fc0af9669061e217c1af81b0818f010c05782e505de1b1c41384a50b3a0554125842d083e031c0ff879d027e0c3c0e1927b0a05031e02180af0b3a09c42b384a5085a0b9417786c70496055420f882705aa26dc6578235219102c6ac9807705ca48b405882ef0d8e0352058c1c70a3a242a057c5ab149200244eb40438b5a02bc0218009094a0332021cb81094a303c27880b1180a28746028c0f0486273c0b58215020a0e5c02182750a0211dc3f589228163303c2788b8104862c8460293ab1dfa30245fe8559181605ac51d87eb019102be2d68567180902a6236802a8147003c23b40998be602cc1328646812702340af81f903f607ac06180f706a205f4013408f85ba028c1a64075904e0b42032c3df0205018e00882a68087002402140619002089201fc607081100f608283aa800b01840828005034a00fc031808e80730bdc1b9400580c2159c058803900c211b446680051f1a0b9425c86e7020a064403a83bf023e019401e84ee80cb1a2c15f856503d200940328cb3165e32b440e815b0b7501961868322807301842b3830500c204142b3846d119a00147c6847508e6187c0c8842500062e2c34c869f007210bc46188991f1a047c1df82e50dce1ef4416800305661bb437382bf032e0e440f48a03063a0d04049406185ca233400486e7012e06ac032806081270a6c885406186d2024c01e93a5045a223c277405f855639fc3358779078d00164668005001202a2002c0090f7a1bac058862b0a561c4403a86a10d320b1c03080970dda1b9c236826d027612ec4aa8a030d260cfc293851b0a5e0c4425d863500121ef409d8747029e1a8425286d50686134425c8003015e2e2cb2e9657007210ac4658853000a017c07e881b1d86026202fc0390856230c4178417239a457c7e491d900be11142218255022214f406d878b03b20bf2002c10d000a3b0c0ea8726815f0094516881b1d86026408640618ace062400483690126066c058801100c21a6400480c7015e06c205bc1bd0ac61172058c3050ace019204cd25d14963782045c69d0162365c0b086890d3a02c425087a31b2e411c04c802b0a4a022a058c009002602c40d1409983a20bd407995a903760ee2045c009003101b6036801501164f64172408b801200544c585af00e7030c787406d8b3a00543a086a100e6139c2fe89330ba601b43b38e8d01863c3c95183d9117a218c010856d2ac213fc767820f096e55e40ef408980420e32039c7a30f7a52f4347859b0d462402036c4e70bfa07941998e52802b0054004859d0112022c03680730b5a5934723812105e2038445c88f90132139c3a096d3087a02dc096814b09f614249e48e42816f02241788015011616740368121001201cc2d6964d0132139c1cd84992da61d0472380e1117221640ac84011c86142422a800f129614da04cc0091c8e038445e8863117221646da81712a49022e0368015001201cc43c82e280db0bc400a806d2da6167404481c70ff629740048159084601f40be93f309f6507c092808b1c8626fc47e88bf25465932045c0150b3a0bc404481c700da5b4c3fd8a5d01d20264004815928ce125ca23842300fa05f400893f30d9a0084278887909ce285401893ef252636f4a0e923d004e00da036c08905e200540e38423049a000403687a3245a29742a9860500f901b62ce82f101120054074809900121744045887900d9026643e87fb27cd01b60048e47049a071c000843d05e2108c24c849709ae059403e8f271c8629740bc8793024a01b4a0787511b0e23ec160408b95ca16ac568407b84da5b3200ac08905e21674313801500331e8c3628c410032125c41380590f7a2854328859709c1006641380b70fbd005617886270f7a02242e885d30b3a02642798e4b0b5e01ec0688e43002a012c21e8e19082622e442c88f9281e379400c837d07021cc200cc0192d4a4fa200ac2f10f7a189c06881c70d8a003c0768eef2cde037ca3384e1043603c400a896f011600aa076c6c5029a05740768a532dae037c22b8499154902665b185ab16dd0056114885f002a026206fc9531e4e00aa068c1c70d8a1dcc284941f0b2a1fe424c96d9154a114c3d3862b2d5a270a050c2012d5e5af2044c08901a209fc00489e08113037c72285d10b4601ec044862719c20bc43628b6315a2003c70c812f0436092c2708019031e5a34096816902d63794721854901425b8c50a8132825f209c362869d0d2e0ae417281cf0b09022617880e9049a3afc43e84df09ba1934aa581310111037e27984f10b3e2da40048e5a81a321e4141402581be009464e80d1025e342406f8c11047a079c2ce85ad02ea33d49e9820d19f9)))) (q (q (ReplayFast.packedGroup 6 0x57e402740278012014c06180bf0d5617ec080804907de009a029c1b5003a39bc00487f310020f3c52880530392074417282df07ba009c04484e706760a04380853680a729443fd800700422a341dd84e706360e12028c2e5059a04f40ed8272809f259c1eb827280972744004963e8017012c350800b00420332025c04f0096088c00580211d7e01449b580cc809f012c11196d7009e0146375804b03a200843f4800b01ba0fdc0d3804b263e41ac3388e6f00a1013e010800b0096088cb6b804f0a7640ec2f540518dce1bb41118217263e01441c1878707f2054c39640518042088c37384e10dd6013c2f582f101f204e437682e5263e07f45b6840d1172252481d859d0a760ed40e8855d03020fdcb4c800d13ca29141cc404b8dd64c7c0058021009604e4172804f035a2a5416e80f320d617ac57c853b27fe01445328126809f04e4027955f01ca360c629404b948e002e375824b0016014c03180671dde012c98f82e502260b7429881a080cf4c7c01082e50dce1baca3382f100ce1e742ce831f033251ba033c6eb0dce0b9434b869d00421ef40348067030a25541c3406985ba06b2031c05300164c7c0d38021038207140e3857f0372018c41382350dce01a4942866480d30fbc1be854107860c3a031c02100a6002c0e3857f0372071411196d70d9626f4567953480a7002c98f81a700421ef435080630446070c0e081c5038e03144b0878100d20fcc0a3805300ea1e1c0e640758a3e1bb4373813f0bc101a6737931f038e1a641be81c50d42170c0f7828d0e5e12ec3d886530661018e010824b0f7a018c45088f280c71b9c37682e5034e2a5416e8063027e0a9406286d680c7002c17282dd00c6069c0d783bd01de03ac06980210d42519c37586e7263e1ef40c084bb0d8602dc3a380830b86031423484bd005a13ec0fe87e90396090483285eb16da191c4428415117222dc47c8949110e26fc14582cb16ae0a7c3e140638dd61b9c376869f0d3200843de869302ee1b0a005c24b034e00843de800b0d421a6434f82e50dda1b9c031800102fe01a41148a952de606bc075806b0a92031401686d702560e8c1f9406984960c5c00b836080c7088c0e1818b018a0b6200bc4bd2dad002e17286ed0dce002c34e8697039e062c031824b00020e9c1c987cb0ed1002e1258ee31dde01a422d800b0a9a005a034c24b09be1a2490d8001086d018e07981ac80a7581c5754043851e01a40db4041965e13cc658403f85de336c01f937f275a4c94a9a88b9117a2164431803f181e0ab402095251971010601f8c0f0b46340c00e806c807f40ec01180c319e500e62fb86070d12227201bc01d029d00be4a181170d9d0076020801d0122041400384330ab211dc25e80c3018202ec017803f07ee00dc0a4816f02f2135201bc041018600bc01f83f907ee0024193801d006e241401c40378122041400e81090082030c017803f07f20c4426084bd07ee4f442b28009105610cc2ac84a5006e0204515866707d2304c1848d06807f0104048802f018612f421981050ab2007407a803f008605bc0848053010d010e01f8009005e0c9c02080bb018213040488105086611dc00e890500ea20041bc837700c60524382804280eb0104004802f020a59c425e8091086611dc2ac80070736298c172403f808202442b28009005e20ac19382810176030c25e84c1020a10cc23b8559003a001c31583e30a364e7435395bd11620cac2c9803f2696151c13586bb015d00be0488105008210cc23b8565001200bc1f187cf0fb201d43958193100229bc1234087a36a41f407193ed2a2d01060208009010e024408284770c561aaca8c83970bf60f2424d823511621534afc8462810f14ac020408181ea0452020c009005e1aaa00ec01d005e0102037c0210012204c1b1404180121aac06180090d56041400e931f0182024421984770c3e15642b28327000e12f405d840f05ca008400480f501ce137c170838f071a2c0cb0488010622293411b80dd20d60b140f1804128ea4ab49df401d803a1f640c987c70f9e1e1c037809f15a6002411c406f8f0e00743ec87d70f8e1f3c0038021001201bc018827280df1e1c3ec819304f618ac010869b0e820e2c4828aac803b18ac04881050012029c0c98081065e1a9cb3886ab0502021c34480c311622c1c2ac85270a3602ec23196cf003a01bc057c1d3066902060048080814f002419e80808123024401780910f9e1f1c0a18009257d024631180092ce205cca2582fb262901fe324933a80eb1f3c39e872b0fb21f1c0c982f8808704a4a51403d800a11da01bd671050218bc3b2832a804716742528043015e02c4172803d049a039c03a83ed07de560403f80910832008c05c80a704e204dc01b40a7859a04f446e820a8047024417280e7049a0084053801b0046070c4c788f2814f20043fc87f10122002405383890521029e1f78011247a00741f682e501ce09340488419004212940638733014d031e1f78011247a0fb417280e7049a10640108009018e58fc33e87e113721dac0f68186818f20043fc87f107da039c126855908360b840f7831881230fbc1f682e501ce0934048875d07ce031c1438252818f0b94166813d0569024617282cd027a08fc15a407f87de0fb417280e7049a008400482cd027a12941c2838f0eb2) (q (ReplayFast.packedGroup 6 0x4c01589250ce1000600280010d8a002400586ed009e195479392292a96046434f81511e4e195400586ed24520464317869f24e204fc2a6833100121ef44c1807b0086089c344803d2da20ebc01a909f06460124020404f801600ac00784b5089900f600586230dd2029403f868706b60784914801300550006376800b08ca00ac02180171dc6112436280090f7a113413092292da21a2401e807b0d5a18bc0278311064616a490c80011e660db42bf83e5072a2ae2027c01700861a24356862f007a002c232802b2da248a42358041028a01241a582f7213e000406e404980161a24356862f028a051c79992b48083010c34486ad0c5e48a4004800b1e36427c0eb80412375010e00487bd00161a7441386972d5a010c3628005005601c4820830080875ab40058043008b001401540438d3a27ec8208330807f043c323403d8216005e21986eb007a002c05484330dd600f437686e70d3e002c32a807124520984453801704cd00de350800e80670bc401b8033007e00243508882807f0bc40f2898b001626cc950403785e2013403994bc806715a401987870e7614bc059804d17a604d4001403380661b546eb893280670bc42d784c9001603ea018d467008500be0058623005d00b600a93248003498404682e501ce0b3409e81f303d6011402e800111e600b403e81230156153c05e80ad036201ac00787ba804f006c00586cf033e250a00fc41511722524104401b8016471200cc4771669004e25f800e80231e0c37580551a1a084a006cc9119c2334459a8ceb19c60a5c4fc400b803e004c005931f004e00340028512801b00c41de800d001650e400d86a100324c7c009801105ca00cc9228b0b159e59d402684bd1eea0e344c1818080670644831907705861b2a018c00b0dda00643738033004e064498f8013010a0b9416e801900220134128836507190036006801b8036003c01b401b80161bb400c86e7004e4c7c00981910a2600cc00d8031009a15b2019c05906ea025412b401b8016009c98f80130322144c00c80110f7a5ab491486550ce2060c00d40318016009c98f80130322144c00c803106ca572a018c00b0ff20b94013931f0026064428986e700321bb42ab82f30062156c0058687004e4c7c00981910a26006400887bd071e0e34ab0851d0a360a240c1909f0cc21ec2018c2dd263e00443de88f30ab6147428d838d10260a240c18233157d009e013931f0daa004c0058031000a00cc01f8023107500fe18890a1227e4844446861b10e220c401f96ad01b100fe9089527241100ce005800d15d900c60268019071d009e3738529009a009c2928036804f004400c80970016167498f8013004e144ca374027836a1bb401383670642006498f80110f7a0e3c40982e5078618ac2e34027871a00662b3801880271bac3c78285001a19f2005c00b006e003c005800d886600da005c013097a113400f819100161b9c37680130d3e1a8443284a5263e00443238883004e09e44c1943900620b94006828706fe0d5c0c0400d910617ac20888b911460e342f794a10ab60032018c9830c8e02cc04c83e1031a0b941f9838508160a2404d40278022004c00f86a1110617cc0c886e70dda219498f802716da00c4059809907661c643d640318022009c009801f0d42220c32381910016219498f85f30bd60f6c83582a10ad9009e026801f80220bba009c2f10022189c00780130032006c37686c505ca11344e9858528ce4bfc3d780612535006e3768eef1dc61b1498f80110f7a1914a9b82610d125b3427086ad00e23c9caab88350ab60e3c04a8065075a23cc0af881313861984975401980224fac00540138022189c17886c5104e1a7434b87bd27d6002c0bd8355078e006400d80132dba5b5c111821b0142059a00dc62705e21b14b5780ca80230044004803100360c7ca76401b8012001c01880210fe21fe41ba82728023007401080310012001c4b38011071a006c3388365004e064c98f839b0d1203fc15d881280370024003801d0062259c0108011071a4c7c013801f0ada40fc409401180620dd40048031000e259c01f837f0066013c14a80110036033c00e8027006600fc3fc81930fde013c19c86a302720024003801d0062259c01f837f24525b4c3fc802703261fbc02783390d46129401081bf263e00cc02484a30ab618b41cc812d2a6e0c440ce81dd0a420cd404281b31e1e34a45e9404f8012001c0188049263e009c01f837f0ab60b940c9951925ca12fc1cc80bb129501261f1837a807f0024003803105ca009c0c98021071e08741e2803f004e007498f8009000e00c44b38021070a0d7c28f82e5043a0e3c0c983750d0e0d7431689b10736110201fc02100b600ce061824d003a0b940738009000e00c44b395192a6e23cc0e381c10d5608d4013931f1cde024c0fb816300dd00c601381930042002401980c30d5600c427381f1070900ce98f8027003a39fc17282df004206fc019906b2cce002428989331e1e0f6407c4033acce1ac4004803f003a334460293972149009e0138007001200cc06180b9049a02fc0f7951905ca023c4b34033836a00747378027000e0024024967105022be41fc83f7067a0cec083802100120b9408089672a6e14dc19a811b0a2a0ea42ad8033012901260138021000e00243ea87cd00a2) (ReplayFast.packedGroup 4 0x2f641218823244222f443188b910b2549200fc56510d5006e006800901f23c3c00d83d91265006e0068005001205149cb4019801a001405182f0802f0034004822a801b002c00e8005001a324498f8016801b001c8c18005210a03d498f911d002e0b0c00691bb003601dc0da862123a6008caa9950122b6015c4c191ca802f0074004802f1285004e005820308fe064c412809d0f22192c4b3400d803a39ba000c2ef000a1bac00680170002028a006c009011a002400c86a1001a000425e9701006a01345b686eb002617ac3f484151172228c002931f00161bb451084c1005609e401286c700060ed40c085ef003e53041188358804b191c441803503fa17ac01282452cfe22dc44382c909da04747278d8927a20a8c308402596ca0b3c5a640198002003417880191dde1b14270800f04c2002c0224019801a000417886c5001206e410887bd0072002c34e88270f46006402c808b02f50066000946700121ef401c86c50d3a1e8c35e8194801b0034000829c801b00140068019002e003a00cc00d25de109c0048037004e009459a400d8dd6002c006931f1285003600084770012006400686a1004b338c06b8ceb056e334440b942c801b338c06b80090f7a002c6708023001a334403c8025103a175201ac03f1105000600280010016))) (q (q (ReplayFast.packedGroup 3 0x2d41d082bd1612074c13b82ec801f00140018a21001e599cb69400f804215b429c8009002a001400684f11ca6197c84491cd22425264461882f29d6190431f86da800700842b680090a5a14642958003001e0cdc01880170076006a007c00f096a260a011c6c90d9a19a200ac2ef1c3e005401196631aba20349924023801a005472d80c305e2152c05f80b91aba008c0e081c50292382c2c2945b1b15008e0068979018602e400a82f10a9608840128023121500962ce84c8802b5aa400a8b6a80470ef4016800c802b003470f80230992005403680c31b7a0f5463240239c3e0034992802d00da030c6de8c650042) (ReplayFast.packedGroup 2 0x52007c003049a001406180bf01720b64051800e802b030c00c400f801a002406180192cce08ea001c0050212097400e8003001a007c01980232da5000e00180050525000e98f801d000a00842b68003001e48a44c196f30a9a00540a28c47027257ec014401580420ec41bb8a9308fa00841d88335042e)) (q (ReplayFast.packedGroup 1 0x19f2001c0050012000c006801d2c7e4e5c0078cd105ca4c949ec84ce801f000c9ac800580060034061801d0095000e00281090006003c07480e72aae) (ReplayFast.packedGroup 0 0x800b0006002400e866b008e0044004801d000e017c33586230026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40896 : (runProg 6 (evenMask 217) (s40896,get4 s40896 0) p40896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h28 h36 h48 h70 h84 h86 h88 h96 h104 h106 h108 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s40896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3257 127),Z6554,(R u1 Z3 1)⟩,⟨Z720,(R Z4206 u84 84),(R Z7750 u104 104),Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5061 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),(R Z5660 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3521,(R Z6820 u28 28),(R Z165 u36 36)⟩,⟨Z939,Z4410,Z939,Z939⟩,⟨Z1885,Z5190,Z1885,Z1885⟩,⟨Z2700,Z5856,Z2700,Z2700⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3735,(R Z7181 u104 104),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1271,Z4648,Z1271,Z1271⟩,⟨(R Z2104 u42 42),(R Z5302 u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2946 113),Z6160,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3986 u86 86),(R Z7426 u28 28),(R u79 Z557 79)⟩,⟨Z1430,(R Z4904 u84 84),Z1430,Z1430⟩,⟨(R Z2319 u47 47),Z5422,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3110,Z6334,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3273 63),Z6608,(R u65 Z27 65)⟩,⟨(R u79 Z747 79),(R Z4258 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5079 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R (R Z5715 u36 36) u96 96),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3572,(R Z6865 u104 104),(R u1 Z211 1)⟩,⟨Z1023,(R Z4472 u96 96),Z1023,Z1023⟩,⟨Z1922,(R Z5208 u84 84),Z1922,Z1922⟩,⟨(R u118 Z2793 118),Z5964,(R u118 Z2793 118),(R u118 Z2793 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3771,(R Z7235 u28 28),(R u65 Z446 65)⟩,⟨Z1306,(R Z4751 u84 84),Z1306,Z1306⟩,⟨(R u106 Z2171 106),(R Z5332 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2990 u42 42),Z6200,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u108 Z604 108),Z4044,Z7587,(R u108 Z604 108)⟩,⟨Z1479,(R Z4940 u86 86),Z1479,Z1479⟩,⟨(R u48 Z2351 48),Z5527,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3152 127),Z6434,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3357,Z6664,(R u65 Z64 65)⟩,⟨(R u15 Z764 15),(R Z4302 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1786 u36 36),Z5113,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2608 49),(R Z5753 u36 36),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u70 Z286 70),Z3620,(R Z7095 u28 28),(R u70 Z286 70)⟩,⟨Z1075,(R Z4534 u96 96),Z1075,Z1075⟩,⟨(R u118 (R u70 Z1970 70) 118),(R Z5238 u84 84),(R u118 (R u70 Z1970 70) 118),(R u118 (R u70 Z1970 70) 118)⟩,⟨(R u127 Z2834 127),Z6000,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3848,(R Z7275 u104 104),(R Z484 u42 42)⟩,⟨Z1329,(R Z4783 u84 84),Z1329,Z1329⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5360 u86 86),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u106 Z3010 106),Z6244,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4092,(R Z7642 u28 28),(R u79 Z645 79)⟩,⟨Z1502,Z4978,Z1502,Z1502⟩,⟨(R u106 Z2391 106),(R Z5550 u36 36),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3200,(R Z6470 u28 28),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,Z6756,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4350,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,(R Z5149 u36 36),Z1815,Z1815⟩,⟨(R Z2668 u36 36),(R Z5787 u36 36),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3680,Z7124,(R u15 Z320 15)⟩,⟨Z1181,(R Z4580 u36 36),Z1181,Z1181⟩,⟨(R Z2028 u104 104),(R (R Z5268 u36 36) u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2884 u24 24),Z6120,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u106 Z505 106),Z3881,(R Z7342 u28 28),(R u106 Z505 106)⟩,⟨Z1370,(R Z4858 u96 96),Z1370,Z1370⟩,⟨(R u108 Z2277 108),(R (R Z5381 u36 36) u86 86),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3062 127),Z6282,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4146 u96 96),Z7689,(R Z693 u6 6)⟩,⟨Z1518,Z5024,Z1518,Z1518⟩,⟨(R u49 Z2510 49),(R Z5602 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),Z6512,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3261 127),Z6566,(R u1 Z8 1)⟩,⟨(R u15 Z731 15),(R (R Z4216 u36 36) u84 84),(R Z7778 u104 104),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5065 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),(R Z5667 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z178,Z3530,(R Z6826 u28 28),Z178⟩,⟨Z961,Z4420,Z961,Z961⟩,⟨Z1892,(R (R Z5194 u84 84) u86 86),Z1892,Z1892⟩,⟨(R u118 (R u113 Z2732 113) 118),Z5868,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u88 Z396 88),Z3746,Z7199,(R u88 Z396 88)⟩,⟨Z1283,Z4692,Z1283,Z1283⟩,⟨(R u106 Z2110 106),(R Z5310 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2955 113),Z6172,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z576,Z4002,(R Z7437 u104 104),Z576⟩,⟨(R Z1443 u96 96),Z4912,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2331,(R Z5465 u36 36),Z2331,Z2331⟩,⟨(R u108 Z3114 108),(R Z6402 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3295 127),Z6628,(R u65 Z31 65)⟩,⟨(R u79 Z751 79),(R Z4266 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5085 u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2571 113),(R Z5720 u96 96),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3591,(R Z7041 u28 28),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1037,Z4494,Z1037,Z1037⟩,⟨Z1926,(R Z5222 u84 84),Z1926,Z1926⟩,⟨(R u118 (R Z2802 u86 86) 118),Z5972,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3794,Z7240,(R u65 Z452 65)⟩,⟨Z1315,Z4759,Z1315,Z1315⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5338 u86 86),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z2995,(R Z6208 u104 104),Z2995,Z2995⟩⟩,⟨⟨Z608,(R Z4054 u84 84),Z7611,Z608⟩,⟨Z1483,(R Z4944 u86 86),Z1483,Z1483⟩,⟨Z2358,(R Z5533 u96 96),Z2358,Z2358⟩,⟨(R u127 Z3163 127),Z6446,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3397,Z6700,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4312 u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1797,Z5129,Z1797,Z1797⟩,⟨(R u113 Z2623 113),(R Z5759 u36 36),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u70 Z295 70),Z3639,(R Z7100 u104 104),(R u70 Z295 70)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u54 54),(R Z4548 u96 96),(R (R (R Z1100 u6 6) u24 24) u54 54),(R (R (R Z1100 u6 6) u24 24) u54 54)⟩,⟨Z1983,(R Z5250 u84 84),Z1983,Z1983⟩,⟨(R u127 Z2846 127),Z6016,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3860,Z7291,(R u106 Z489 106)⟩,⟨Z1335,(R Z4790 u86 86),Z1335,Z1335⟩,⟨(R u108 Z2217 108),(R (R Z5365 u86 86) u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3019 63),Z6252,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4112,(R Z7649 u28 28),(R u79 Z656 79)⟩,⟨Z1506,(R Z5003 u96 96),Z1506,Z1506⟩,⟨(R Z2398 u112 112),Z5556,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3210,(R Z6481 u28 28),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R Z6767 u28 28),(R u65 Z126 65)⟩,⟨Z886,Z4362,Z886,Z886⟩,⟨Z1848,Z5157,Z1848,Z1848⟩,⟨(R Z2673 u36 36),Z5793,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u79 Z335 79),Z3690,Z7144,(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4592,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2034,(R (R Z5275 u36 36) u84 84),Z2034,Z2034⟩,⟨(R u118 Z2896 118),Z6128,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u15 Z518 15),Z3886,Z7350,(R u15 Z518 15)⟩,⟨Z1377,(R Z4863 u36 36),Z1377,Z1377⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5387 u86 86),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3073,Z6298,Z3073,Z3073⟩⟩,⟨⟨(R Z697 u6 6),Z4158,Z7702,(R Z697 u6 6)⟩,⟨Z1532,Z5030,Z1532,Z1532⟩,⟨(R u49 Z2515 49),(R Z5611 u36 36),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),Z6524,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3265 63),Z6578,(R u65 Z19 65)⟩,⟨(R u15 Z736 15),(R Z4231 u84 84),(R Z7827 u104 104),(R u15 Z736 15)⟩,⟨(R Z1630 u24 24),(R Z5071 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2539 113),Z5675,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z189,Z3538,Z6831,Z189⟩,⟨(R Z965 u84 84),Z4436,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1899,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1899,Z1899⟩,⟨(R u113 Z2743 113),Z5918,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3760,Z7218,(R u1 Z415 1)⟩,⟨Z1288,Z4708,Z1288,Z1288⟩,⟨(R u106 Z2119 106),(R (R Z5317 u36 36) u86 86),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2965,Z6184,Z2965,Z2965⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4012 u36 36),(R Z7470 u104 104),(R (R Z590 u28 28) u44 44)⟩,⟨Z1447,(R (R Z4921 u84 84) u86 86),Z1447,Z1447⟩,⟨Z2341,Z5476,Z2341,Z2341⟩,⟨Z3119,Z6410,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R Z6640 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z755 79),(R (R Z4272 u86 86) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1737 u42 42),Z5102,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2576 113),(R Z5726 u96 96),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3603,(R Z7046 u104 104),(R u65 Z233 65)⟩,⟨Z1048,Z4512,Z1048,Z1048⟩,⟨(R (R Z1948 u6 6) u54 54),(R Z5226 u84 84),(R (R Z1948 u6 6) u54 54),(R (R Z1948 u6 6) u54 54)⟩,⟨Z2806,(R Z5984 u28 28),Z2806,Z2806⟩⟩,⟨⟨Z462,Z3826,Z7245,Z462⟩,⟨Z1320,(R Z4772 u84 84),Z1320,Z1320⟩,⟨(R u106 Z2179 106),(R (R Z5342 u36 36) u86 86),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3002,Z6220,Z3002,Z3002⟩⟩,⟨⟨Z612,Z4064,Z7629,Z612⟩,⟨Z1493,Z4967,Z1493,Z1493⟩,⟨Z2368,(R Z5540 u96 96),Z2368,Z2368⟩,⟨Z3175,(R Z6454 u28 28),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3418,Z6735,(R u1 Z89 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4326 u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1801,Z5137,Z1801,Z1801⟩,⟨(R u113 Z2634 113),(R Z5765 u36 36),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3645,(R Z7108 u28 28),(R (R u70 Z299 70) u86 86)⟩,⟨Z1148,(R Z4554 u36 36),Z1148,Z1148⟩,⟨Z1996,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1996,Z1996⟩,⟨(R u127 Z2852 127),Z6028,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z496,Z3866,(R Z7320 u28 28),Z496⟩,⟨Z1339,Z4817,Z1339,Z1339⟩,⟨(R u108 Z2225 108),(R (R Z5371 u86 86) u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3037 63),Z6262,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4126 u86 86),(R (R Z7667 u28 28) u104 104),(R u79 Z660 79)⟩,⟨Z1510,(R Z5012 u36 36),Z1510,Z1510⟩,⟨(R u48 Z2468 48),Z5563,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3216,(R Z6492 u28 28),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R Z6772 u104 104),(R u65 Z130 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4374,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u108 Z1858 108),Z5163,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2684,Z5806,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z344 79),Z3704,(R Z7157 u104 104),(R u79 Z344 79)⟩,⟨Z1235,Z4620,Z1235,Z1235⟩,⟨(R u48 Z2044 48),(R Z5280 u84 84),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2920 49),Z6136,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3922,Z7359,(R u79 Z539 79)⟩,⟨Z1387,Z4868,Z1387,Z1387⟩,⟨Z2300,(R Z5395 u86 86),Z2300,Z2300⟩,⟨(R (R Z3096 u28 28) u44 44),Z6306,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u70 Z706 70),Z4172,(R Z7714 u104 104),(R u70 Z706 70)⟩,⟨(R (R Z1547 u86 86) u96 96),Z5042,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2521 49),Z5619,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3249 127),Z6536,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3269 63),Z6590,(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R Z4248 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5075 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z5708 u36 36) u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3553,Z6838,(R Z193 u84 84)⟩,⟨Z973,Z4452,Z973,Z973⟩,⟨Z1912,(R (R Z5203 u84 84) u86 86),Z1912,Z1912⟩,⟨(R u118 Z2782 118),Z5950,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R Z7227 u28 28),(R u65 Z434 65)⟩,⟨Z1296,Z4733,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5328 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z2978,Z6192,Z2978,Z2978⟩⟩,⟨⟨Z599,Z4028,(R Z7577 u28 28),Z599⟩,⟨Z1464,(R Z4928 u84 84),Z1464,Z1464⟩,⟨Z2345,(R Z5521 u96 96),Z2345,Z2345⟩,⟨(R u63 Z3136 63),(R Z6422 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R Z6652 u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z760 15),(R Z4282 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z1755 106),Z5106,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2596 49),(R Z5744 u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u70 Z275 70),Z3616,Z7057,(R u70 Z275 70)⟩,⟨(R Z1070 u86 86),(R Z4520 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u118 Z1958 118),(R Z5232 u84 84),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u63 Z2815 63),Z5992,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z480,Z3831,Z7256,Z480⟩,⟨Z1325,(R Z4776 u84 84),Z1325,Z1325⟩,⟨Z2189,(R (R Z5352 u86 86) u96 96),Z2189,Z2189⟩,⟨Z3006,Z6232,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z622 15),(R Z4084 u36 36),(R Z7635 u28 28),(R u15 Z622 15)⟩,⟨Z1497,Z4971,Z1497,Z1497⟩,⟨(R u106 Z2381 106),(R Z5545 u36 36),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3189,(R Z6462 u28 28),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3434,Z6751,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4334,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1811,(R Z5143 u96 96),Z1811,Z1811⟩,⟨Z2647,(R Z5778 u36 36),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z314 15),Z3661,(R Z7114 u28 28),(R u15 Z314 15)⟩,⟨(R u88 Z1158 88),(R Z4560 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2016,(R (R Z5263 u84 84) u96 96),Z2016,Z2016⟩,⟨Z2876,Z6108,Z2876,Z2876⟩⟩,⟨⟨(R u106 Z501 106),Z3875,(R Z7333 u28 28),(R u106 Z501 106)⟩,⟨(R Z1363 u28 28),(R Z4839 u36 36),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z5376 u36 36) u86 86),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3051 127),Z6270,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z678,Z4136,(R Z7675 u28 28),Z678⟩,⟨Z1514,(R Z5018 u36 36),Z1514,Z1514⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z5579,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u118 Z3221 118),Z6500,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨Z155,Z3498,Z6807,Z155⟩,⟨Z917,Z4388,Z917,Z917⟩,⟨Z1871,Z5178,Z1871,Z1871⟩,⟨(R Z2696 u84 84),Z5814,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3719,Z7175,(R (R Z377 u6 6) u24 24)⟩,⟨Z1264,Z4632,Z1264,Z1264⟩,⟨(R Z2053 u36 36),(R Z5287 u84 84),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u49 Z2930 49),Z6148,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3976,Z7392,(R u79 Z550 79)⟩,⟨Z1392,Z4875,Z1392,Z1392⟩,⟨Z2314,(R Z5417 u86 86),Z2314,Z2314⟩,⟨(R u108 Z3105 108),Z6316,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u70 Z714 70),Z4186,Z7729,(R u70 Z714 70)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5056,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2527 113),Z5650,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),(R Z6542 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3258 127),Z6556,(R u1 Z4 1)⟩,⟨(R u15 Z726 15),(R (R Z4210 u84 84) u96 96),(R Z7751 u104 104),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5062 u84 84) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5662 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3525,(R Z6821 u28 28),(R Z167 u36 36)⟩,⟨Z940,Z4412,Z940,Z940⟩,⟨Z1886,Z5191,Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z5860,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3737,Z7184,(R u88 Z385 88)⟩,⟨Z1273,Z4676,Z1273,Z1273⟩,⟨(R Z2105 u42 42),(R Z5304 u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2947 113),Z6166,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z562,Z3990,(R (R Z7427 u28 28) u104 104),Z562⟩,⟨Z1436,(R Z4905 u86 86),Z1436,Z1436⟩,⟨Z2326,Z5429,Z2326,Z2326⟩,⟨(R u108 Z3111 108),Z6336,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 (R u48 Z3274 48) 63),Z6616,(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R Z4259 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5080 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z5716 u36 36) u96 96),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u1 Z212 1),Z3575,(R Z6866 u104 104),(R u1 Z212 1)⟩,⟨Z1025,(R Z4476 u36 36),Z1025,Z1025⟩,⟨Z1923,(R (R Z5211 u84 84) u96 96),Z1923,Z1923⟩,⟨(R u118 Z2796 118),Z5966,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3773,(R Z7237 u28 28),(R u65 Z447 65)⟩,⟨Z1307,(R Z4752 u86 86),Z1307,Z1307⟩,⟨(R u106 Z2172 106),(R Z5334 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2991 u42 42),Z6202,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z605,Z4046,Z7589,Z605⟩,⟨Z1480,(R (R Z4941 u86 86) u96 96),Z1480,Z1480⟩,⟨(R u48 Z2352 48),Z5530,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3153 127),Z6436,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,Z6672,(R u65 Z65 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4306 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1788 u36 36),Z5114,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2610 49),(R Z5755 u36 36),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u70 Z288 70),Z3632,Z7096,(R u70 Z288 70)⟩,⟨Z1081,(R Z4536 u96 96),Z1081,Z1081⟩,⟨Z1977,(R (R Z5247 u84 84) u96 96),Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R Z6002 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3849,(R Z7277 u104 104),(R Z485 u42 42)⟩,⟨Z1330,(R Z4785 u86 86),Z1330,Z1330⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5362 u86 86),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u106 Z3011 106),(R Z6246 u28 28),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z646 79),Z4098,(R Z7644 u28 28),(R u79 Z646 79)⟩,⟨Z1503,(R Z4981 u36 36),Z1503,Z1503⟩,⟨(R u106 Z2392 106),Z5551,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R Z3201 u54 54),(R Z6472 u28 28),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,(R Z6757 u104 104),(R u65 Z116 65)⟩,⟨Z864,Z4352,Z864,Z864⟩,⟨Z1817,(R Z5152 u36 36),Z1817,Z1817⟩,⟨(R Z2670 u36 36),(R Z5788 u36 36),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z328 79),Z3682,Z7125,(R u79 Z328 79)⟩,⟨(R u88 Z1218 88),(R Z4584 u36 36),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2029,(R (R Z5269 u36 36) u84 84),Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z6122 u28 28),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z506,Z3882,Z7343,Z506⟩,⟨Z1371,(R Z4859 u36 36),Z1371,Z1371⟩,⟨(R u108 Z2278 108),(R Z5382 u86 86),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3063 127),Z6284,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,(R Z4148 u96 96),(R Z7690 u104 104),Z694⟩,⟨Z1519,Z5026,Z1519,Z1519⟩,⟨(R u49 Z2511 49),(R Z5607 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),Z6518,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3262 127),Z6568,(R u1 Z9 1)⟩,⟨(R u15 Z732 15),(R Z4218 u84 84),(R Z7799 u104 104),(R u15 Z732 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5067 u84 84),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2536 113),(R Z5669 u36 36),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z180,Z3531,(R Z6828 u28 28),Z180⟩,⟨Z962,(R Z4426 u96 96),Z962,Z962⟩,⟨Z1893,(R (R Z5195 u84 84) u86 86),Z1893,Z1893⟩,⟨(R u118 (R u113 Z2733 113) 118),Z5886,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z406,Z3756,(R Z7215 u28 28),Z406⟩,⟨Z1285,Z4698,Z1285,Z1285⟩,⟨(R u106 Z2112 106),(R Z5312 u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2956 113),Z6174,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4006 u96 96),Z7440,(R Z587 u44 44)⟩,⟨(R Z1444 u84 84),Z4916,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2338,(R Z5470 u36 36),Z2338,Z2338⟩,⟨Z3115,(R Z6404 u28 28),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3316 u96 96) u112 112),(R Z6630 u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z752 79),(R (R Z4269 u86 86) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5086 u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z5722 u96 96),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3594,Z7042,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1039,Z4496,Z1039,Z1039⟩,⟨Z1929,(R Z5223 u84 84),Z1929,Z1929⟩,⟨(R u118 (R Z2803 u86 86) 118),Z5978,(R u118 (R Z2803 u86 86) 118),(R u118 (R Z2803 u86 86) 118)⟩⟩,⟨⟨Z455,Z3799,(R Z7241 u104 104),Z455⟩,⟨Z1316,Z4767,Z1316,Z1316⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5339 u86 86),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z2997 106),Z6210,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4058 u86 86),(R Z7614 u104 104),(R u108 Z609 108)⟩,⟨Z1490,(R Z4946 u86 86),Z1490,Z1490⟩,⟨(R u48 Z2362 48),(R Z5534 u96 96),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3164 127),Z6448,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3399,Z6706,(R u65 Z69 65)⟩,⟨(R u79 Z785 79),Z4314,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1798,Z5130,Z1798,Z1798⟩,⟨(R u113 Z2624 113),(R Z5760 u36 36),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3641,Z7104,(R (R u70 Z296 70) u86 86)⟩,⟨(R (R (R Z1102 u6 6) u24 24) u54 54),(R Z4550 u96 96),(R (R (R Z1102 u6 6) u24 24) u54 54),(R (R (R Z1102 u6 6) u24 24) u54 54)⟩,⟨Z1984,(R Z5253 u84 84),Z1984,Z1984⟩,⟨(R u127 Z2847 127),Z6018,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z491,Z3861,(R Z7295 u28 28),Z491⟩,⟨Z1336,(R Z4798 u86 86),Z1336,Z1336⟩,⟨(R u108 Z2219 108),(R (R Z5367 u86 86) u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3023 63),Z6254,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4116,(R (R Z7653 u28 28) u104 104),(R u79 Z657 79)⟩,⟨Z1507,(R Z5004 u96 96),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5557,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u118 Z3211 118),(R Z6482 u28 28),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,Z6768,(R u65 Z127 65)⟩,⟨Z887,Z4364,Z887,Z887⟩,⟨(R u108 Z1852 108),Z5159,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2678,Z5794,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z340 79),Z3697,(R Z7145 u104 104),(R u79 Z340 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4600,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u48 Z2038 48),(R (R Z5276 u36 36) u84 84),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6130,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u15 Z519 15),Z3894,Z7352,(R u15 Z519 15)⟩,⟨Z1381,(R Z4865 u36 36),Z1381,Z1381⟩,⟨(R u108 Z2288 108),(R Z5388 u86 86),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3082,Z6300,Z3082,Z3082⟩⟩,⟨⟨(R u70 Z702 70),Z4160,(R Z7705 u104 104),(R u70 Z702 70)⟩,⟨Z1533,Z5033,Z1533,Z1533⟩,⟨(R u49 Z2516 49),(R Z5614 u36 36),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3241 63),Z6530,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3266 63),Z6580,(R u65 Z20 65)⟩,⟨(R u15 Z738 15),(R Z4234 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5072 u84 84),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2540 113),Z5679,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3539,(R Z6832 u104 104),(R Z190 u84 84)⟩,⟨(R Z966 u84 84),Z4438,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1901,(R (R Z5199 u84 84) u86 86),Z1901,Z1901⟩,⟨(R u113 Z2744 113),Z5922,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3761,(R Z7220 u104 104),(R u1 Z421 1)⟩,⟨Z1293,Z4724,Z1293,Z1293⟩,⟨Z2121,(R Z5318 u86 86),Z2121,Z2121⟩,⟨Z2966,(R Z6186 u28 28),Z2966,Z2966⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4014,(R Z7567 u28 28),(R (R Z591 u28 28) u44 44)⟩,⟨Z1452,(R Z4923 u84 84),Z1452,Z1452⟩,⟨Z2342,Z5509,Z2342,Z2342⟩,⟨Z3124,Z6412,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,(R Z6642 u104 104),(R u1 Z38 1)⟩,⟨(R u79 Z757 79),(R (R Z4274 u36 36) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z1749 106),Z5103,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2577 113),(R Z5727 u96 96),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,Z7050,(R u65 Z237 65)⟩,⟨Z1049,(R (R Z4514 u36 36) u96 96),Z1049,Z1049⟩,⟨(R (R Z1950 u6 6) u54 54),(R Z5227 u84 84),(R (R Z1950 u6 6) u54 54),(R (R Z1950 u6 6) u54 54)⟩,⟨(R u63 Z2808 63),Z5986,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z470,Z3828,Z7247,Z470⟩,⟨Z1321,(R (R Z4773 u84 84) u96 96),Z1321,Z1321⟩,⟨(R u106 Z2180 106),(R Z5343 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3003 106),Z6222,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z618,Z4068,Z7631,Z618⟩,⟨Z1494,(R Z4968 u96 96),Z1494,Z1494⟩,⟨(R Z2373 u42 42),(R Z5541 u96 96),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3177,(R Z6456 u28 28),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3420,(R Z6736 u28 28),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4328 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R (R Z5138 u36 36) u96 96),Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R Z5766 u36 36),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3647,(R Z7109 u28 28),Z300⟩,⟨(R Z1153 u24 24),(R Z4556 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2001 u47 47),(R (R Z5259 u84 84) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2855,Z6102,Z2855,Z2855⟩⟩,⟨⟨Z497,Z3868,Z7321,Z497⟩,⟨Z1340,Z4823,Z1340,Z1340⟩,⟨Z2230,(R (R Z5372 u86 86) u96 96),Z2230,Z2230⟩,⟨(R u127 Z3045 127),Z6264,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z669,(R Z4128 u86 86),(R (R Z7669 u28 28) u104 104),Z669⟩,⟨Z1511,(R Z5013 u36 36),Z1511,Z1511⟩,⟨(R u48 Z2469 48),Z5564,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u118 Z3217 118),Z6494,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨Z139,Z3493,Z6775,Z139⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4378 u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u108 Z1859 108),Z5164,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2690,Z5808,Z2690,Z2690⟩⟩,⟨⟨(R u79 Z346 79),Z3706,Z7169,(R u79 Z346 79)⟩,⟨Z1259,Z4626,Z1259,Z1259⟩,⟨(R u48 Z2045 48),(R Z5282 u84 84),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2921 49),Z6138,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3938,Z7367,(R u79 Z543 79)⟩,⟨Z1388,Z4870,Z1388,Z1388⟩,⟨Z2301,(R Z5396 u86 86),Z2301,Z2301⟩,⟨(R (R Z3097 u28 28) u44 44),Z6308,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u70 Z708 70),Z4178,(R Z7715 u104 104),(R u70 Z708 70)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5044,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2524 49),Z5620,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z6537,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u48 Z3270 48) 63),Z6592,(R u65 Z24 65)⟩,⟨(R u79 Z744 79),(R Z4250 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R (R Z5709 u36 36) u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z194,Z3557,Z6840,Z194⟩,⟨Z974,Z4460,Z974,Z974⟩,⟨Z1918,(R (R Z5205 u84 84) u86 86),Z1918,Z1918⟩,⟨(R u118 Z2787 118),Z5958,(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3765,(R Z7228 u28 28),(R u65 Z437 65)⟩,⟨Z1297,(R Z4740 u96 96),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5329 u86 86) u96 96),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z2980,Z6194,Z2980,Z2980⟩⟩,⟨⟨(R u108 Z600 108),Z4030,(R Z7581 u104 104),(R u108 Z600 108)⟩,⟨Z1470,(R Z4934 u84 84),Z1470,Z1470⟩,⟨Z2347,(R Z5522 u36 36),Z2347,Z2347⟩,⟨(R u63 Z3138 63),(R Z6424 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,Z6658,(R u1 Z45 1)⟩,⟨(R u15 Z761 15),(R Z4292 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1761,Z5107,Z1761,Z1761⟩,⟨(R u49 Z2597 49),(R Z5746 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u70 Z277 70),Z3617,Z7067,(R u70 Z277 70)⟩,⟨(R Z1071 u86 86),(R Z4522 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u70 Z1959 70),(R Z5233 u84 84),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u63 Z2820 63),Z5994,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3832,Z7264,(R Z481 u42 42)⟩,⟨Z1326,(R Z4779 u84 84),Z1326,Z1326⟩,⟨Z2203,(R (R Z5353 u36 36) u86 86),Z2203,Z2203⟩,⟨(R u106 Z3007 106),Z6234,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z631 15),Z4086,(R (R Z7636 u28 28) u104 104),(R u15 Z631 15)⟩,⟨Z1499,Z4974,Z1499,Z1499⟩,⟨Z2382,(R Z5546 u36 36),Z2382,Z2382⟩,⟨Z3196,(R Z6464 u28 28),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3436,(R Z6752 u28 28),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4338,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1812,(R Z5145 u96 96),Z1812,Z1812⟩,⟨Z2656,(R Z5780 u36 36),Z2656,Z2656⟩⟩,⟨⟨(R u15 Z315 15),Z3663,(R Z7115 u28 28),(R u15 Z315 15)⟩,⟨(R u88 Z1159 88),(R Z4568 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2024 u104 104),(R (R Z5265 u84 84) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6110,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z502,Z3878,(R (R Z7336 u28 28) u104 104),Z502⟩,⟨(R Z1364 u28 28),(R (R Z4849 u36 36) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5377 u36 36) u86 86),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3056 127),Z6272,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z684,Z4140,(R Z7682 u28 28),Z684⟩,⟨Z1515,(R Z5020 u36 36),Z1515,Z1515⟩,⟨(R u48 (R Z2478 u47 47) 48),Z5580,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3222,Z6504,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z158,Z3505,Z6817,Z158⟩,⟨Z922,Z4390,Z922,Z922⟩,⟨Z1873,Z5184,Z1873,Z1873⟩,⟨(R Z2697 u84 84),Z5816,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z378 u24 24),Z3722,(R Z7176 u28 28),(R Z378 u24 24)⟩,⟨Z1265,Z4642,Z1265,Z1265⟩,⟨Z2083,(R Z5289 u84 84),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6154,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3978,Z7422,(R u79 Z551 79)⟩,⟨Z1393,Z4877,Z1393,Z1393⟩,⟨Z2315,Z5419,Z2315,Z2315⟩,⟨Z3106,Z6320,Z3106,Z3106⟩⟩,⟨⟨(R u70 Z715 70),Z4188,Z7731,(R u70 Z715 70)⟩,⟨Z1553,(R (R Z5057 u84 84) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2528 113),(R (R Z5653 u36 36) u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),(R Z6544 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3259 127),Z6558,(R u1 Z5 1)⟩,⟨(R u15 Z727 15),(R (R Z4212 u84 84) u96 96),Z7767,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5063 u36 36) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R Z5663 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z172,Z3527,(R (R Z6822 u28 28) u104 104),Z172⟩,⟨Z941,Z4414,Z941,Z941⟩,⟨Z1887,Z5192,Z1887,Z1887⟩,⟨(R u118 (R u113 Z2727 113) 118),Z5866,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3739,Z7187,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1274,Z4684,Z1274,Z1274⟩,⟨(R Z2107 u42 42),(R Z5305 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2952 113),Z6168,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z565,Z3994,(R Z7431 u28 28),Z565⟩,⟨(R (R Z1441 u84 84) u96 96),Z4907,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2329,(R Z5463 u96 96),Z2329,Z2329⟩,⟨Z3112,Z6340,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3291 127),Z6618,(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R Z4260 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5082 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z5717 u96 96),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3578,Z6878,(R u1 Z213 1)⟩,⟨Z1026,Z4478,Z1026,Z1026⟩,⟨Z1924,(R (R Z5212 u36 36) u84 84),Z1924,Z1924⟩,⟨(R u118 Z2800 118),Z5968,(R u118 Z2800 118),(R u118 Z2800 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3774,Z7238,(R u65 Z449 65)⟩,⟨Z1308,(R Z4757 u96 96),Z1308,Z1308⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5335 u86 86),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2992,Z6204,Z2992,Z2992⟩⟩,⟨⟨(R u108 Z606 108),Z4048,Z7596,(R u108 Z606 108)⟩,⟨Z1481,(R (R Z4942 u36 36) u86 86),Z1481,Z1481⟩,⟨Z2356,Z5531,Z2356,Z2356⟩,⟨(R u127 Z3154 127),Z6438,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3392,Z6692,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u15 Z766 15),(R Z4308 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R Z5127 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2621 113),(R Z5756 u36 36),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u70 Z291 70),Z3633,Z7097,(R u70 Z291 70)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z4542 u96 96),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1978,(R (R Z5248 u36 36) u84 84),Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R Z6004 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z486,Z3854,Z7280,Z486⟩,⟨Z1331,(R (R Z4788 u86 86) u96 96),Z1331,Z1331⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R (R Z5363 u36 36) u86 86) u96 96),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3013,(R Z6248 u28 28),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z647 79),Z4100,(R (R Z7645 u28 28) u104 104),(R u79 Z647 79)⟩,⟨Z1504,Z4983,Z1504,Z1504⟩,⟨(R u106 Z2393 106),Z5553,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3203 u54 54),(R Z6478 u28 28),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3458,Z6760,(R u65 Z117 65)⟩,⟨Z875,Z4358,Z875,Z875⟩,⟨(R u108 Z1846 108),(R Z5154 u36 36),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2671 u36 36),Z5790,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z331 79),Z3684,Z7127,(R u79 Z331 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4586 u36 36),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u48 Z2032 48),(R (R Z5272 u36 36) u84 84),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2886 118),(R Z6124 u28 28),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z512,Z3883,(R Z7346 u104 104),Z512⟩,⟨Z1375,(R Z4860 u36 36),Z1375,Z1375⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5384 u86 86),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3068,Z6290,Z3068,Z3068⟩⟩,⟨⟨(R Z695 u6 6),(R Z4152 u36 36),Z7693,(R Z695 u6 6)⟩,⟨Z1520,Z5027,Z1520,Z1520⟩,⟨(R u49 Z2512 49),(R Z5608 u36 36),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3234 63),Z6520,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3263 127),Z6572,(R u1 Z15 1)⟩,⟨(R u15 Z733 15),(R Z4222 u84 84),(R Z7800 u104 104),(R u15 Z733 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5068 u84 84),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2537 113),(R Z5671 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z185,Z3533,Z6829,Z185⟩,⟨Z963,(R Z4428 u96 96),Z963,Z963⟩,⟨Z1894,(R (R Z5196 u84 84) u86 86),Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z5890,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3758,Z7216,(R u1 Z411 1)⟩,⟨Z1286,Z4700,Z1286,Z1286⟩,⟨(R u106 Z2115 106),(R Z5315 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2958 113),Z6176,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4008 u96 96),Z7441,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1445 u84 84) u96 96),Z4919,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2339,(R Z5472 u36 36),Z2339,Z2339⟩,⟨(R u108 Z3116 108),Z6406,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z6632 u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z753 79),(R (R Z4270 u86 86) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1735 u36 36),(R Z5087 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z5723 u96 96),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3595,Z7043,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1045,Z4502,Z1045,Z1045⟩,⟨Z1935,(R (R Z5224 u84 84) u96 96),Z1935,Z1935⟩,⟨(R u118 (R Z2804 u86 86) 118),Z5980,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩⟩,⟨⟨Z459,Z3800,Z7242,Z459⟩,⟨Z1317,(R (R Z4768 u84 84) u86 86),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5340 u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z2998,Z6212,Z2998,Z2998⟩⟩,⟨⟨(R u108 Z610 108),(R Z4060 u86 86),(R Z7615 u104 104),(R u108 Z610 108)⟩,⟨Z1491,(R Z4947 u86 86),Z1491,Z1491⟩,⟨(R u48 Z2363 48),(R Z5537 u96 96),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3165 127),(R Z6450 u28 28),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,Z6708,(R u65 Z71 65)⟩,⟨(R u79 Z786 79),Z4316,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1799,Z5135,Z1799,Z1799⟩,⟨(R u113 Z2632 113),(R Z5762 u36 36),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3642,Z7106,(R (R u70 Z297 70) u86 86)⟩,⟨Z1129,(R Z4551 u96 96),Z1129,Z1129⟩,⟨Z1989,(R Z5256 u84 84),Z1989,Z1989⟩,⟨(R u127 Z2849 127),Z6020,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3863,Z7296,(R u106 Z492 106)⟩,⟨Z1337,(R Z4803 u36 36),Z1337,Z1337⟩,⟨(R u108 Z2223 108),(R (R Z5368 u86 86) u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3024 63),Z6256,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4120,(R Z7657 u28 28),(R u79 Z658 79)⟩,⟨Z1508,(R Z5006 u96 96),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5558,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u118 Z3212 118),(R Z6484 u28 28),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,Z6769,(R u65 Z128 65)⟩,⟨Z888,Z4366,Z888,Z888⟩,⟨(R u108 Z1853 108),Z5160,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2679,Z5802,Z2679,Z2679⟩⟩,⟨⟨(R u79 Z341 79),Z3701,Z7151,(R u79 Z341 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4604,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u48 Z2039 48),(R Z5277 u84 84),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6132,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u15 Z530 15),Z3902,Z7354,(R u15 Z530 15)⟩,⟨Z1382,(R Z4866 u36 36),Z1382,Z1382⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z5389 u86 86),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6302 u28 28),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z703,Z4168,Z7708,Z703⟩,⟨Z1536,Z5034,Z1536,Z1536⟩,⟨(R u49 Z2517 49),(R Z5616 u36 36),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6532,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 (R u48 Z3267 48) 63),Z6586,(R u65 Z21 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4242 u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1659,(R Z5073 u86 86),Z1659,Z1659⟩,⟨Z2541,Z5701,Z2541,Z2541⟩⟩,⟨⟨(R Z191 u84 84),Z3540,Z6835,(R Z191 u84 84)⟩,⟨(R Z967 u84 84),Z4446,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1906,(R (R Z5200 u84 84) u86 86),Z1906,Z1906⟩,⟨(R u113 Z2745 113),(R Z5926 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3762,Z7224,(R u1 Z424 1)⟩,⟨Z1294,Z4728,Z1294,Z1294⟩,⟨Z2135,(R Z5325 u86 86),Z2135,Z2135⟩,⟨Z2969,(R Z6188 u28 28),Z2969,Z2969⟩⟩,⟨⟨Z594,Z4018,(R (R Z7571 u28 28) u104 104),Z594⟩,⟨Z1455,(R (R Z4926 u84 84) u96 96),Z1455,Z1455⟩,⟨Z2343,(R Z5510 u96 96),Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z6416,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R Z6644 u104 104),(R u1 Z39 1)⟩,⟨Z758,(R (R Z4276 u36 36) u86 86),Z758,Z758⟩,⟨(R u106 Z1752 106),(R Z5104 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2594,(R Z5729 u96 96),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3614,Z7052,(R u65 Z238 65)⟩,⟨Z1063,(R (R Z4516 u36 36) u96 96),Z1063,Z1063⟩,⟨(R u118 Z1956 118),(R Z5229 u84 84),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u63 Z2811 63),Z5988,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z471,Z3829,Z7249,Z471⟩,⟨Z1323,(R (R Z4774 u36 36) u84 84),Z1323,Z1323⟩,⟨(R u106 Z2182 106),(R Z5346 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3004,Z6224,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z620 15),Z4072,(R Z7633 u28 28),(R u15 Z620 15)⟩,⟨Z1495,(R Z4969 u36 36),Z1495,Z1495⟩,⟨(R u106 Z2379 106),(R Z5542 u36 36),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3183,(R Z6458 u28 28),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3432,Z6737,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4330 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,(R Z5139 u96 96),Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z5767 u36 36),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3649,(R Z7110 u28 28),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),(R Z4557 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2002 u47 47),(R (R Z5260 u84 84) u96 96),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2859,Z6104,Z2859,Z2859⟩⟩,⟨⟨(R u106 Z498 106),Z3873,Z7331,(R u106 Z498 106)⟩,⟨Z1341,Z4824,Z1341,Z1341⟩,⟨Z2235,(R (R Z5373 u36 36) u86 86),Z2235,Z2235⟩,⟨(R u127 Z3049 127),(R Z6266 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z671,Z4130,(R (R Z7670 u28 28) u104 104),Z671⟩,⟨Z1512,(R Z5015 u36 36),Z1512,Z1512⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z5565,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R u118 Z3218 118),Z6496,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨Z141,Z3495,Z6782,Z141⟩,⟨(R Z914 u84 84),(R Z4380 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 Z1864 108),Z5167,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2694,Z5809,Z2694,Z2694⟩⟩,⟨⟨Z353,Z3716,Z7171,Z353⟩,⟨Z1260,Z4628,Z1260,Z1260⟩,⟨Z2046,(R Z5283 u84 84),Z2046,Z2046⟩,⟨(R u49 Z2926 49),Z6140,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3950,Z7374,(R u79 Z544 79)⟩,⟨Z1389,Z4871,Z1389,Z1389⟩,⟨Z2302,(R Z5407 u86 86),Z2302,Z2302⟩,⟨(R u108 Z3100 108),Z6310,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u70 Z711 70),Z4180,(R Z7717 u104 104),(R u70 Z711 70)⟩,⟨(R Z1549 u96 96),Z5046,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2525 113),Z5640,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z6538,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3271 63),Z6600,(R u65 Z25 65)⟩,⟨(R u79 Z745 79),(R Z4254 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5077 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z5712 u36 36) u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3560,Z6845,(R u1 Z206 1)⟩,⟨Z980,Z4468,Z980,Z980⟩,⟨Z1919,(R (R Z5206 u84 84) u86 86),Z1919,Z1919⟩,⟨(R u118 Z2790 118),Z5960,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3767,(R (R Z7231 u28 28) u104 104),(R u65 Z440 65)⟩,⟨Z1298,Z4742,Z1298,Z1298⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5330 u36 36) u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z2986 u42 42),Z6196,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u108 Z601 108),Z4032,Z7584,(R u108 Z601 108)⟩,⟨Z1471,(R Z4935 u84 84),Z1471,Z1471⟩,⟨Z2348,Z5523,Z2348,Z2348⟩,⟨(R u63 Z3140 63),Z6426,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3351,Z6660,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4294 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1765,Z5109,Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z5750 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u70 Z282 70),Z3618,(R Z7070 u28 28),(R u70 Z282 70)⟩,⟨(R Z1072 u86 86),(R Z4524 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u118 (R u70 Z1960 70) 118),(R Z5234 u84 84),(R u118 (R u70 Z1960 70) 118),(R u118 (R u70 Z1960 70) 118)⟩,⟨(R u63 Z2821 63),Z5996,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3842,Z7269,(R Z482 u42 42)⟩,⟨Z1327,(R Z4781 u84 84),Z1327,Z1327⟩,⟨Z2204,(R Z5354 u86 86),Z2204,Z2204⟩,⟨(R u106 Z3008 106),Z6236,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z632 15),Z4088,(R Z7639 u28 28),(R u15 Z632 15)⟩,⟨Z1500,Z4976,Z1500,Z1500⟩,⟨Z2383,(R Z5548 u36 36),Z2383,Z2383⟩,⟨(R Z3198 u54 54),(R (R Z6466 u28 28) u104 104),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3437,Z6753,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4346,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,(R Z5147 u96 96),Z1813,Z1813⟩,⟨Z2662,(R Z5782 u36 36),Z2662,Z2662⟩⟩,⟨⟨(R u15 Z317 15),Z3665,(R Z7117 u28 28),(R u15 Z317 15)⟩,⟨(R u88 Z1161 88),(R Z4572 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2025 u104 104),(R (R Z5266 u84 84) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6112,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z503 106),Z3879,(R Z7339 u28 28),(R u106 Z503 106)⟩,⟨(R Z1366 u28 28),(R Z4850 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5379 u36 36) u86 86),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3057 127),Z6278,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z690,Z4142,(R Z7684 u28 28),Z690⟩,⟨Z1516,Z5021,Z1516,Z1516⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z5584,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u118 Z3223 118),(R Z6508 u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3506,(R Z6818 u28 28),(R Z163 u36 36)⟩,⟨Z934,Z4392,Z934,Z934⟩,⟨Z1874,Z5185,Z1874,Z1874⟩,⟨(R Z2698 u84 84),Z5835,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3724,Z7177,(R (R Z379 u6 6) u24 24)⟩,⟨Z1267,Z4644,Z1267,Z1267⟩,⟨Z2095,(R Z5290 u84 84),Z2095,Z2095⟩,⟨(R u113 Z2940 113),Z6156,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3980,(R Z7423 u28 28),(R u79 Z555 79)⟩,⟨Z1423,Z4880,Z1423,Z1423⟩,⟨(R Z2316 u47 47),(R Z5420 u96 96),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u108 Z3107 108),(R Z6324 u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z716,(R (R Z4190 u84 84) u86 86),Z7733,Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5058 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),(R Z5654 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3255 127),Z6546,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3260 127),Z6560,(R u1 Z6 1)⟩,⟨(R u15 Z728 15),(R (R Z4214 u36 36) u84 84),(R Z7769 u104 104),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5064 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R Z5664 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z174,Z3528,(R Z6825 u28 28),Z174⟩,⟨Z960,Z4416,Z960,Z960⟩,⟨Z1891,(R (R Z5193 u84 84) u86 86),Z1891,Z1891⟩,⟨(R u118 (R u113 Z2731 113) 118),Z5867,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3741,Z7191,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1282,Z4688,Z1282,Z1282⟩,⟨(R Z2108 u42 42),(R Z5306 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2953 113),Z6170,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z567,Z3996,Z7434,Z567⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z4910 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2330,(R Z5464 u36 36),Z2330,Z2330⟩,⟨(R u108 Z3113 108),Z6348,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3292 127),Z6620,(R u65 Z30 65)⟩,⟨(R u79 Z750 79),(R Z4264 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R Z5083 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R Z5719 u96 96),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3589,Z7040,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1027,Z4482,Z1027,Z1027⟩,⟨Z1925,(R Z5213 u84 84),Z1925,Z1925⟩,⟨(R u118 (R Z2801 u86 86) 118),Z5970,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3793,Z7239,(R u65 Z450 65)⟩,⟨(R Z1314 u28 28),(R Z4758 u36 36),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5337 u86 86),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z2994 106),(R Z6206 u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u108 Z607 108),Z4052,Z7604,(R u108 Z607 108)⟩,⟨Z1482,(R Z4943 u86 86),Z1482,Z1482⟩,⟨Z2357,(R (R Z5532 u36 36) u96 96),Z2357,Z2357⟩,⟨(R u127 Z3162 127),Z6440,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3395,Z6698,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4310 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1796,(R Z5128 u36 36),Z1796,Z1796⟩,⟨(R u113 Z2622 113),(R Z5758 u36 36),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3637,Z7098,(R (R u70 Z294 70) u86 86)⟩,⟨(R (R (R Z1099 u6 6) u24 24) u54 54),(R Z4544 u96 96),(R (R (R Z1099 u6 6) u24 24) u54 54),(R (R (R Z1099 u6 6) u24 24) u54 54)⟩,⟨Z1980,(R Z5249 u84 84),Z1980,Z1980⟩,⟨(R u127 Z2841 127),Z6008,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z488,Z3858,Z7287,Z488⟩,⟨Z1332,(R (R Z4789 u36 36) u86 86),Z1332,Z1332⟩,⟨(R Z2215 u47 47),(R (R Z5364 u86 86) u96 96),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3018,Z6250,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),Z4104,(R Z7648 u28 28),(R u79 Z648 79)⟩,⟨Z1505,(R (R Z5002 u36 36) u96 96),Z1505,Z1505⟩,⟨Z2394,Z5554,Z2394,Z2394⟩,⟨(R u118 Z3208 118),(R Z6480 u28 28),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,Z6763,(R u65 Z118 65)⟩,⟨Z885,Z4360,Z885,Z885⟩,⟨Z1847,(R Z5156 u36 36),Z1847,Z1847⟩,⟨(R Z2672 u36 36),Z5791,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3686,Z7136,(R u79 Z334 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4588 u36 36),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2033,(R (R Z5274 u36 36) u84 84),Z2033,Z2033⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6126,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u15 Z513 15),Z3885,Z7349,(R u15 Z513 15)⟩,⟨Z1376,(R Z4862 u36 36),Z1376,Z1376⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5385 u86 86),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3071,Z6292,Z3071,Z3071⟩⟩,⟨⟨(R Z696 u6 6),Z4156,Z7694,(R Z696 u6 6)⟩,⟨Z1526,Z5028,Z1526,Z1526⟩,⟨(R u49 Z2514 49),(R Z5609 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3237 63),Z6522,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3264,(R Z6576 u104 104),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),(R Z4230 u84 84),(R Z7802 u104 104),(R u15 Z735 15)⟩,⟨(R Z1629 u28 28),(R Z5070 u84 84),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2538 113),Z5674,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3536,Z6830,(R Z188 u84 84)⟩,⟨(R Z964 u84 84),(R Z4432 u36 36),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1896,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1896,Z1896⟩,⟨(R u113 Z2739 113),Z5914,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,Z7217,(R u1 Z414 1)⟩,⟨Z1287,Z4704,Z1287,Z1287⟩,⟨(R u106 Z2116 106),(R (R Z5316 u86 86) u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2961,Z6182,Z2961,Z2961⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4010 u36 36),Z7445,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1446 u84 84) u96 96),Z4920,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2340,Z5475,Z2340,Z2340⟩,⟨(R u108 Z3117 108),Z6408,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R Z6638 u104 104),Z35⟩,⟨(R u79 Z754 79),(R (R Z4271 u86 86) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5093,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z5724 u96 96),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,Z7044,(R u65 Z232 65)⟩,⟨Z1046,Z4510,Z1046,Z1046⟩,⟨(R Z1945 u54 54),(R (R Z5225 u36 36) u84 84),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R Z2805 u86 86) 118),(R Z5982 u28 28),(R u118 (R Z2805 u86 86) 118),(R u118 (R Z2805 u86 86) 118)⟩⟩,⟨⟨Z460,Z3823,Z7244,Z460⟩,⟨Z1318,(R Z4770 u84 84),Z1318,Z1318⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5341 u86 86) u96 96),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3001 106),Z6218,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u108 Z611 108),Z4062,(R Z7617 u104 104),(R u108 Z611 108)⟩,⟨Z1492,(R Z4951 u86 86),Z1492,Z1492⟩,⟨(R u48 Z2364 48),(R Z5539 u96 96),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3166 127),(R Z6452 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z6731,Z88⟩,⟨(R u79 Z789 79),Z4322,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1800,Z5136,Z1800,Z1800⟩,⟨(R u113 Z2633 113),(R Z5763 u36 36),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3644,(R Z7107 u28 28),(R (R u70 Z298 70) u86 86)⟩,⟨Z1142,(R Z4552 u96 96),Z1142,Z1142⟩,⟨Z1990,(R Z5257 u84 84),Z1990,Z1990⟩,⟨(R u127 Z2850 127),Z6026,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3864,Z7304,(R u106 Z495 106)⟩,⟨Z1338,(R Z4816 u36 36),Z1338,Z1338⟩,⟨(R u108 Z2224 108),(R (R Z5370 u86 86) u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3025 63),Z6260,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4122 u84 84),(R (R Z7660 u28 28) u104 104),(R u79 Z659 79)⟩,⟨Z1509,(R Z5009 u96 96),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5560,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u118 Z3214 118),(R Z6490 u28 28),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,Z6771,(R u65 Z129 65)⟩,⟨Z889,Z4368,Z889,Z889⟩,⟨Z1854,Z5162,Z1854,Z1854⟩,⟨Z2681,Z5805,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z343 79),Z3703,(R Z7155 u104 104),(R u79 Z343 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4616,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2040,(R Z5279 u84 84),Z2040,Z2040⟩,⟨Z2912,Z6134,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z531 15),Z3918,(R Z7355 u104 104),(R u15 Z531 15)⟩,⟨Z1383,(R Z4867 u36 36),Z1383,Z1383⟩,⟨Z2295,(R Z5391 u86 86),Z2295,Z2295⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6304 u28 28),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u70 Z705 70),Z4170,Z7709,(R u70 Z705 70)⟩,⟨Z1545,Z5035,Z1545,Z1545⟩,⟨(R u49 Z2518 49),Z5617,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),Z6534,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3268 63),Z6588,(R u65 Z22 65)⟩,⟨(R u79 Z742 79),(R Z4246 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5074 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),Z5707,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3542,Z6836,(R Z192 u84 84)⟩,⟨Z969,Z4448,Z969,Z969⟩,⟨Z1911,(R (R Z5202 u84 84) u86 86),Z1911,Z1911⟩,⟨(R u118 Z2781 118),Z5942,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3763,Z7226,(R u1 Z426 1)⟩,⟨Z1295,Z4732,Z1295,Z1295⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5327 u86 86),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2976,Z6190,Z2976,Z2976⟩⟩,⟨⟨(R u108 Z595 108),Z4020,(R Z7575 u28 28),(R u108 Z595 108)⟩,⟨Z1456,(R (R Z4927 u36 36) u84 84),Z1456,Z1456⟩,⟨Z2344,Z5520,Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z6420,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R Z6650 u104 104),(R u1 Z43 1)⟩,⟨(R u15 Z759 15),(R Z4278 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z1753 106),(R Z5105 u36 36),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2595 49),(R Z5730 u96 96),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,(R Z7056 u28 28),(R u65 Z239 65)⟩,⟨Z1064,(R Z4518 u96 96),Z1064,Z1064⟩,⟨(R u70 Z1957 70),(R Z5230 u84 84),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u63 Z2814 63),Z5990,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z473,Z3830,Z7254,Z473⟩,⟨Z1324,(R Z4775 u84 84),Z1324,Z1324⟩,⟨(R u106 Z2187 106),(R Z5351 u86 86),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3005 106),Z6230,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4080 u96 96),(R Z7634 u28 28),(R u15 Z621 15)⟩,⟨Z1496,Z4970,Z1496,Z1496⟩,⟨(R u106 Z2380 106),(R Z5543 u36 36),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3184,(R Z6460 u28 28),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3433,Z6747,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4332 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1810,(R Z5140 u96 96),Z1810,Z1810⟩,⟨Z2645,(R Z5774 u36 36),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z309 15),Z3651,(R (R Z7111 u28 28) u104 104),(R u15 Z309 15)⟩,⟨(R u88 Z1156 88),(R Z4558 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2015,(R (R Z5262 u84 84) u96 96),Z2015,Z2015⟩,⟨Z2865,Z6106,Z2865,Z2865⟩⟩,⟨⟨(R u106 Z500 106),Z3874,(R Z7332 u28 28),(R u106 Z500 106)⟩,⟨Z1356,(R Z4828 u36 36),Z1356,Z1356⟩,⟨Z2241,(R (R Z5374 u36 36) u86 86),Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R Z6268 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z677,Z4132,(R (R Z7672 u28 28) u104 104),Z677⟩,⟨Z1513,(R Z5016 u36 36),Z1513,Z1513⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z5575,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u118 Z3220 118),Z6498,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨Z149,Z3496,(R Z6786 u104 104),Z149⟩,⟨(R Z915 u86 86),(R Z4384 u36 36),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1867 u104 104),Z5171,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2695 u84 84),Z5810,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3718,Z7173,(R (R Z374 u6 6) u24 24)⟩,⟨Z1262,Z4630,Z1262,Z1262⟩,⟨(R u48 Z2050 48),(R Z5284 u84 84),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2929 49),(R Z6144 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3954,(R Z7380 u104 104),(R u79 Z545 79)⟩,⟨Z1390,Z4873,Z1390,Z1390⟩,⟨Z2313,(R Z5411 u86 86),Z2313,Z2313⟩,⟨Z3101,Z6312,Z3101,Z3101⟩⟩,⟨⟨(R u70 Z712 70),Z4184,Z7727,(R u70 Z712 70)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5050,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2526 113),Z5644,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z6540,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R u48 Z3272 48) 63),(R Z6604 u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z746 79),(R Z4257 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5078 u36 36) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R (R Z5714 u36 36) u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3566,Z6860,(R u1 Z207 1)⟩,⟨Z986,(R Z4470 u96 96),Z986,Z986⟩,⟨Z1920,(R (R Z5207 u84 84) u86 86),Z1920,Z1920⟩,⟨(R u118 Z2791 118),Z5962,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3769,(R Z7234 u28 28),(R u65 Z441 65)⟩,⟨Z1305,Z4750,Z1305,Z1305⟩,⟨(R u106 Z2168 106),(R Z5331 u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2989 u42 42),Z6198,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z603,Z4042,Z7585,Z603⟩,⟨Z1478,(R Z4938 u86 86),Z1478,Z1478⟩,⟨(R u48 Z2350 48),Z5524,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3151 127),Z6428,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z6662,(R u65 Z63 65)⟩,⟨(R u15 Z763 15),(R Z4296 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1782,Z5110,Z1782,Z1782⟩,⟨(R u49 Z2606 49),(R Z5752 u96 96),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u70 Z284 70),Z3619,Z7081,(R u70 Z284 70)⟩,⟨(R Z1074 u86 86),(R Z4532 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u118 (R u70 Z1969 70) 118),(R (R Z5237 u36 36) u84 84),(R u118 (R u70 Z1969 70) 118),(R u118 (R u70 Z1969 70) 118)⟩,⟨(R u63 Z2826 63),Z5998,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3847,(R Z7274 u104 104),(R Z483 u42 42)⟩,⟨Z1328,(R Z4782 u84 84),Z1328,Z1328⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5355 u86 86),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3009,Z6242,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z634 15),Z4090,(R Z7640 u28 28),(R u15 Z634 15)⟩,⟨Z1501,Z4977,Z1501,Z1501⟩,⟨Z2384,(R Z5549 u36 36),Z2384,Z2384⟩,⟨(R Z3199 u54 54),(R (R Z6468 u28 28) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,Z6754,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4348,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,(R Z5148 u36 36),Z1814,Z1814⟩,⟨Z2665,(R Z5786 u36 36),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z318 15),Z3672,(R Z7121 u104 104),(R u15 Z318 15)⟩,⟨(R u88 Z1162 88),(R Z4578 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2027 u104 104),(R (R Z5267 u84 84) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6118,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u106 Z504 106),Z3880,(R Z7340 u28 28),(R u106 Z504 106)⟩,⟨Z1369,(R Z4851 u96 96),Z1369,Z1369⟩,⟨(R u108 Z2276 108),(R (R Z5380 u36 36) u86 86),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3061 127),Z6280,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4144,(R Z7686 u28 28),(R Z692 u6 6)⟩,⟨Z1517,Z5023,Z1517,Z1517⟩,⟨(R u49 Z2509 49),Z5586,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3226,Z6510,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3517,(R Z6819 u28 28),(R Z164 u36 36)⟩,⟨Z935,Z4404,Z935,Z935⟩,⟨Z1879,Z5186,Z1879,Z1879⟩,⟨(R Z2699 u84 84),Z5854,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R u70 Z380 70),Z3733,Z7179,(R u70 Z380 70)⟩,⟨Z1268,Z4646,Z1268,Z1268⟩,⟨Z2096,(R Z5291 u84 84),Z2096,Z2096⟩,⟨(R u113 Z2943 113),Z6158,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3982 u84 84),(R Z7424 u28 28),(R u79 Z556 79)⟩,⟨Z1424,Z4897,Z1424,Z1424⟩,⟨(R Z2318 u47 47),(R Z5421 u36 36),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u108 Z3109 108),Z6328,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4194 u84 84),(R Z7741 u104 104),(R u70 Z717 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5059 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5655 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3256 127),Z6548,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40896 ok40896)
