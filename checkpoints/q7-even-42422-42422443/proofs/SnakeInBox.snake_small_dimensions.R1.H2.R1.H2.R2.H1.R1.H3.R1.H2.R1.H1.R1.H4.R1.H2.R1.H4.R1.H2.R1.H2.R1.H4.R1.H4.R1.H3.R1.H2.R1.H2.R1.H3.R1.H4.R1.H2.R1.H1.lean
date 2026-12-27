import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s34749 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 8707800041680603316260) (lf 57349)) (node (lf 1564833) (lf 107215269134388) (lf 1564833) (lf 1564833)) (node (lf 11806208975238779568160) (lf 1135007169977434156) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449976939) (lf 16375513183) (lf 7449976939) (lf 7449976939))) (node (node (lf 13745036271621) (lf 3293515) (lf 115461069619256) (lf 13745036271621)) (node (lf 7046897701) (lf 138551552344150) (lf 7046897701) (lf 7046897701)) (node (lf 14832771213) (lf 138546787582004) (lf 14832771213) (lf 14832771213)) (node (lf 132507192074449) (lf 630578719186059272) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389081661512728588) (lf 3539321) (lf 945857082321043512) (lf 10035389081661512728588)) (node (lf 33538930286643) (lf 9298086833846011674640) (lf 33538930286643) (lf 33538930286643)) (node (lf 2007189) (lf 1004403881100640264) (lf 2007189) (lf 2007189)) (node (lf 13872528070710125199416) (lf 91268860657676) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345582600) (lf 13087211544) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12886417590) (lf 1135039055815114776) (lf 12886417590) (lf 12886417590)) (node (lf 942187) (lf 1004413778584485924) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 8560090972305744085012) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597575) (lf 3457321) (lf 115459861659686) (lf 1597575)) (node (lf 2214797329) (lf 13087211572) (lf 2214797329) (lf 2214797329)) (node (lf 680003) (lf 1135020364117164076) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 1004413779926663224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3490135) (lf 13959299140) (lf 9597722763)) (node (lf 1053944579064422562) (lf 138551552344184) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929432590) (lf 1080969471202164800) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332435) (lf 8560027915313891016712) (lf 8255332435) (lf 8255332435))) (node (node (lf 1812111379) (lf 89619861889040) (lf 9003002003250161090620) (lf 1812111379)) (node (lf 33538661720085) (lf 85768349646872) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626072694811) (lf 12818939916) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 129751768203276) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698373275) (lf 981891931620196380) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 85767678754844) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 1004413778718703654) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 6789149506826970382372) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 11409063978) (lf 4630683653)) (node (lf 1368227) (lf 107214866939962) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 9297996778346138517550) (lf 13893165191) (lf 13893165191)) (node (lf 16980484331) (lf 122610311200836) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652990688889487364) (lf 3539297) (lf 120960238452816) (lf 9887652990688889487364)) (node (lf 11068532865973856059404) (lf 8855139796094808195088) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1513271052884099088) (lf 1135039055815114838) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 68727329415221) (lf 111059801817096) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1220629) (lf 864780748316999696) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 95665565057048) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067610) (lf 765693306889125908) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245805) (lf 6936714443421567451156) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186381) (lf 107215269134380) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 927827290917290012) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443613413) (lf 1062942977796333610) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 114360215797796) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 101167015591986) (lf 4764917767)) (node (lf 56628540137479) (lf 1135014321366990912) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328519691862294538) (lf 113255469662260) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943791) (lf 1099000918181838922) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 3375473) (lf 7674692309255023198258) (lf 5301723143)) (node (lf 1071961176664227982) (lf 927820693310439440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63228026183699) (lf 122608163479612) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 9002920909869565952008) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1135014318145765392) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 105559559241752) (lf 4362543159) (lf 4362543159)) (node (lf 778327) (lf 1044916484390510612) (lf 778327) (lf 778327)) (node (lf 9445872510601273245884) (lf 101165002326036) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414155484147122316) (lf 107214061076526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 1134992876326813724) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638257831) (lf 13959299135) (lf 15638257831) (lf 15638257831)) (node (lf 3424531) (lf 7748461263454904713252) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 9003001990056021557284) (lf 155655)) (node (lf 1564827) (lf 5771788323) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 1080966172666970156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960523) (lf 122607492431922) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731907719) (lf 3457359) (lf 134152767569976) (lf 9731907719)) (node (lf 1333122668064718856) (lf 119859854639194) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 120960239353996) (lf 100063611977782) (lf 120960239353996) (lf 120960239353996)) (node (lf 9445818464107210014928) (lf 6124985639985762959368) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697059469) (lf 3391869) (lf 9003074058645175894072) (lf 114908697059469)) (node (lf 33538661834789) (lf 9298140877041540218896) (lf 33538661834789) (lf 33538661834789)) (node (lf 47834326425623) (lf 909801897895477256) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 6936741460621285212172) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 783715955829489692) (lf 6107144219) (lf 6107144219)) (node (lf 12886417590) (lf 864776894657429532) (lf 12886417590) (lf 12886417590)) (node (lf 1925349) (lf 1004423674189283364) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 9002857866071852417044) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335443) (lf 3391789) (lf 134151559610406) (lf 1335443)) (node (lf 6509830161) (lf 864791194952532022) (lf 6509830161) (lf 6509830161)) (node (lf 178127595151426) (lf 1080983764853276716) (lf 178127595151426) (lf 178127595151426)) (node (lf 68726792478765) (lf 1099000916973879352) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476787339) (lf 3440987) (lf 15838576708) (lf 11476787339)) (node (lf 33538124898341) (lf 819734300642705424) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297862) (lf 981897974504931406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 6936723444023752441864) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 102265520676922) (lf 1099008059235991620) (lf 5570453523)) (node (lf 93089501971846011145191444) (lf 95660598984728) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 138003542139083) (lf 1004403881369075724) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558125) (lf 8707691942095406694412) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 18143888187405) (lf 1080971123422527516) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 85769960456220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 9002758795676143108132) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 120957688315946) (lf 11074084997)) (node (lf 3557138469) (lf 927848738507571264) (lf 3557138469) (lf 3557138469)) (node (lf 1630345) (lf 1080963973643681844) (lf 1630345) (lf 1630345)) (node (lf 16980484325) (lf 134155384815684) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720907) (lf 3342691) (lf 127557442535506) (lf 86321394720907)) (node (lf 61026049810471) (lf 79168327221264) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448465) (lf 9298239996915272777818) (lf 14027448465) (lf 14027448465)) (node (lf 68727329300533) (lf 127552476479496) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 15944596496389) (lf 927848735286345744) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418983) (lf 113254932578328) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 801722103908155412) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719037) (lf 7674584206371291693076) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638229) (lf 13086933036) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977629) (lf 927827293198991388) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 14966734898) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 111062620389426) (lf 11208302727)) (node (lf 819750800901554310) (lf 113260637192270) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893197963) (lf 1135020364117164084) (lf 13893197963) (lf 13893197963)) (node (lf 8855513644349823500462) (lf 1044950569250971730) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3482023) (lf 1098976173398458418) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 79172890689552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309248211) (lf 630578720997998600) (lf 16309248211) (lf 16309248211)) (node (lf 16577880247) (lf 6936642381429482881036) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838659603) (lf 95668450738200) (lf 5838659603) (lf 5838659603)) (node (lf 8120639543) (lf 113256140750872) (lf 8120639543) (lf 8120639543)) (node (lf 70925010313249) (lf 1004393987374891044) (lf 70925010313249) (lf 70925010313249)) (node (lf 1007735) (lf 111060607123476) (lf 1007735) (lf 1007735))) (node (node (lf 270351) (lf 927837191689322542) (lf 270351) (lf 270351)) (node (lf 1135012671898730652) (lf 95665565057068) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781927) (lf 14093639762) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 9002839860469435924516) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 93469628776486) (lf 1106053)) (node (lf 1564815) (lf 119859854393396) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151800) (lf 105559559241772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846266603) (lf 1004418177570586674) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 3293521) (lf 114361826410556) (lf 1006739467)) (node (lf 25841543503883) (lf 131954482479200) (lf 25841543503883) (lf 25841543503883)) (node (lf 129757137731724) (lf 8855301948771138011194) (lf 129757137731724) (lf 129757137731724)) (node (lf 1153054011731804368) (lf 8117233999950018412552) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 720655664502898824) (lf 3506557) (lf 8560199080687033729084) (lf 720655664502898824)) (node (lf 64324987412517) (lf 1080943083460100112) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248573974) (lf 1044909887320743944) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 103363488743436) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361555) (lf 819744752848519196) (lf 10537361555) (lf 10537361555)) (node (lf 32439015923739) (lf 85768349777948) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 1099000915631702052) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 8117477200926966628372) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3440943) (lf 846767993974652966) (lf 872488965)) (node (lf 12953329809) (lf 878307492936286266) (lf 12953329809) (lf 12953329809)) (node (lf 1459221259480481796) (lf 138546787385388) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 1044938474623066172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3277149) (lf 127556637229126) (lf 13624500363)) (node (lf 59927477723179) (lf 1080943082922508304) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 1080977167783559246) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 7674593206973476683784) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 734172510832263184) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 113254932512792) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1004418175020449804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 8707709956493916209164) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 95668450738220) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 837755299040804892) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1004403883382341674) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 7674611236765148987428) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 738671712145571973) (lf 3391803) (lf 7748434245155675324458) (lf 738671712145571973)) (node (lf 11074289796) (lf 981891934036115520) (lf 11074289796) (lf 11074289796)) (node (lf 1908873) (lf 102262634922036) (lf 1908873) (lf 1908873)) (node (lf 7584210991) (lf 1004418178912763974) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 3211625) (lf 129757136912476) (lf 9731940485)) (node (lf 11142328850567594819598) (lf 79170608922640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1974481) (lf 138546787582048) (lf 1974481) (lf 1974481)) (node (lf 13724936101522781798452) (lf 6936804508817045258248) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182728842672787832836) (lf 981891930814890000) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 138546787024920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 1004406080929234964) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527037) (lf 9002749779680795328532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 13087014956) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311901) (lf 1134992876326535196) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 12617244732) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 801730898189238308) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 127555295051826) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1080977173353726030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 119853210615860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 1099000919389798492) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11745222791) (lf 3277173) (lf 9003001997752602951730) (lf 11745222791)) (node (lf 133603213631667) (lf 9297996761853464100880) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810643) (lf 738665112055087112) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 6272631652368769122316) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100065692762246) (lf 113260637044760) (lf 100065692762246) (lf 100065692762246)) (node (lf 66524816023605) (lf 119853210615832) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450596896) (lf 11006631972) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974943) (lf 127553281785876) (lf 974943) (lf 974943))) (node (node (lf 778267) (lf 1080959579020197934) (lf 778267) (lf 778267)) (node (lf 516155) (lf 5771788332) (lf 516155) (lf 516155)) (node (lf 8121032807) (lf 15570108479) (lf 8121032807) (lf 8121032807)) (node (lf 3424537) (lf 8560136017098110894116) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 11140628518) (lf 1597573)) (node (lf 2214830105) (lf 131954482479156) (lf 2214830105) (lf 2214830105)) (node (lf 1597507) (lf 113255469662252) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 1099000916571226162) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3293523) (lf 129754989428796) (lf 2885902347)) (node (lf 90068884532266470469812234) (lf 138551552344160) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523106831) (lf 1135009369001230394) (lf 44535523106831) (lf 44535523106831)) (node (lf 8255348851) (lf 6936714436824497684488) (lf 8255348851) (lf 8255348851))) (node (node (lf 936836693155233928) (lf 3408255) (lf 8560235109484052758588) (lf 936836693155233928)) (node (lf 64325524332597) (lf 85765396856856) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278171) (lf 1099000913752653832) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315707) (lf 114358605185036) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 927831143905607708) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 783712100559470620) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 1004400584578973734) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 9003074038853966594068) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 8560226090190170095654) (lf 1409392645)) (node (lf 319523) (lf 981891933633462330) (lf 319523) (lf 319523)) (node (lf 12027664488512300269574) (lf 819750793317351470) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788191944845590572) (lf 122608834625604) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957888523) (lf 3440993) (lf 127556905664586) (lf 24740957888523)) (node (lf 59926403915789) (lf 702640710196887568) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434513) (lf 9298239990318203011150) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 101164197019656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 783715955024183312) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 8053424152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 1099000914021089292) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 6125057704176870785044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 100066497314860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 864776896805077020) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 1004418177033715754) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 103365099356196) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 8707709972986590625834) (lf 2617319431)) (node (lf 1368103) (lf 1080971125838446656) (lf 1368103) (lf 1368103)) (node (lf 50033081278475) (lf 105559559241780) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 1099000917913403462) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3309933) (lf 134156257230956) (lf 1171471)) (node (lf 131403384938639) (lf 1134986279256424464) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 122606552866852) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 8117414143935113560072) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182836931263069331460) (lf 1080971122617221136) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35737953558581) (lf 100063611633688) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 1004413777510744084) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131196) (lf 9002758786880050085908) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6936696433977169445004) (lf 13087211564) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570745373) (lf 85769960816668) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118569510) (lf 13288333382) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440913) (lf 8560090981101837107236) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3211591) (lf 12348588088) (lf 1122313)) (node (lf 3825524745) (lf 10939531350) (lf 3825524745) (lf 3825524745)) (node (lf 15906611403) (lf 8053850164) (lf 15906611403) (lf 15906611403)) (node (lf 13577380161132323242088) (lf 6051162634893771505672) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 3375481) (lf 8117414170323392626744) (lf 1187857)) (node (lf 1089973376620322978) (lf 864770301345923088) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832787605) (lf 12818907144) (lf 14832787605) (lf 14832787605)) (node (lf 66528306077753) (lf 738667309266403340) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759285257) (lf 119859854393368) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 131948912312344) (lf 4362543129) (lf 4362543129)) (node (lf 876647) (lf 1004406082002976804) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 6936777493816350752788) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 1135014320159031342) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 8053489708) (lf 1564859) (lf 1564859)) (node (lf 16175145191) (lf 15838576703) (lf 16175145191) (lf 16175145191)) (node (lf 3244315) (lf 1062939679261229092) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 9002947946860493013028) (lf 90117)) (node (lf 1826977) (lf 113254932578339) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601592) (lf 864793387331960876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255283307) (lf 16376389748) (lf 8255283307) (lf 8255283307))) (node (node (lf 1677795333) (lf 3342667) (lf 120958627840056) (lf 1677795333)) (node (lf 7046733833) (lf 119857706958938) (lf 7046733833) (lf 7046733833)) (node (lf 15906513037) (lf 9297996782744185028662) (lf 15906513037) (lf 15906513037)) (node (lf 141303419347177) (lf 8117197971152999383048) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10035389081661512728584) (lf 3187075) (lf 8560280143281303289912) (lf 10035389081661512728584)) (node (lf 31339638579237) (lf 79171280355344) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482261) (lf 1004406080123928584) (lf 16443482261) (lf 16443482261)) (node (lf 2056315) (lf 8560036924712169029644) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 138551552344088) (lf 1269787) (lf 1269787)) (node (lf 12886417590) (lf 783712100156801052) (lf 12886417590) (lf 12886417590)) (node (lf 876579) (lf 1004417077119418404) (lf 876579) (lf 876579)) (node (lf 2056431) (lf 9002812830075578630164) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1204363) (lf 3162411) (lf 120957419880486) (lf 1204363)) (node (lf 4362346521) (lf 138549404860468) (lf 4362346521) (lf 4362346521)) (node (lf 1630403) (lf 6443155500) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 1004417078461595704) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3539287) (lf 14093533252) (lf 10403029131)) (node (lf 1053937981793255562) (lf 702640708586242064) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405666967755) (lf 105561170116672) (lf 131405666967755) (lf 131405666967755)) (node (lf 8255332403) (lf 9002749773083725561864) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 10939293740) (lf 9003074060844199149628) (lf 3422724115)) (node (lf 64325524299813) (lf 1080949679992307736) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 9396019212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 134149814779916) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 89620667432988) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 981870486713958428) (lf 138001394393243) (lf 138001394393243)) (node (lf 8929278100447367282850) (lf 1004418176765280294) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 6936723459416915230756) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 108863060230186) (lf 4630814725)) (node (lf 1400995) (lf 1135009371618508858) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 1135002771931267118) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 127550328922180) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997286160605194) (lf 3162467) (lf 127557308317776) (lf 9887652997286160605194)) (node (lf 11068532865973856010252) (lf 702640714760290320) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1513271053890756624) (lf 1080983764853325914) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 68727597867109) (lf 114358336749576) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15944596496403) (lf 878307490117713936) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 100059182432280) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567305453124927516) (lf 1004396185324437524) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067245757) (lf 738671707312914452) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572230797) (lf 113260637044780) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 8043708243428550230044) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676901) (lf 1062972119015325738) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 115459727441956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 103366038880306) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 113262784593998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 113256140750900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 1004418179583852624) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3408241) (lf 8117414167024857743410) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 79170608988176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668972421186) (lf 14965833791) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147447) (lf 8560226073697495678984) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910035) (lf 107212852920344) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558553) (lf 1080969471201902616) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 1062930883168428052) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 103364025614356) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615890572) (lf 837765199141748782) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105565801365660) (lf 95661001654316) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040911047) (lf 13960208464) (lf 16040911047) (lf 16040911047)) (node (lf 3490067) (lf 8117396144929766834212) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 8707908128071660404772) (lf 155659)) (node (lf 1826971) (lf 10939449396) (lf 1826971) (lf 1826971)) (node (lf 106115557171361) (lf 1135009369000722476) (lf 106115557171361) (lf 106115557171361)) (node (lf 8255266891) (lf 1004411580500721714) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731907717) (lf 3490127) (lf 12617023548) (lf 9731907717)) (node (lf 1333122668064702472) (lf 1135026963804553306) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 129756332376204) (lf 1080963974181027894) (lf 129756332376204) (lf 129756332376204)) (node (lf 1153054011731837160) (lf 81372987424776) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 88520417976457) (lf 3416479) (lf 1044938474622844988) (lf 88520417976457)) (node (lf 33538661834773) (lf 1080943082923098128) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672326) (lf 1004413776705437704) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615675) (lf 7674611223571009454092) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107127819) (lf 878297595318222876) (lf 6107127819) (lf 6107127819)) (node (lf 1573049) (lf 927827290380140572) (lf 1573049) (lf 1573049)) (node (lf 1990885) (lf 1044925280483532836) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 990873288056537108) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597587) (lf 3506477) (lf 9002812839971183280166) (lf 1597587)) (node (lf 6510092321) (lf 981884785264377910) (lf 6510092321) (lf 6510092321)) (node (lf 178125514752004) (lf 1135026961187029036) (lf 178125514752004) (lf 178125514752004)) (node (lf 62129722662957) (lf 1004411581171810364) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13624270987) (lf 3490139) (lf 16375513156) (lf 13624270987)) (node (lf 24741897609229) (lf 864770297587499024) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 113256140816462) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 747672309497905160) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 10939531331) (lf 9003074085033454960744) (lf 82814444134824463330082835)) (node (lf 93091568025198314593337364) (lf 3490021400) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003407855819) (lf 122604942295052) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558109) (lf 846753700323491852) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51129505521677) (lf 107212853674012) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227824150620029082) (lf 1134992876326256668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258181) (lf 11409023018) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 93469494558756) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 127554758180906) (lf 10000375941)) (node (lf 3020201989) (lf 105564055715904) (lf 3020201989) (lf 3020201989)) (node (lf 15637995657) (lf 100063611633716) (lf 15637995657) (lf 15637995657)) (node (lf 1135039063399416036) (lf 1004413780866187334) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731940491) (lf 3424615) (lf 129756465823826) (lf 9731940491)) (node (lf 61026049777679) (lf 837748699420786704) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948559) (lf 1135026961187274842) (lf 16174948559) (lf 16174948559)) (node (lf 13724936103172250681444) (lf 129751499767816) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 29139004497941) (lf 89619862044688) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 6442876952) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853149) (lf 1004400583371014164) (lf 14832853149) (lf 14832853149)) (node (lf 141304224653501) (lf 7748371182666264117268) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 119857706909740) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 9298086840443081441308) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449944167) (lf 12348547128) (lf 7449944167) (lf 7449944167)) (node (lf 3358987) (lf 134151425392676) (lf 3358987) (lf 3358987)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 114361155321906) (lf 13355786375)) (node (lf 1035927981531652258) (lf 113262784675918) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15772377291) (lf 6443155508) (lf 15772377291) (lf 15772377291)) (node (lf 1974385) (lf 1062964968028889170) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3506545) (lf 9002902918560800620594) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 1134986279256490000) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698569875) (lf 1004379691844468744) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 666609715228344332) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 10939170840) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136281) (lf 1080977167783411736) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695248) (lf 1004396186398179364) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007727) (lf 114359142055956) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 107214061355054) (lf 778273) (lf 778273)) (node (lf 138551150198940) (lf 102258474123308) (lf 138551150198940) (lf 138551150198940)) (node (lf 15503777959) (lf 14966997074) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 846766894463025188) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 97867675353126) (lf 1138821)) (node (lf 1826959) (lf 10939531316) (lf 1826959) (lf 1826959)) (node (lf 9445602264933595545760) (lf 1080969471201902636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726091) (lf 1044932977064927282) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 3162451) (lf 115461338054716) (lf 2885787659)) (node (lf 58827026571307) (lf 10939727968) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695823) (lf 9298023806540972556346) (lf 1695823) (lf 1695823)) (node (lf 1153054011597586640) (lf 6125057697579801018376) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7674566190327676371080) (lf 3539325) (lf 9002920938456868274236) (lf 7674566190327676371080)) (node (lf 64324987412501) (lf 9298239956233342550032) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 1062924286098661384) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 9395798028) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361547) (lf 837759151358033948) (lf 10537361547) (lf 10537361547)) (node (lf 67623924949035) (lf 1080949679992438812) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 1004396186532397094) (lf 1990887) (lf 1990887)) (node (lf 1827007) (lf 8117504222524730900500) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 7674692302657953431590) (lf 1409359877)) (node (lf 105563922071696) (lf 927843788759089210) (lf 105563922071696) (lf 105563922071696)) (node (lf 1630279) (lf 131949449314348) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630956) (lf 1062952873400983612) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3318163) (lf 129755660517446) (lf 1155085)) (node (lf 59926403964941) (lf 79172890460176) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712209) (lf 113257751511118) (lf 1712209) (lf 1712209)) (node (lf 16846315731) (lf 8560036922513145774088) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 878287698908119056) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 119852807585816) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 1044912086343999500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 9002857861673805905932) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 107214061027372) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 8855274910680699322396) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 122606955561002) (lf 7315693605) (lf 7315693605)) (node (lf 141304157569216) (lf 8117333094534983532580) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1105927) (lf 3440955) (lf 6936804527508742930474) (lf 1105927)) (node (lf 15302172834) (lf 105564055797824) (lf 15302172834) (lf 15302172834)) (node (lf 127557309087880) (lf 1135009369000722484) (lf 127557309087880) (lf 127557309087880)) (node (lf 7449731119) (lf 990900776048754758) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279629) (lf 3309929) (lf 134155183489116) (lf 10537279629)) (node (lf 96218744414351) (lf 79171280011280) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712273) (lf 1135039055815180400) (lf 1712273) (lf 1712273)) (node (lf 13724936103172250566708) (lf 8117396129536604045320) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931263069331474) (lf 89619862126608) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 9076653869361651826838) (lf 864791188308672536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072797) (lf 122605479165972) (lf 2072797) (lf 2072797)) (node (lf 139104664395965) (lf 91269397528596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572181645) (lf 131952334995500) (lf 121506572181645) (lf 121506572181645)) (node (lf 33538661785629) (lf 8855419025868775440412) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449927719) (lf 14966816828) (lf 7449927719) (lf 7449927719)) (node (lf 3326221) (lf 7305712384087305895972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 129754318340146) (lf 13355901063)) (node (lf 3825524773) (lf 113262784872526) (lf 3825524773) (lf 3825524773)) (node (lf 14832771275) (lf 1080983764853276724) (lf 14832771275) (lf 14832771275)) (node (lf 62129722695761) (lf 1062977062656868447) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 3309941) (lf 9003056040948131495986) (lf 13892706439)) (node (lf 133602945163411) (lf 7600923328666862616592) (lf 133602945163411) (lf 133602945163411)) (node (lf 2007251) (lf 1004392885984198664) (lf 2007251) (lf 2007251)) (node (lf 66528440295481) (lf 90169349013516) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13745439023113) (lf 113262784528408) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 1080983764853276696) (lf 3825639449) (lf 3825639449)) (node (lf 843877) (lf 14966620196) (lf 843877) (lf 843877)) (node (lf 909407) (lf 129752305074196) (lf 909407) (lf 909407))) (node (node (lf 778263) (lf 95668451344430) (lf 778263) (lf 778263)) (node (lf 516151) (lf 119852807651372) (lf 516151) (lf 516151)) (node (lf 8121032805) (lf 15570821224) (lf 8121032805) (lf 8121032805)) (node (lf 3473689) (lf 8707709969688055742500) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 108862791794726) (lf 1138823)) (node (lf 2214830097) (lf 8053489699) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 981897974504865836) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 1004406083345154104) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033385995) (lf 3342675) (lf 134153036005436) (lf 5033385995)) (node (lf 102816082649227) (lf 131954482544752) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028197556295) (lf 927847082797678656) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 738665110243147784) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155217544) (lf 3441023) (lf 9002956967253887303740) (lf 936836693155217544)) (node (lf 31339638464533) (lf 864776894657298456) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626206978123) (lf 738667311078342668) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 115458116829196) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111123) (lf 927848736091652124) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648923) (lf 837755296490618908) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 1004403883113906214) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 6272640672762163413028) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 97867943788586) (lf 2483134469)) (node (lf 352291) (lf 102265520914490) (lf 352291) (lf 352291)) (node (lf 12027736546106338197510) (lf 95665565106222) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314358828) (lf 122609103093828) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740957921293) (lf 3473761) (lf 129755928952906) (lf 24740957921293)) (node (lf 59927477723149) (lf 7600761199080276983824) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192721) (lf 119853210615894) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 103363220307976) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 89619861766160) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 138546786959384) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 1004392886789505044) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 90169885884436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 102265520603180) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 8855301932278463594524) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906709733) (lf 990885382885965866) (lf 15906709733) (lf 15906709733)) (node (lf 3227907) (lf 11006410788) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 9002857878166480322602) (lf 4764803079)) (node (lf 3691372583) (lf 105564055994432) (lf 3691372583) (lf 3691372583)) (node (lf 12175328519692063694914) (lf 1080969471201902644) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194319) (lf 1004418179181199434) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3342701) (lf 6936804531906789441586) (lf 3154255887)) (node (lf 855780147877691534) (lf 819734300642934800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 63228026216531) (lf 122606687084582) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 8560136001704948105224) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 89619862323216) (lf 10537312403) (lf 10537312403)) (node (lf 3825655861) (lf 102261024309272) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1004417076045676564) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 93468420816916) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117288054694580748428) (lf 138549404860460) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 1134992876326617116) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040927463) (lf 14966898758) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 9002812838871671652388) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13745036271623) (lf 3162443) (lf 108863999754296) (lf 13745036271623)) (node (lf 7046897703) (lf 13087014998) (lf 7046897703) (lf 7046897703)) (node (lf 14832722061) (lf 138546787385396) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132323242064) (lf 6124949611188743929864) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9346855575561) (lf 3424633) (lf 8560136028093227171896) (lf 9346855575561)) (node (lf 1089971177395601554) (lf 927820693847523344) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16443400341) (lf 9127583752) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710259515448) (lf 7674584201973245181964) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598996) (lf 10939531288) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 8053850136) (lf 8120705081) (lf 8120705081)) (node (lf 942183) (lf 122606552907812) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 801722102096216084) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 102265520603188) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 138546787024940) (lf 1564855) (lf 1564855)) (node (lf 16175145189) (lf 15838576735) (lf 16175145189) (lf 16175145189)) (node (lf 3375389) (lf 1098968476817063972) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 8560280132286187012132) (lf 155653)) (node (lf 1269911) (lf 113260637044788) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 927843783054671916) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742795) (lf 1004403883919212594) (lf 7315742795) (lf 7315742795))) (node (node (lf 1677860873) (lf 3359055) (lf 127555697705016) (lf 1677860873)) (node (lf 7046897673) (lf 119859854442586) (lf 7046897673) (lf 7046897673)) (node (lf 15906611341) (lf 7600923349557583544374) (lf 15906611341) (lf 15906611341)) (node (lf 132507057856721) (lf 8559919828922833928200) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389081661512712200) (lf 3219847) (lf 8707854095871248138296) (lf 10035389081661512712200)) (node (lf 31339638579221) (lf 1134986279256768528) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184259220) (lf 122604673859592) (lf 134155184259220) (lf 134155184259220)) (node (lf 8389615731) (lf 93467883945996) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946378251) (lf 89620667007004) (lf 1946378251) (lf 1946378251)) (node (lf 12886417590) (lf 85765396987932) (lf 12886417590) (lf 12886417590)) (node (lf 106994141370981130044981282) (lf 945846088077295652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056415) (lf 7674692292762348781588) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335435) (lf 3244331) (lf 127554489745446) (lf 1335435)) (node (lf 6509830169) (lf 138551552344116) (lf 6509830169) (lf 6509830169)) (node (lf 1663171) (lf 131948912230444) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 1004418177973239864) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3359067) (lf 14764703812) (lf 11476770955)) (node (lf 1053944578863022218) (lf 79167790186512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858300559) (lf 1080969471739166784) (lf 114912858300559) (lf 114912858300559)) (node (lf 7718199347) (lf 91268592222216) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 13086654499) (lf 1062977062656868420) (lf 5570207763)) (node (lf 64325524299797) (lf 85769960259608) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 14966423564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084845) (lf 6936777489418304241676) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 107212853477404) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 85768349843484) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 1004423674323501094) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 7674593222366639472676) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 114360618450986) (lf 9463472261)) (node (lf 1466531) (lf 1135014320964337722) (lf 1466531) (lf 1466531)) (node (lf 1712327) (lf 864791188308672564) (lf 1712327) (lf 1712327)) (node (lf 16175177957) (lf 129749620613188) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652997285959254020) (lf 3260771) (lf 129756331606096) (lf 9887652997285959254020)) (node (lf 1433647) (lf 9297861653864642740240) (lf 1433647) (lf 1433647)) (node (lf 1712335) (lf 119854821277786) (lf 1712335) (lf 1712335)) (node (lf 68727597867061) (lf 115457848393736) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29138736029715) (lf 927820693310300176) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802102669463) (lf 102258474123288) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567320846287716380) (lf 9932890132) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067180221) (lf 7305649324896429572116) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730843) (lf 113262784528428) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 927827291588378652) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 1099000916034355242) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 120957285662756) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 11945934898) (lf 9597689991)) (node (lf 100617059360903) (lf 981897979403911246) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698537163) (lf 1080977167783411764) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 1099000918584492112) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3441009) (lf 8560136024794692288562) (lf 9731956875)) (node (lf 32439284441139) (lf 79171280076816) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512451469747699730) (lf 122608834625599) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896983) (lf 6051198665889813790732) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691192343) (lf 10939105304) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 105561169854488) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 1062972117538930708) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 9932668948) (lf 1056887) (lf 1056887))) (node (node (lf 270363) (lf 864786796906020910) (lf 270363) (lf 270363)) (node (lf 138551351550138) (lf 927837185984806956) (lf 138551351550138) (lf 138551351550138)) (node (lf 16040911015) (lf 13959422032) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 8560118002699601379364) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286739) (lf 3473695) (lf 9003056033251550101540) (lf 286739)) (node (lf 1237135) (lf 13086933044) (lf 1237135) (lf 1237135)) (node (lf 141300197728441) (lf 927847081589604396) (lf 141300197728441) (lf 141300197728441)) (node (lf 7181262891) (lf 1004413779524010034) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174032212100) (lf 3211601) (lf 108864268189756) (lf 79174032212100)) (node (lf 1400875) (lf 1135026965952036954) (lf 1400875) (lf 1400875)) (node (lf 1062970472298791052) (lf 7600923351756606799930) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1085498367919587536) (lf 6936642379230459625480) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114908697043081) (lf 3441021) (lf 1098981670956597308) (lf 114908697043081)) (node (lf 64325524299827) (lf 79172891050000) (lf 64325524299827) (lf 64325524299827)) (node (lf 12617996332616565440534) (lf 945830694914506760) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255135803) (lf 97865930522636) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 89620667072540) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 85767678689308) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 1062939679261450276) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 1098959680724041748) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 6936804525309719674918) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 1135007172595253302) (lf 10805813393) (lf 10805813393)) (node (lf 1459221259480481796) (lf 131948912312364) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930605) (lf 1004413780195098684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 3539291) (lf 114362497499206) (lf 11476885643)) (node (lf 59926403964965) (lf 927820693310210064) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 1135020364117229646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 7305658325498614562824) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 89619861536784) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 100059182366744) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956933029675210) (lf 1004411577950584844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889492573) (lf 7674692288364302270476) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537050976269) (lf 1134996726765027356) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 7084387479601361141788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258149) (lf 12819185706) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 6789167521225479897124) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 129753781469226) (lf 11074117765)) (node (lf 6778363941) (lf 107215269314624) (lf 6778363941) (lf 6778363941)) (node (lf 1908945) (lf 864793387331960884) (lf 1908945) (lf 1908945)) (node (lf 1957999) (lf 1004417079401119814) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 3506535) (lf 134154512400466) (lf 10537246859)) (node (lf 11142328850567594852390) (lf 864770297587662864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027448465) (lf 131949449314400) (lf 14027448465) (lf 14027448465)) (node (lf 13724936103172250681396) (lf 134149546344456) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 29138736029701) (lf 107212048089104) (lf 29138736029701) (lf 29138736029701)) (node (lf 7010591510958326464662) (lf 131948911951896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 828743701672427540) (lf 16980353243) (lf 16980353243)) (node (lf 141304224522429) (lf 8117306064141126238228) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682637) (lf 119859854393388) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221912093) (lf 85768350122012) (lf 35738221912093) (lf 35738221912093)) (node (lf 7986815079) (lf 12819300408) (lf 7986815079) (lf 7986815079)) (node (lf 3440907) (lf 6789203550022498926628) (lf 3440907) (lf 3440907)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 115460666966066) (lf 11208351879)) (node (lf 1035923583015338118) (lf 1080977167783411747) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504331) (lf 131948912230452) (lf 14698504331) (lf 14698504331)) (node (lf 62129856946281) (lf 1062972121699680338) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 3539313) (lf 9002947954557074407474) (lf 11745222795)) (node (lf 92487031319406406267060242) (lf 819734305072136208) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16309182611) (lf 666607518017028104) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259766) (lf 7674512144379207122956) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12282159251) (lf 13086654488) (lf 12282159251) (lf 12282159251)) (node (lf 4362543157) (lf 113257751363608) (lf 4362543157) (lf 4362543157)) (node (lf 12987084341976450695200) (lf 11006369828) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 115458653700116) (lf 1007711) (lf 1007711))) (node (node (lf 221207) (lf 981880387217866798) (lf 221207) (lf 221207)) (node (lf 138551351550108) (lf 105557411659820) (lf 138551351550108) (lf 138551351550108)) (node (lf 1908841) (lf 14764728412) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 7674692301558441803812) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 101166210285606) (lf 1204357)) (node (lf 8191210140627507527822) (lf 13087014964) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1153027620231151776) (lf 105561169854508) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906726059) (lf 1062947375842844722) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033271307) (lf 3227987) (lf 120958896275516) (lf 5033271307)) (node (lf 90068884532267570048622626) (lf 13087211616) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535523139655) (lf 1135009369001033786) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 90169080578056) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 3359103) (lf 8117504244514963456060) (lf 936828446616682632)) (node (lf 33538930286629) (lf 1134986279257047056) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278219) (lf 1062972116733624328) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 108861046964236) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550643867) (lf 864780749122306076) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 85769960390684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 12819152934) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 9002947938064399990804) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 8117414160427787976742) (lf 2483101701)) (node (lf 1335331) (lf 102265520832570) (lf 1335331) (lf 1335331)) (node (lf 47834057990151) (lf 1135039055815114796) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429734148749317144620) (lf 1062972120223285308) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 15944059559947) (lf 3375457) (lf 134153707094086) (lf 15944059559947)) (node (lf 33538124849165) (lf 1134986279256260624) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192783) (lf 1135020364117311566) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 93467615510536) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 89619861700624) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 6442811416) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 1062926485121916940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 8117504218126684389388) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85835946946058649289785356) (lf 10939170860) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 1004411579963850794) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 97867541135396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3473723) (lf 8707691958588081111082) (lf 1006706695)) (node (lf 125355399856260) (lf 107215269396544) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663051) (lf 927847081589604404) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 1004423676470984774) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537246853) (lf 3178861) (lf 129757942218856) (lf 10537246853)) (node (lf 131403384971431) (lf 1080943082922672144) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948497) (lf 122604673818632) (lf 16174948497) (lf 16174948497)) (node (lf 16980549875) (lf 8560117987306438590472) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182836929063844724740) (lf 107212048171024) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 100062001020952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 891794096455729172) (lf 1810589) (lf 1810589)) (node (lf 139104127525053) (lf 6567788569145960087572) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 131954482479148) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810925) (lf 981870488727535644) (lf 68723570810925) (lf 68723570810925)) (node (lf 7986798663) (lf 778308) (lf 7986798663) (lf 7986798663)) (node (lf 3375377) (lf 7674647265562168016932) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 134152364916786) (lf 13356032135)) (node (lf 2617548809) (lf 1135020366734786638) (lf 2617548809) (lf 2617548809)) (node (lf 15906513099) (lf 119854821228596) (lf 15906513099) (lf 15906513099)) (node (lf 70926084186193) (lf 1099008066416705644) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13892968591) (lf 3342709) (lf 846777889579302968) (lf 13892968591)) (node (lf 133603213598867) (lf 864770299735310352) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728661) (lf 1004393985495842824) (lf 1728661) (lf 1728661)) (node (lf 70926621122665) (lf 6789140486433576091660) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 18143619751945) (lf 10939449368) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639541) (lf 119854821228568) (lf 8120639541) (lf 8120639541)) (node (lf 876645) (lf 1004400584444756004) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 134150351650836) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 516111) (lf 107214061633582) (lf 516111) (lf 516111)) (node (lf 516143) (lf 6442876972) (lf 516143) (lf 516143)) (node (lf 8121098345) (lf 15570108511) (lf 8121098345) (lf 8121098345)) (node (lf 3490073) (lf 9002857874867945439268) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 111061815083046) (lf 1204359)) (node (lf 4362346525) (lf 10939727924) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 113256140750892) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 122607895085112) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3359063) (lf 13288128580) (lf 5033517067)) (node (lf 129205167055019) (lf 1135039058432458864) (lf 129205167055019) (lf 129205167055019)) (node (lf 43435743043599) (lf 8855365002464456196160) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 7453223270889304653832) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 3506559) (lf 8560280145480326545468) (lf 1204243)) (node (lf 64325255864357) (lf 927827290380009496) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626072694859) (lf 1004392886252634124) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 120955675049996) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 107212853395484) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 864776894657495068) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 122606687125542) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 91270471270436) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 101166478721066) (lf 4630618117)) (node (lf 417827) (lf 1080966176089964602) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 1135002771930906670) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091627) (lf 122609505796164) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 134153975529546) (lf 80999653353768227677749252)) (node (lf 11068316684945203691532) (lf 702640712478588944) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1513271053890756686) (lf 8053850198) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727597867123) (lf 9127362568) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 107212047810576) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 95661001654296) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 747678908379611156) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 6567779561946705330196) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86322065875085) (lf 107214866432044) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 864776898415689756) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 1004423674591936554) (lf 16443580645) (lf 16443580645)) (node (lf 3260675) (lf 108862657576996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 8707800044979138199594) (lf 2617368583)) (node (lf 3154436103) (lf 107215269593152) (lf 3154436103) (lf 3154436103)) (node (lf 12175256455500754599946) (lf 105561169854516) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194287) (lf 1044946171204460618) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3211631) (lf 828760192534904882) (lf 5301739535)) (node (lf 1071961176664260774) (lf 837748699420852240) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 50033618214931) (lf 1826879) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147507) (lf 9002857859474782650376) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312389) (lf 107212048367632) (lf 10537312389) (lf 10537312389)) (node (lf 31339772813337) (lf 1135009369000722456) (lf 31339772813337) (lf 31339772813337)) (node (lf 794719) (lf 1004418175557320724) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 8117333085738890510356) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615939732) (lf 138551552344108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 1080949680529866780) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577798375) (lf 13556768842) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 6936804524210208047140) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1140924423) (lf 3195211) (lf 111063023042616) (lf 1140924423)) (node (lf 7046750217) (lf 131954482479190) (lf 7046750217) (lf 7046750217)) (node (lf 15906463885) (lf 131949449314356) (lf 15906463885) (lf 15906463885)) (node (lf 13577380161132323209296) (lf 76974940848136) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44531361882121) (lf 3449251) (lf 8707709980683172020280) (lf 44531361882121)) (node (lf 1089973376418857106) (lf 927820694518611984) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2007261) (lf 14966390792) (lf 2007261) (lf 2007261)) (node (lf 13872496543863466164280) (lf 8560027917512914272268) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428896601853558792) (lf 13087014936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524816023577) (lf 138546787385368) (lf 66524816023577) (lf 66524816023577)) (node (lf 843843) (lf 1004411579561197604) (lf 843843) (lf 843843)) (node (lf 2105567) (lf 7305712375291212873748) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 107214866432052) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 864791188308672556) (lf 1564847) (lf 1564847)) (node (lf 131957033582820) (lf 15839518828) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391773) (lf 9002902910864219226148) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 8707854084876131860516) (lf 90119)) (node (lf 1269903) (lf 113262784528436) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 102261024309292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742763) (lf 1004406082942500914) (lf 7315742763) (lf 7315742763))) (node (node (lf 9739988966106397196292) (lf 3440975) (lf 129754720993336) (lf 9739988966106397196292)) (node (lf 1333096278577676296) (lf 1080983770423492698) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 129757137731786) (lf 864791192066850870) (lf 129757137731786) (lf 129757137731786)) (node (lf 141303419314385) (lf 6051198663690790535176) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 79724190736521) (lf 3375485) (lf 9003002001051137835064) (lf 79724190736521)) (node (lf 64325255864371) (lf 981863890047156240) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 1004411577682149384) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615723) (lf 6789167508031340363788) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959660571) (lf 107212853051420) (lf 3959660571) (lf 3959660571)) (node (lf 1515702) (lf 837755296490553372) (lf 1515702) (lf 1515702)) (node (lf 1892581) (lf 1004418176631062564) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 8707709960891962720276) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597579) (lf 3326251) (lf 129753513033766) (lf 1597579)) (node (lf 4362346513) (lf 837769597188259894) (lf 4362346513) (lf 4362346513)) (node (lf 1728707) (lf 119853210615852) (lf 1728707) (lf 1728707)) (node (lf 62129722712109) (lf 1062972119954849848) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624254603) (lf 3391835) (lf 15570108484) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 79168327057424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 1135012667536113728) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 6789149491433807593480) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 10939293748) (lf 1099005860212703300) (lf 3422773267)) (node (lf 64324987297813) (lf 1134992876326060056) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 1004400582834143244) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019293) (lf 7748434228663000907788) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15944730714125) (lf 1080953531236483100) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010609527555859234970) (lf 1080949679992504348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315726437) (lf 1062972118746890278) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 8560036937906308562980) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 115460130095146) (lf 10000343173)) (node (lf 1351717) (lf 927847087293972544) (lf 1351717) (lf 1351717)) (node (lf 1908935) (lf 100062001020980) (lf 1908935) (lf 1908935)) (node (lf 16980517101) (lf 129757338239044) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997286160605188) (lf 3309923) (lf 134154378182736) (lf 9887652997286160605188)) (node (lf 25841409253391) (lf 783705503087034384) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948559) (lf 1135026961187078234) (lf 16174948559) (lf 16174948559)) (node (lf 66528306044981) (lf 120955406614536) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 29139004465171) (lf 927831143100301328) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 105557411659800) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810651) (lf 14966489108) (lf 1810651) (lf 1810651)) (node (lf 141304224719085) (lf 7453223277486374420500) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 10939449388) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977645) (lf 8855364982673246896156) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008067021611172) (lf 11945893938) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3211529) (lf 127554355527716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 108863597101106) (lf 10134560903)) (node (lf 127005875364007) (lf 981897981551394894) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772278987) (lf 113257751363636) (lf 15772278987) (lf 15772278987)) (node (lf 16040714415) (lf 1004423677276291154) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3457393) (lf 9002857882564526833714) (lf 9731956871)) (node (lf 92487031319406406334308386) (lf 1080943082922737680) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470512453668770955282) (lf 122609505796159) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986667575) (lf 81373255860236) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 13086588952) (lf 5838675991) (lf 5838675991)) (node (lf 3825655833) (lf 1135012667535654936) (lf 3825655833) (lf 3825655833)) (node (lf 1827023) (lf 1099000914557960212) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 108861583835156) (lf 1056863) (lf 1056863))) (node (node (lf 270359) (lf 878307492130979886) (lf 270359) (lf 270359)) (node (lf 1135012671898730652) (lf 95663954444332) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 14966980688) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 8707691955289546227748) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 9003074047650059616292) (lf 77978150488493595035746308)) (node (lf 1826967) (lf 119857706909748) (lf 1826967) (lf 1826967)) (node (lf 869299194305118368) (lf 105558888153132) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040960235) (lf 1004417078058942514) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3244369) (lf 111063291478076) (lf 1138699)) (node (lf 32438747504683) (lf 131952334995552) (lf 32438747504683) (lf 32438747504683)) (node (lf 129757137682572) (lf 864793389479493690) (lf 129757137682572) (lf 129757137682572)) (node (lf 1153054011731837136) (lf 666607516205088776) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114909770817677) (lf 3473789) (lf 9002902924058358759484) (lf 114909770817677)) (node (lf 29140480991253) (lf 1134986279256850448) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672278) (lf 1004418174752014344) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 101164465455116) (lf 16980599027) (lf 16980599027))) (node (node (lf 85232590957988797898440714) (lf 107212853116956) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064487979) (lf 981870486713892892) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 1062972118612672548) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 9002902902068126203924) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3408175) (lf 8560118003799113007142) (lf 1089541)) (node (lf 12953329821) (lf 864793393975787578) (lf 12953329821) (lf 12953329821)) (node (lf 1459221259480481796) (lf 8053850156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68726792429613) (lf 1004418178241675324) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624369291) (lf 3244381) (lf 120959567364166) (lf 13624369291)) (node (lf 33538124898317) (lf 79171279847440) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125265038) (lf 981897974907617358) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880275) (lf 7453232278088559411208) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 107212047581200) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 105557411594264) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191345281055680184474) (lf 945832893937762316) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 8117414146134136815628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 1135014318951071772) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 7600896313666168111132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 14966669354) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 6936741473815424745508) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 134151828045866) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 981890282822516800) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1712265) (lf 1080966172666970164) (lf 1712265) (lf 1712265)) (node (lf 7584211023) (lf 945864779774967878) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720901) (lf 3539303) (lf 127558113624156) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 927820693310373904) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 132505178595473) (lf 1135039055815114848) (lf 132505178595473) (lf 132505178595473)) (node (lf 13724918087124272316468) (lf 9002812823478508863496) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 29139004465157) (lf 981874338628845584) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 8053489688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 1004403881905946644) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 8560027921910960783380) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719763613) (lf 10939531308) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311917) (lf 1080949679992782876) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 14966784056) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 6936777502612443775012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 120958225186866) (lf 13355835527)) (node (lf 1035927981061849222) (lf 1080977171206242382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 8053768244) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946257) (lf 1099000918718709842) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13892706443) (lf 3178869) (lf 8707809056576439468082) (lf 13892706443)) (node (lf 102816619585683) (lf 8855274904083629555728) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 1004384089891045384) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440393833) (lf 6125057699778824273932) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 107215269134360) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 1135020364117164056) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471084095471648) (lf 12819136548) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 120956211920916) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 95668451147822) (lf 221199) (lf 221199)) (node (lf 532543) (lf 113254932578348) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 14967079004) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 8117414159328276348964) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 103365233573926) (lf 1335429)) (node (lf 1318945) (lf 131952334995508) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119008) (lf 1135012667535654956) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 1062972119552196658) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3277139) (lf 127555966140476) (lf 2885804043)) (node (lf 90068884478223274941366282) (lf 138549404860512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806791) (lf 9298239979323086733370) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986913395) (lf 6789140484234552836104) (lf 7986913395) (lf 7986913395))) (node (node (lf 936836693155233932) (lf 3383707) (lf 9002947960054632546364) (lf 936836693155233932)) (node (lf 33538930286613) (lf 85764859985944) (lf 33538930286613) (lf 33538930286613)) (node (lf 67626206978131) (lf 1098953083654234120) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315739) (lf 111060070252556) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698127515) (lf 878307490923020316) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 1134992876326191132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 14966636582) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 9003056024455457079316) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3522863) (lf 8707709970787567370278) (lf 4630585349)) (node (lf 303139) (lf 981886984287633466) (lf 303139) (lf 303139)) (node (lf 12027736550504854511682) (lf 138546787581996) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314407980) (lf 1099000917242314812) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 24740152582155) (lf 3408225) (lf 114362765934666) (lf 24740152582155)) (node (lf 59927477723173) (lf 702640709660016656) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412305) (lf 1080977168320561230) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 97865662087176) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 107212047745040) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 131948911886360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1062972117002059788) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 8707800028486463782924) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 13086654508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 7600923335263932383260) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 909820589593149482) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 101166076067876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 8117414162626811232298) (lf 1543577607)) (node (lf 125355399856260) (lf 1080969474624847936) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979639883) (lf 981890277923356724) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 1062958370959122502) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 3244397) (lf 134155988795496) (lf 702640716170477700)) (node (lf 131403384971407) (lf 79172890624016) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948497) (lf 122605479125012) (lf 16174948497) (lf 16174948497)) (node (lf 16980549861) (lf 7674692286165279014920) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836931262867980292) (lf 1080953530431176720) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1515577) (lf 1080963973643681816) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 1004411578487455764) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 6936723450620822208532) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730829) (lf 10939727916) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 1080949679992864796) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 1826884) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 8117369123332002562084) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 103366441533496) (lf 7305658333200028598407)) (node (lf 7046750245) (lf 1135020368882270286) (lf 7046750245) (lf 7046750245)) (node (lf 14027415693) (lf 131948912312372) (lf 14027415693) (lf 14027415693)) (node (lf 111225898279995991999184976) (lf 5460866824533992112136) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7453331383668640809016) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 8855301925681393827856) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443482323) (lf 1004396184519131144) (lf 16443482323) (lf 16443482323)) (node (lf 70926621122617) (lf 6936714439023520940044) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 31338296188949) (lf 13086933016) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524279119897) (lf 1135026961187029016) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 1004403882979688484) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 6789203541226405904404) (lf 2105595) (lf 2105595))) (node (node (lf 778255) (lf 1135002774548742190) (lf 778255) (lf 778255)) (node (lf 1581247) (lf 131948911951916) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 15571083368) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522841) (lf 1044925280483311652) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 114360350015526) (lf 1335431)) (node (lf 6509830173) (lf 8053612596) (lf 6509830173) (lf 6509830173)) (node (lf 614467) (lf 1080977167783411756) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 1004411580903374904) (lf 15772246187) (lf 15772246187))) (node (node (lf 80396297311661228071944203) (lf 3424599) (lf 13556596804) (lf 80396297311661228071944203)) (node (lf 837765199679471754) (lf 1135039060579942512) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644900102929465358) (lf 927847084408291392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896979) (lf 7674584199774221926408) (lf 7986896979) (lf 7986896979))) (node (node (lf 1543675923) (lf 3539327) (lf 8707854098070271393852) (lf 1543675923)) (node (lf 64325255864341) (lf 981870486713761816) (lf 64325255864341) (lf 64325255864341)) (node (lf 50033349713947) (lf 1004396184787566604) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 127552744914956) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111115) (lf 981874339434151964) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 927827290380206108) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 1004411579695415334) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 6567788577942053109796) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 103365502009386) (lf 2483200005)) (node (lf 1351843) (lf 102265521111098) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 819750797746552878) (lf 15503843527) (lf 15503843527)) (node (lf 16175177963) (lf 122609640030276) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887580933094851559428) (lf 3514795) (lf 115462680232016) (lf 9887580933094851559428)) (node (lf 11068532865973856059428) (lf 702640713149677584) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1513262256791076880) (lf 138546787385430) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 66528306159669) (lf 108860778528776) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7748434236364146507923) (lf 837759150552727568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 819750793317302296) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 1004393986301149204) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 6789140490831622602772) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386186389) (lf 105564055535660) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 9298023790048298139676) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241445) (lf 1044928579018416170) (lf 15638241445) (lf 15638241445)) (node (lf 3285391) (lf 111061680865316) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 8707854088174666743850) (lf 4764852231)) (node (lf 6912598055) (lf 1135012670153392192) (lf 6912598055) (lf 6912598055)) (node (lf 12175328513094792527882) (lf 1135012667535654964) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943823) (lf 1062960569982378058) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3285391) (lf 9002839868166017318962) (lf 5301723147)) (node (lf 1071961176664260750) (lf 864770297587728400) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63227757748243) (lf 122607895044152) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147495) (lf 9002902895471056437256) (lf 8121147495) (lf 8121147495))) (node (node (lf 85771907383428) (lf 1134996725959720976) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136309) (lf 927847081589604376) (lf 66524279136309) (lf 66524279136309)) (node (lf 778331) (lf 1004423673115541524) (lf 778331) (lf 778331)) (node (lf 9335178535360133824700) (lf 97866467393556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939724) (lf 95668450787374) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 9298239962830412316700) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 14966931530) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 828752495953510436) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1677795335) (lf 3260747) (lf 114361557975096) (lf 1677795335)) (node (lf 3825508361) (lf 13087211606) (lf 3825508361) (lf 3825508361)) (node (lf 15906611409) (lf 1135039055815114804) (lf 15906611409) (lf 15906611409)) (node (lf 132507192107241) (lf 6936606350433440595976) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035172900632860393480) (lf 3506553) (lf 9002857885863061717048) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 927820696129224720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810581) (lf 1004400582565707784) (lf 1810581) (lf 1810581)) (node (lf 13872528070710259417144) (lf 6272640659568023879692) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345598984) (lf 131954482479128) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 131949449314328) (lf 8120639513) (lf 8120639513)) (node (lf 843811) (lf 909817291058266148) (lf 843811) (lf 843811)) (node (lf 2105535) (lf 7674647256766074994708) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 105564055535668) (lf 1319055) (lf 1319055)) (node (lf 1581121) (lf 100063611633708) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 16375513151) (lf 1925227) (lf 1925227)) (node (lf 3440925) (lf 8560226089090658467876) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p34749 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0610f88c1036e20164348804a4db08ac936527f8e2a0ea293ec29d07513a462ae85709d1b196432b85a29d0722e447dc8fd11f539de7468e83036206cc73b4e839d2206b4741527b8bc217f2746ce8d1cfe06bc76c527980d249de023808c885f106c0208143085e0ba493ac11b10d549ce3bc87810ead49c620d804102aa48b4217526f8f5a470492f85a2a4db15743d5856d24d7473c8a85269884a187c2d143ab87f20eaa933c04900d20232413c6070126161414b88c910b6209a744cea91d1206b473d5265803200840465263803a0232930c06904dd497e2f485e50f290ba611e82e8a4bb0aec779525b8e2a0eaa8e0c7ad238149663d78412a4af028c01681a3084e1094389854d0a59495685a90bd092a431a8b8c2410bc209aa416c67d22e220b2929c0db05a149462ac924c875b0fe41d6524f87f21c541d6524d832a077a925c61f01620a92924c7990d8a1ce2170c3fd05c1491e1fb822f081d095e11f85c504ad49167828f1105623c82921c2dd2483199433085a2988b08ec04982988f6f0acc3db44a388e2128c24843659d7203f4787436386b20d941b18c4506fa312a1b1c36306d631721b2c359169e2d0c1b28b46a47f013c0af523da03209f4853523b87f21aa435683ae885b00f421647b78b62181c20d823b012600f43db5239916621ca91bc5c50db11fa645987e8a46b0134128523386fe1b3a918c5c10ea21b62917c41b035e465c8df922d90ea1fae42d87eaa45716242c58720a2b317ac8ac47878f0e1e0c3c0826706aa083417152298f5e1d72913c65107ea036c16748e39212242c471522581d2045a911c3e124431ebc8b044078f3a0fbc11583cf080d487e328862d0cf548763cf8404a43715743d384bb0add48661189160a42f106c216c5b1085923462d788d0a42b046c3f252138846159c221411b920620e208ac11b03fe0452908c23f009e0952907c0eb0225483690685b70b6644a2906cff90b5e3fea905cfbb04ea4062904c13d09dd0cde1f983368f8f00dc21680870f8e21b2903c5bf22d547261f791c8a40b00dc2165203884601bc07a8442a4030cec8ac51ff805a458c1798350a3fb16fc8fdc04d22d547e642e91f7922e20b28fac2010422044a8f9cf3b04ea3d4a8f8c8b723df242c3fe51ed8cfa45c444251eb8e221c3c2d151e9846203a408c51e79f82479680f82751d85478e30b8668a3c309041365159848245628efc3f7082d47762de85fca3b707bc08051d98e2615443ae51d7884608c408c806f01d6110a8eac1890a49474e328867c895b159c07a84aca3a31c5c2748530a39f21948e6c8bf1179472e1188118a39308ac20451c7809645e401651c58e1a06341ca51c387f21c748e0c6570f29078e35b813d05f504460748231022107860f081fb03c546a62c291a90c7146fe189812302ad46f62eb806308791f1e48287c6a377197434751b986460adc12751b78e2a1e528dac7ad0ead46ce46b8814a363227448b87eca35f1cbc31c51ad90ee21aa214c41b085146ae2c291a991aa240c46151a7846e00ec15c824ea34b181431a4431883610c28d1c607056618d28d0c0d7037a071c10a519f873e08528cec42d0c72466e43788d791ee235a8ccc1cb0216035a411c3230e621b423dfc7bf11e21b423dbc29910461edc435843090f721ec481886aa32f16d40208430a32b1a0c33f8794a3271ad438f82fca32304940ab518f8b6e0c9c127518d843e07e42b68807122e22d28c5c4210d36049427347e791be1f9a8c4c1670dc205fc37f91878fea22fc47f5185898e460e32d868ea3031974170517f87e6059437183390dfe211c48b88f8a2fb1c4c298517b8b7e094a31dc0a501ad18de2f0834100e209ba2bac63b0aea18da349d17902bd1a36346877b0d2545e6097812d042945de11f8250895b199c2564fb387fa0b7a3b0c2b11f651d7e3af87770ec1451e1229146a2eb159c25651738eea19f448a9171922e23828b7c90310f521de3db8876a2db240c411487990f221f2468c7310c71225e3df88969103173c21d47b98f72234241dc7bf107521e63dc887885b70ff416d47c38f86220240ec9031039209647b8824a2d708fc12b51698dfe1b2a8b3c8bb0fb723a43ed5165845a033c0ed516382de05b4016516187ee10528afc713032e14c28aec0db0205456e34785bb0d21456603a826ea2af15942638465095945561ed822f082907d60fa81ef0e160e5c39d9153909e245c483515187de101a643c13105f52d4e05d80fe86b30d64643837706be2d4a643c359190e0d745b2435986e20d641b78b58a29f3c1415c904ca29b3bcc7e482b31f55452e12082d3053d452615c8f22a28f04c435682faa28b07f410281dea28716a437c86caa1bf07fc10381dea1b70cec1c243018602437c86d51419e4a3bdc1888f32a1bf45047fa830321cd0c0686f831906020c547ed513da27a0c6418a8fca8eff1dfc3bb819507554506183831d1f9d44fe7dc831120c5436e86d90dfa1be0c341918fcca1bf3fa418490dea27b3edc1919088a1b73f7486d831121fd44ee84c8673212d44e6839867320e144de1b78371130144d63bf877d00da01c410a442b883610aa899d133226a00c401a8ee4a26b44cc743803b1ced44ce0198039007e39e2898c2bb05623c12897c2b1056e3eaa896c22b0809) (ReplayFast.packedGroup 6 0x22fc445485b917e22aa3eec8bf0fb91fd645f87f4801f216c007481b90b6206a3e9c85b0fa51f2642d87c8907f216c41f47c191661f02448c8b311211f4645987d0913322cc44c48cf91d2239a444c8e9111120ce4748832902323f440847cb91fa1f2a422c8fd1089227e47e889e919b242c48448a79216229a428c90b10a1210e48588429053242c41448c3922e230a3e6c9170f991f1648b87c4914b245c452489d922e2272442c9171109213e48b884e908f245c42348cb91be23c2458c8df1161063e47b818e915f23dc457488f91ee223a3e7c8f70f9d19564828654911b2414446480d920620323dac9030f69224e48188928eeb247c3ba48c992321dd2463c91d0ee9231648d8774918724543ba465591ba19522ecc8cf0bb1204646585d8901f23342ec4585918a1612406c8c30b09202e4648584900f231c2c241f9901e07e23fcc80d03f11f8e40881f88fc3202c0fc47cd900e07e20c7c7f9031d04ae3f1812a8f971f84095409f8f9a027a3e2c7cb013d003e3e2800e8f831f0400747bd8f7a003a3ddc7bb001d1ed63da800e8ffb087c2ae856f116e242c3fe8187036e24243858739116a245c4278313072946e611b85af23710e561f88394872f0fc41cb45238abe148a285c5610a15143e2b0850e8a1b158428645118ac21442250c5630941117620f845c88c3107c230445b883e116a273c42109cd15b62ae856c8ad715742b5528984564a2293fc3f924fd45f62b2917ca4b30fdc92c526184824982934c24324d1496e1fc925aa40317ac9005235847e48d290dc229243547263d591c8a44b08c491252098d6e48228cbc41b232d469e2d991a6a32709148c951c587e247128bdc23f22f546f620e91bca3a315948e8518187fa46028afc55122bd4b36027917685bb0ff416e42e387fa0b8a129c23f04a512c62b384b0853f090c14f42a384860a8a150c243054114b62b2852c88e310942384c87848a321a255c567095512a62b384a8895f159c257434f87f60d3a1a9c3fb06a50d561fd8354875f0fe41d743a987f20ea21d3c3f9074d09be120826e84d709041354271848209c2152c2430549452e054914a85ef091417b42fb848a0bea277c42709dd09a61208268869b0fec1a6435187f60d428aac3f922a90bfe12282fe85f3091417c42fd848a0bf2153c243054d110e211844288230fdc208441387ee104a207c3f7081d455e32d91568a6b159429a45318aca14c2297c5650a5d14ce2b28532a523108c94852cb8b8647ea925c2432495488e2e29210917b08bc91141e3848a078a31bc2410c6d20861c38f9d06763ed434e86a51f9610be2798fc2882f011c931815e84db16f436c425184a23edc640826d04a222f420b8b4f070e3cec217808398f231bc1128167010601e40bf87f311d2208414352c981a64892041c3311f3a3a5419d80831f6a485609182e9242a055a95ac1190fe301b48f0442f84320cc463c8c6f0aba1e7429f81670ada22e447e87f102f63e7419d8fb5085e3eea955c0450119105e1fb92ab1f424ad41188416a56b4ad45a752ab969e0fdc1c3840b258e0f6c2b8c1d103aa06fc0a08a21143a13d40ad815d18f231bc2ae879d044a059c0bd87f710d223042b8856d096614e463a84890aca4744298846d05fa1e048b1802d25560d52963c141169e2ea410c8c7918de15743ce853f02ce15b4962c17b255322e48b2c8fd0fe13fae1478faa85bf09a413785e505bd22f612892ac903f3f2c3978fc484a33fac12883f7169e105c1188ae9010a40549338eb884a309b49548b4f143a0ec46408c5d07de1e7c111840510c2219447e88bf103e22f41f6825107ca0654143808515d2459429b928918f14b0e26981149fd72d3c50e8c8107162fe4128923522f6094c008802f0092161c2e285c3258247847f552c1a54e044463e8ae90c5a021476552b384261e527f5d029254640627e7c2db01e203a4046487389a246ea404c80903f110560b38c6e84db105495683f7082209b420a8501255a32041c392b306623e8c7a0833b1f9e048c174883d116621cc7f592bf808210c295ec157257748b421852b9824a49c2958c5bd0bfa20e62c986d8882b09b450e85c504a509b6640841504da4ac495683f708224ab41c38331067620e4959d2b307b22fe241ccff51e823f3c09182e91072240c47786cea56f23f440f52b5a4f22ba40428e96a5634ac495652b3a5362ea2958cb4f243249e4957cae9010a3a52956c38b1f6d228645f88a0909323f442452ab80da0852136c415190209b4954ca1d009e0942953c65d0d1509b61368c5d07162fe41e79076a54b021475c4e8982924a8a136cb4f143a2fe4128923504a60044024858704da3a241ec83c317523144117819503b13a260888ae9010a3aea12ac26904d600442c38254882b32047ce90151d12013c1c583f724322ba45a78085082a08bc0af801d011a3a92951c6cf254310c494fd23911e54a7609192709d132d3c1c5929b1752287490c8ae9010a3a2480b90270e6240a2744c5c323f609540248e88a53708bc8b052998fd223ca94bc06d251e478294ac63d0c86168a949c79505b20852948c0750bd6110a947c0f101da00b2946c0190b1a45aa945c59500424782944c55d0f5615b2943cf6f212a06b478e528587fa03a48c05283847e0124930858722d5)) (q (ReplayFast.packedGroup 6 0x2ba463e84bb10c6233c44587dd01ba193c080849f0cf602cc22a93338c46123a998c08326060f842ac8c7907be314411680d3265e191c26a8490a65f31741d8822b17f21eac8a8885d23ee31f4995d32b265b134c08b532b81b203a461d8651051e0b3a994c7dd10c94c9e0748fb2a64b1eac8a8446b9d1a1344243868908d617e42d15323809245aa990c6490dae1d5a98fc1af1ee14c7690d91f1a3e206e298dc4b7097631f463393198c8e461298bc0e925d14c3e3d59151239e15ba983c0dd093d4c0e5d48c79261e14ec63a853726062ba45a78085043e4c1c98ac4b309a2131463e8c670f4e0374989c10326231f6c45d8e90a61f020c5a7930315d2154c0428fc523fe3b1a986c7db02054c160759156a60731e45d49303260a14ec63a84d3260d4c2e2328c66a60f020c39193070ea219241298fcb1f7616d42149309a53e1b4a983c0830e26288450e84910eae121c91a86d70daa11947e08c67096a31f4746868ea60b4c0c2698fc5246a04540459176a607154c0415301900606e297fd2dd02014bf643388eca5f71ed443552f98092481a97bd1ef0fdd4bd69758e90a5e71fd443252f183de0e5a977c64f0cf94bb62b792eba39a23aa974c65d1f654b7e61d92d18cce3eca960c65305a146fe2f092608fbf040c3ef867c90031f6c4004feb912e21c2041cb4f01063174640879f25d20ec496f8379044608b42018ae910c202148b28415882a05fa041c08325a24ba2410d2cf011a057402281da81070e2c9748c8107b62fe4628808304a645ec8bb92350b0e16242e18011002601241528feb10424b045a7482198764784147901081074ba404191bf1041239e63a845511cd4ba65d48c791902020c5a7821f0a7e0ec4637c79d0e0a15b445c88b7113e233439c869b0d2e31bc0b3850ea5cf15b4972c73b25c7233445b52e1a2ce040a96dc27d1f8d3a26268868c850f134c9124083969e4b6c6408e8918ba1e7c04183b1143e286c1118379080a218442f92b7119a4b7c1168ae9010a0a1c14585d120f21c1e2d5842910d621c4436880d11961ee438386cf0bee189439b52df98f20ec4640879f04460de42028865239a21848b292890a6e14e463a819718de059c0bf817b010a050457480d303b54b7606e8c66a5b73a241f6521d8cb6455c90e9174a5b348e440352d7809e481a929d087207a41e43db8f0e9d13020c640925325a23a2296ac19718e93a265d491df046231e45748b4f0a7e02148ff8b4f17523af476384fd1d9a16d427f8e891d154b4e3e688b4a5a308bc8ef52cf80ca019c10a52c982b600b2963c7c1100d4abe2dd85fca52f07e44635293820219ec3efc7df11d9494e041925323be07fc1188c7915d211242278fc1096e12ec6338c7d24fb196c257526f808a035c92ec01b0119494e5a7808324a6477a92bc5b52545494e11892aea48716ec93d408381060e2a917c65b0d11487663a84550e12239a0c2c0dd0205020e04181851fd646fc8ffc04922ed46fe7f5844908a2113c7dd8fbd1f8e3f0403185ab0b9e31e4214886b10da21dc3dc91be9fd72fe41ed8feb04a645ec8bb92350b12170c00982a523fd3fae1ed840b1d2a09f47e3844d1fd62ba40428b4e9fd731445fc811923d2039461d829f1fd506160c285a504a62ea46408c790a7e3f147dd84fd2439487e7dd921d8b6a3f2a902c53f0ad906160418c811752102c1ab8b4f258e0614129917b22ee2fe491a85890b86004c02492c1054647fe8e0827d23ab39f476582b31d69470678f90d50566412a0c2c185089211442278f3b1f763ef47e38fc1029210c42e7806310d621b443b87b918f246fe21d84b50bed061650f8a1b1ada3cec74a8149028605cc042805904fa2ba47e3844d18f23eec08c879d0a7e10c406c886b22ba06143da51af89ae1a328d0c65d05b9226e42c88c084a304f435b82fc81070d5c12885a504a6020a2b8cecb0b623af2041cc8111360e1c5a783db034a102c1fb8357010615c479d489b86ae2ea41d88a1f14362d3c96382191e7605240a18c7918de1e7429f856d02ce22e445b9165113e20a4466817f234201fc3b487090a1e139c44d8bf9001e18bc05c82c2a3431ce42d7873aa33b082c92b5199848249ba8c7c3fd2525463602591a0904f08ec41344a3884a128a8bfc3fb23fd45762ae918ca25b106c8ce42df84820b7a5a9c3fd24851f1e20d87c6923f090494b491d8f36487a411c5b71045246e2d791ae92330dac8bf491784362d4a48ac22f2591242e1fe927c92131c448e04905856e4972481c3f524a523f61f7921c91ef106c90248f1808248ba474c7b10d1d239e2af91d49103107444048df807e463a46ec045233122fe02091be88130fbc20442cf87ea0b3a14ac23b05290a6611d8298852f08ec14b4463883e118a459c22722b915be2ae856e886f107421b443d883a10f219cc3f30671098e11c826285a30fd4168445f883e117a166c3f50599093e11b824e85db08f417642eb847a0baa173c23d05cd22ae1f7912c880b0fbc202440387de100a200c3ef080121a6020842a89cb10842724439883a10e221dc41d0875138e21084e28a4b157c292449f8ac6127a3f1c8690fc5219e434886690b321a442c484d90d2213241bc869106d1fde43487f68fbf21a43ef41f9917e07e2095c8bf0255200e45f88029117) (q (ReplayFast.packedGroup 6 0x195c326808307620f745fc82a118a2061c147914f059e02cc9808834943714dc36a8756882b286c20a824b09a24cba50dd1db18f2105462e822b19020ec4992885d23ee0f940ca8c4b15d212dc6338a1b0a6e14e450f4c4b8966288450e822d01a6045408b80d9041a03a407280eb01ce30ec633865305a2022c12c825b005a0e2c62582ef0699286e20a8a1aa69349b463c51db98f210546408ba90a7e286e1d88c79104349b462e441599024d2450d841507b608bc1fb8c790aaa476c57490c10a7231d40cb8b4f1bce02144108ec2a3b708bc0698c5117f2489408b8c3b01ca0a3c14f9044882b286c6408ba923b61054574535d8f62489424291baa6b310fc2d1535780d24782637c2a1053e492c31f80cd0919287e63a871f2339286e1258c7914362ba425b8c670cb632049a487b107ee288450e918522b61a44311863f0bf2168c50f83db18a21c2c2aa8c6f0a7231d4274819708ca14ba637cc7904521e741d892e6943f2fe42b38c8117520fac29f80bb0e321e543588a1f08f211f478e4a1fa2ea12b410380ef05460eba50dcc812692092c3d88c79076208c48ef835717f21c1c633841507b624540698c511876045438580e3051e194c03c82cf169e20c4417822522ca21441cb81ed02fd105612587b101064d246408c7907621052383c65b01d6461408b847d22e910565d4853f082a4d5c7638ba90a7e087c3ce8a1f14362d3c637844908a215b485790a5219e22dc2e788cd0e0d4d5e1188079050609d48f48119219e408c07385f923c14d461569010882b14fc10f87b10462477c1ab879d169e15b445c88b522ca47dc20a82310f6201e413a91e9022a046461d848501b20b44326868ea693134412552e5a5ca15ba8edcc7904521e741d8853f0ade22dc45d91ef0fb6476c05d8bf8a3b7476c0dc533583ca0e5a997d35d18b94bc62f091e0859b059c0bf424b876231f49788c5d18f208ac125879722a221948e682cd15d24cae25d8e90859b4bc463c824b059a1ecc1ef8c5101a608b499752f1859a31e41258c7d07621ebc1ed92f119014c762e18252a623134c2628ae918ce08a406e864f0cf623ac8e6888b0ade127c29b853908aa31d4415c1970a650b3663c824b0ef61e5c63e82cd07622ea462e933910ca473410f882b1d2146ce327849e90572ea425984bb096a2ba463391b301d645d4232882a859b2ea463c824b0f5e320429f821f0f2e31f4988856f26a60b32988c24b0f5e320463c879718fa12d46338bf907d618b49a45303840e044a96fc1890a7a1c2429242cd87624cd2125c083076231f498182cd034a0f841ef8c5d18a22fe43d4824d049631e4115915110ca217443191cd0fba47dc42788cf26222ba425d921b25be319c26287230762428421888711162232c2a286d3031a1c3486383970ea20ab4862531198fa2fe462880d3045a4caa96fc0dd0c9e040c141867c859b31f498182cd18ba1ea41d88ba9267231e410e92df26174d6443252df975212d46338553236614ec63a871308ca14cc0d083e2a36731741d8926ca33b119429947fb8b660ae48d391b30c710b365d4930307620f7463c87fb059a31f4628818715d22fe405d92df0a7631d429b919d18ce13142328487095a190461d82a1051e411296fc21f2639467610f87a701ba4c44080482b8a7631d2166c3b1010631f49818bf907ba314463c821f0f4e061c269882b0a6e4b7c9ac88eb059a19ec8ce864f18cd4b7e1ee8623055a121c92590449057087c3d381870ade22dc8e691ef03720ae415582cc8ff731f49818ba918f2288450e84b3097612d45748c6701d61fec29b853b18ea1c4c232932122ea14b4331865f09d2168a3fdd30317f20f7462883b1010631f45d48c7909762ba425a8c67233a03ac11884b3043e1e9c0c387fb059a200c0dc80b3022d0b36415883510ae23ac160839701661dac9128679187609dc166519d81d60a3414792de8ff703ac5d48c51030e2fe450e8623055a0ae40dc87fb109e0e5c381870d18ea153423284ab091a14cc22080d103364672981cc7d076232043cd935118f24d5c62e822b22a2218c4679303261e14dc29c8c75032e32043cd8bf907ca18b438f867b0a66193c985535d969e0e2c1bc907ea60731f425984bb096a2ba463380d3045a4c0a9abcc7d19024d4463c83b107b64bc65fc8c510c5a4d5c9788c3b0f364d7c48a8ae926c214e463a935d18ce119425653618f364cd490d52f18e162474328828f11c247dc42792f1059d4d7e26984c515d2319c9aec2290c9e4d6e97a867aa6b347347485357845e12cc25d84b515d2319c9aac0eb01a6045a0fac70b0e7607d448391f7059d4d4663e8c810f360ec45d4935118f214fc10f856f266a4d4e3168bf8a6a331f4640879b17f20fac3168c79096a319c9a4cba907624d149a48c75269f11949a6c1a126971c7c299534997520ec49a3d3450a8e31d29a2c21f0a7e1c249735343922247342b653418a7e4a2299fc4bb18f11fde3fb88aca67b12d463c5339843a4cc299ac8b711762334467873b0ed619ea998c7a922a14c0e075811681074cd4268933115d24c0c041855918f24c6c99c533581064c0c2ac933118f22ba463e84bb26724cd499dc4c518cd4ce67e09235266f094c2e18490a66b0ec4981808307c231742ac8c7904561eac8a888652662) (ReplayFast.packedGroup 6 0x154c3ae4de3922a31f410d86b10966378c0ff8c79096e1e7429f8c67243a229445a856c9bc7245463e87b10106458248ad33f0d612386115930e8d631ac4771822d11c2020c5108a1d1bce378c8488bf9122a31741e783b5190231440ca87150756493c92880c9019e4eac15180e9023208549678135005949461169250922b2fe404188e121221ac4771822d244248648b08c8118fa1ddc1e1862d18a243140ca83ad0c2a034c48a82a301ca045a771cee317f14ede2e28252943f0a8c14f861f143d4ed68bb8253002616241514ee39dc62ea435888e10106488484883cd18b93b8e6408ba911c2020c77153b380924ec62e1916a9dc72fe41ec90909d631c441524e9f9dc63a7c13b8eb0914f229c45b53ad810a040a9cad15103724bfe401886491db037408046b195d223840418a21143a4bfc62e8bf91bce378c84883cd079e0ed45d48c8118a2065438a924f24b64e5405293ab054623b432e87ad23761a443ca86b10bba4a52476d2ff18ba2ba44768c7ca6a74d9421848ed81062fe44709091079a2ea41da8c51032a0f3c640924f272a02949d582a3016631e43d588ed26a603549d6862308fa12b463393af8c9e037494953ada12243143af82b704ae3f029d5c5890c2a47ec9d4d0c5056e3f029cac8e117f2020c84883cd17520f3c6408c7911da3c6415d82b5218a3f049a986492422078297fcae911c2020c63c93a9045e22f49889161190231f43bb8bf9272a18b48488c3b218a0f0c6288195075a0a7432585c30b823f0486382b50e664bfc78c53a99752020c57488e117f202ec78c909107b20f046408c510f5e45840fd924f0c76012c7b581b10aa643029d3c1ff22c14bfe05988ed11c2486c86088bb08f61f6c25692fea74b227445a8e90a7470994177802ca4331ec490c5381830e4e029d0c191032600b29cfc1990429238626988e0a7030f149c05221846248829cec53f07b242529cdc19703bd1fe63ed87f8a733065492753978322056c0ee53958f4e08a4748938f8ca2036c45a88bb23ee1f6c4679227271e04029c9c7790f021d7246dc7d311b54e46147903ea6a714dc2ac930f079e32029a5c653093d4cee38c83ab26371ac43ca5311845e4b72470c4d111c14b763d89160969f194c16748e198f231f44708bf90f4e2d3c574808314424c4464088bd0ab2317498d80d508ee120c3af92dd076a31440ca8715075614cc12b8c7526760adc85d90d10a2a4824865533b98ea28847e28fbf0a2a48247e152dd91da4b7298dcb4f17f24c4464085590f4e2ba447680831e2207842628c670c9e03749498623120a488c3af5311810618b4988848108ee120c86890990a720f0c63a8c51032e4d2a988c0831e223c841e783c308fe3174628924d845e4932470cae911da238463e8c79169e020c5108a1d01662fe49888c81117a156462e81e121be4d4c9c88c51032a1c541d5924f02620a6c9c9933b056a4e5423a86490a6631d40ae916b005a3efc28a8fc309f6078c3ad826526354e563af92231f914cee3d3932510c6233c99d53938c460ae415d875f24463ee29c8cbf90f4e020c1c683b5264a218c467939124964ccc99dc67b0c9e4cea999c0b326654e467d9903f0c9a4e3e159867aa6a74c3c15d82b521a23f143249210a6232fe463c8c7d0f4e2ba4476931118ba4c2c203531197f231f43168c790f4e2d3c041822f22c21ddc988531b8ef60b8248ed30b264923b61148c7891c330ec63e8ae901b62d3c63c87a7123a31744708101271a4c6c3ea91f7244e0ac45fc48e1923a31743d3865117f24d4c33d88e111da47dc4339227055e4c929a9c2bb05664c948fc9226923b1e9c45e8c81123a02cc9a9938c923b22f4640822f25aa486c45d88cf123a2fe296ac0830a6e14e496a81dea71b036c3289292a717061c1db81b8a7130f443cf9150a70f036c08053158a7e1e742b74b4f98f22ba45d48b4f010a086c98a51d39176233c3ed88b523ee036c32891d3120609f40815385810614dc29d875d0e2631d296ec4c525b94e0e0c393818e160e5a9bfc61505414df63cf9378a6f71ec43485379a2a21cec9bbc8cd10bd4dd63d69318a6e70a3c1cb52dda5ba4c029b8c88b118d4dbe389936d832e46729b5ce9126d34aa40bf536781aa05740ed4c4b8312061c63a8c510e26312a330c2db05c219841525365903621d29b1d1f70fa94d862a9848ca6bf1014979817ea65f458c1a953298e3e14d2983c64f260d4c6e06d9301a2a24ca408042f58e320bd28edc0e702310bd60cc82f5075d3c2e3ff8c6fa2ca05ea625c465143f06842994a1b8e76244e402891288d703ac08c441585723c2a125c18d0e1a0e5a041c24b082a1eb40418a1f0c8e11ac5d483df189511ae20a824b0c8e1eb463c8a21143a31bc29b853b18ea1c4c50d932108d531be63c821f082a092c3238a1f0f5a020c1d8930f18ba0f74625cbf909a243148dd868f055a195c1509044943f092c20a87ad010631e42598647263646ec5748c3b143e2ea41ef855901a631446378bf9051e453a50fc4b3049610543d68647237630ec8c28c6701c6288450e868f18f21a342fd8e8d0f06193404183b1043e286c50f8c5d264a21748fb82d104e6154c1c59082943f31e420a824b0f5a191c259868f0f06288450e868d0bf63a3450d821f237630ec8c28c6701c6)))) (q (q (ReplayFast.packedGroup 6 0x50f626a8116a87715540ed5439892a3192a1bc6ad05f1314e1db8c52a86b1a74368543381260312a18c7cf102950be91c8430a85b2e745cd83b9175550ae052829ea85306bc0ab54278b9e016c21e54258d4a04a427254238d3a1b3aa10c8cb0d9d507e0248256a83b0fec1fe941b80d209a293ec4cf24f950661f8870b11854c061139300a82f090c12082dca6371ad498d54158e161ceaa09c6d50dae4902a08c0e326954c3e29c87090f3a087c98a83d7261d4d0611480dd26823a42a07c0d3045a077aa06c6e102ce1e8c112817b0fda45943fa889d117223fc2888e910dfe10cc25985ed08a5502e0d0871f0a614cee3ce933aa8130394073802ca80f1bac1aa54058f3a14e42b751358ef644d417048ed845212dc47654038dce05ac19c540187b20a3c9c153ff8a7e06e29fec1670dc2143a598c4b516614fee13f8fc6a7f316e42184a1b878a286a9fbceb9210a0a0c7db4677917222ec47d88cf0dfe1dbc33b51c7814a090c8e353f5843e062429d91f1a3e215b29f0c36b27c14fce1b581650dc60ce29f8cf1f05723f1a9f7cf0f05723eda615d3ed185614ec5cb53ed8a7214fc5c752ef8bea4bba9f5c539164d4fa638492e4a7cf08940bf53e58dc21bea9f0c16527c104ee09d813704294f8e0b393e18f464dae112936aa7bf134c8f453dd84460f2c3cf836f08094f6e1fc819504294f660ca83aca7af155406a8490a7ab1ddc38c871d22b6168a9e9caf9096e327a286c2070866129c28684d90a5d4f462aa9367267e00b265bc7090a721cea659c0d302292c466598ccd162212dc65b4cb3a7a212ec25c8cb2a7a32c3425a8afea79f199c07a84aea77f4efc61953cd8b6a10c494f86caa7970aac6b753c99f723c44155903ea78f0ed4125c28f04954f1699e8300a7870e5c9e19150a64b0a3c1da870d031a4c941cb93c390a2217a9e0c0a527794efe61784bb15ad4ef630a82a2a3f347e4167539987be4e629b7c22b26494d662a6936ea643065492d4a1f81763bca0cfc19f0342287c1d6519d8aa61c4c232919d264214b4243820709d219049ac84aaa77716242e1801308e2123a9dcc0dd043612dc98a93afa2ce04029d5cf6f03a23c729cec7a704524eba3fcc7f902014c4e1149312a717011406b52d38aba059c9698e90a70b170436c52d18cce4b429a7c61d05493c2e384873a83773c2c0dd534986223b329a0c49f1113222445d533f8322056c0ed533d82620bda99dc56d261f4b8c39c52fb909a1dd297bc4ef0a094b963ce92e4a5ab109c212852ea5a303d417052cf895a492c574419f88da067c29952c9803a057a90ec46518f13b8e3f0817e98df4bdc0da488782ce31bc4434c818336085263ec311072931e63bb877b0a6631d6103917498cf244c0dc4a1b830e1c2c50d81b88fc345943f04c5d8b5610c2628c04b01ad1ff629f87fc97f3081c2994ba985f20bdc09c91d095d303d49684a21818228763e98874922b016c97d84308d6321d421841f583ea1ac457441f5a67e32040fa8915143a020c5fc83cf2622317250ecba90d6307d411686b1096631440418a21143a034c0f090df03be48740894ba9922a31e45748ba91dc632025d4cae903ea2ea40ff822f18ea31725d4c6b103ea314463c8ae9096e319c0418a21143a31f406a80cd1752317463a820701e64b240ee4c758d62245463c8229264a21948e684b718ce455c63a8de38a724a225d4c1f51752245263ec9150d6212cc0fa8c5118f212dc633865b0106288450e81e121be077c96a8f2f095e06440c980fd088200b40238ed8922b31f448a8de315d1483e069920e9bc7378c63381f5045a314435884b30106288450e80d3241e07840ef921d808e02249d04de3a67a1ac2628c55503e9312e1fc933a9877011c967802c9753020c98848e7808e2086967808c83eb31e461d8c8126822ea40fa8c5d043a020c41080b317f20f3499288651006239c63e87ad0c8e1d749c2871527163142473c1f518ba2ea46f1882117f20f3406580d1016630ec64087ab2682087435884b3096a319c0758c4b272a14ec63a8465233a45d43bd921c904307d462e8ba910420f345fc4821987632049a08ba903ea317410e86b10966020c992886510b6208463e87ad0c8e1d7424693850e061c4c4734821a6822ea435884b3096a319c410853b261d20860fa8820a68f081c08c534590c210229a0c553175207d462e8c8107a214dc9a4519d8e2646726f1cde315d24cfe3588c79097631f4771c7ad1dc5378e6f18c80a61f31d423284889bc731e461dcba903ea317410e938910ca47349a041f59bc62ea40fa8c79010630ec9108c80a43b1ac42598a21143a14ec9c28c7508fa066c2558441005930ee041921918fa2fe41ec862d273a020c242909883eb31e435884b31bc6489461d8083243231f411883f71752288450e84b518ce159c075920f0112022c5fc81f5190249641c3855309121194233846918ea458c01682a30a7608540cc8c5107820a3c82b41f59bc6020c90c8c7d0d6212cc11884b518ce483c045917717f21e9c9128c3b0ca22ea429f921d07b218b47978fef268a0aac63a81f5269e314290ec79d17522fe41ec862d268d378e5d48ae9243a378c6405251a3de06e290ec91518fa1ec463c8ee38d6212cc0418a21143a12dc633865b0c8e1a242fc85fb23d6) (ReplayFast.packedGroup 6 0x10c4723451b850633f2285c13102bd140e24a88ac89c3140c701400d801a115e27f8d46887b185415244358ba2173c20fcd69252235f20d5c22b0f5610248e79288824f1ed4270880c801b37dc2b394e9001a35640938d572522112469f827d19dd049e6b38d5f1aa616a401e843110d645bc04a80b30406082c0ed845708c218146b2860b0c12160c2c0845d1be621dc20f8495093a356c0b48127087a016c2278cee824f16a401e843110d610d409387b482d31364282412782d216a401e843110e222c44658cd70ab615946ae84272412352c09381ab0dc21b3c18887c28357143c451889f0fc623140d585690a85115e6f985a9007a10c443888cb10d621dc20f8cd70ab6159428a851b1aba109c9048d4b047a1a7440386ef0dea20343048457118e22845e0850b0a1e018421d4bc18ace32ac29d8bc09be7159c2e885cf1a7e4a446ab48078d3a1b2c367872f062235943e1d31d1a7500366f794e9016637dc27a800d083616ac01e88071be6396c730869b086221ac6d0880d046e1f0c6c04da18ace17442e78da12522392a6f9cdf70b5613d4a724807900e13d46f548079bee201c72a8d0b05064b346c044dd89ba10d43da48079bde53a4006803d1bee16ac218886b22de0254302851508ba201c73a94a91b220a0c68c8449089e396424a8e64900f1604a748def001a00f46fb85ab086221ac449851509ce138c08e916f012a1174a73860d10e222c446588750fa617fc05988071caa4a8c3658733050633fc6818cf71be60e6400982a4a5471be42b2848909a24a8c2fa8cc2a5471594a0685f516e539560598e549be71b2c395815f034a02fc2a18b75896e03749894807a9d237bc006803d1bee16ac218886b0a2a45bc04a845d0166201c3e18449089e35f424a8d82900f53a46f7800d0b0200f46fb85ab086221ac449851509c6139c0b4916f012a117443687b910e2232c43a87d30af2201c95186cb0bee1cac2b28cc516ea14fc25a837326d621fe04280be900f37dc37c94e701661f0c6ba8d7719e609f41c3833b1ad11f0ea54848e801b13d40598df71c76392471f85a90d363954a77800d0c0a53b472394a91af5003628a841f1be621fc3e18897100e003427354ef8ace17442e78d9d252238e2a76cdf7050634123dec41f29ce04a43de4da98ace36a49488e58a95b1594a564e55889e12226d2c5670ba2173c6d292911ca91ac601e80c50fa61ac2a75c5ad0076093aa74c5011a8d539e28a947aa9cb00f4218886b22de37cc6f554e382620bf2a70c4d10911537e7f5947aa9bb16e4a4254db85664e0ea198a1d242d2f0e47d88c4915b018c2eb843a915315942b384950a2a2f0a3dec8970f79216611286a38f4615b4291ce830dfd017634e87eb0b6a106c18988bf02461b44367821903121a8c17582e90a7a148c1e28165115222b442488590fc64fcc02e9382a9b3059c112879d258a15b2a6bc37f231153560359212a9a721ac21454d18fd605423dfc7bf10e1533e29f8c70a99b16d493854cba9760552a32c2b328c953262cc84eea98f16c489654c591b248e421654c38aca159ca60c0b10c3e11c2a5fc131297b1ab417e54bb8fce21c421554b98a12141c24e849b252d038600d80d681bf037c07087b4a96f17148fd54b587320f9294cc56529552dde94c86d0963f2c7c5b8d4b516e214fc5bb54b58a7614f45be54b38b6a0c7c9384b4f81c62d3aa58c21f25d615baa57d22d02a147e6071865323f14bae975867ca6ef4ddc39c54ad826613ba693c565023a04940918d311a4e1adc27754818d3a048c218886b10ea21c408d87eb290152ae2139208a953170c90854a78f3a1cfa9bcc79f0e124de2a37c5b128dd1a8e351870b05d5529626584aea7d73a0c37d4b1f963e4fac59051b78f5a46da981c1fb2605528e1c682a4a9431784a45549f8572237aa4ec3992495526e44c883ca9330e6419d82f6a35746aca22549786460ad41275495864a06b48c854938e2614b2a48c2a30b224782a46c0952919523e2e7805b08755236302845e988b181c1598c44a9170cec137548986760beaa43c7eb02a95216021824ea9073fac2185481919651fe17588bf078a1b42a36d46d1add51f6a3a86faa72b08749ca47ff83721bfc47d87fea8f704a435284e6a8f316e4a3bc043086118e63038638a8eb219c480483f85d6202e41f880aa5434a84368405d8472025c02e800ea8e7145427354718c0e18d2a36d44f28da3652a37c431233618d2a36c2731b9951ae37c86ce8fef1fdc0bf54658c0e246a6f9c0950a2a11826cad4651be60a0c6ca941d19f1519e04e860d092a117a6f9d4671be551a6269811890f321e422f425584820952a32cd6f28ca3652a33cd9507f60ff48b8542f8e5e44b2469d42f11a551261fc83fb07fa0a84a24829ea8cb09041fd83fd04a9518e09281b102ad51860b393e528bf461c0bd545d8df207d2a2dc5990db1516604980c0a8af187c05882a6a8ab181c40654538c1a117aa28c1250d361392a27c3fb289b0fdc1c0544b8bd601d413854498b22006c13853538b72010c9a954478b9e10daa22c6730c69510e04e860d08c14d4e9a9824ea8831e6448c463391ae18caa1fd43101814dfe41b8774a4670fe41fe937e86cf1a74091836705d220f408d87e911de48cc0aa436786ce0da40aa92990d9d)) (q (ReplayFast.packedGroup 6 0x43aa7c0cf9721e60c9c7c04f9786220c3c7cb54659b2a09d467c545da6360bf2a2ac56701d60852a22c22302f525de29d856c92eb25d44bb85a2a85f1454a7388958a8a22bc44a465f8cbe168aa14c0db09764ebc90d53a58c5a1e6c33d5371814a0a929a5c77b0f061d5a640c5651901483e116920ea62708bc20952a38312484a91bc229096e5012909c21f037146a63d193e49ccf230443391c89b8b3984a618dc49c571a741744e078f4608949d293fc9be70c9c1898d749ba70494a394da9824a048c7084da782460c3c9384d999f6647826c9c6ad2911362635686d88107020c6eb4cf5a45a055a041ccf5050a366467a82811b26020c2d585ed1a3a003401c8125086221d43f58d8902a20dcc0ab4d8989fa362267acd971b9e369c67a84fd0a02351c02085ab086221d43f58d93024a020c9db8d731b4a3494a148dee9b1334740d78d8899eb1ab419d82fb05f2007467a4da79b9e080c3be91610715367e9f28d9b913a23e2041c0831b2713cc6f54083a9d2020c6fe804119b616ac218886b112645bc09294b71b26366c2428d889b3711f46c0851509ce160422d84950906360a6c9c47d008216ac218886b1126365c140851b090a377c6f78dcf29ce364c6e44083a96e366c2808d470082336c2d5843110ea1fac4358893024a02cc6cb841d086a367c27e8083070e0cec6d28d891aea539c11e86a51b0220342ff8e669b4b0c3c6e440838762188c2f6878f0efa1a2c2b28157010617d46398c771b471e8c9fa4d9f8a02351c02085ab086221d440d87eb0efa080c8b08da31b3e055c27e8da1290a0adc6e94da3a1b6365a6d0cd89036235e26cfcd9f1aea0c847034d9f861e0c2c6bc4d9b9b9e0a041428d731b33507c67e4d938efa080c034833b29160e0c2c982f922c233d619d8793042633d220fc567083d336e66d8dda99eb0e6416f4cdb8ace4a446cb457f83a231422bec31f28b915ce08d823d101a0bac2ff94a2886b17242e885cf262615cc67a94d50afe36d46a3843519b615f41888da699b717242e885cf0ae633d4a6a857f1b6a10d48d494d5254515fe2e885cf0ae633d498985c91b3e336c21a9323283e162c6d4831f064a0c4c6cd857f0af9336e187831b0afa48dc6cd48a3803a0bea2bfc78f0426367c715833b05f60be400e83991f6609c22b9c5731b6a0a0c21a45738b9e17442b98da926964c4c2e48327062610d42be857f002245da2bfd2132916367a2bec5671b3115ce2e785d129de00dc66d85cd0ae615ec2be857f0ab6159c2808df309fa13cc2188da51b4621ac092889309ca139c28a85191b42530c9b8817502e6144445187e300aa1ed404b8d92a6e317442e784f31b4613f46d2857b0a0237cc09294ef006e15cc218886b1126139c43a87eb02a214ec2f88b7aa697173c2e882851b354c4e2f881f499cb0104218886b0236048c17493f324e1336e2b38ce52522336a951cd9f246f01a4a455209807e05528d5c86f11ae18c26ccce0b252236626d1c5671b464a4472851a98502366a67ac5671a0e4a4467a4d9b8ace387c9488d9a886b159c21a512d814a0a8a738cdb51ae5399e2b285671cb7029c2384e5587c2035a720c213040604626dec23b0b4e51526dad2cd1a8d335e1b7880782f6201697984048ad3335c5ef400d8ad200346a394a91ae50fc625b8c20801b351c4038569001a530c6fb83f11ad620146c48d7b1ad2364401e86070566024c2d3912d08621edc4358875071a224c3e994bf018a35d429e947b09f6361a402d4c31ad6181c15985a71af600f4218886f11ae11cca228d8287e3003440384ff07e117be402877487e337dca6183f10bde36cc01e8dbd0b4e10c443888cb1c82392c9118dc49b2736d49488d929c971cbc3654e418d2a52b46dc92230d36380a6afc38d0f6d17be6eb8df709ea17bc72085a71abe1a542808e6f0d4a1edc70c838d29c539066fb85d10b9e369e2808da89abf106c303823b0e5917be303823b0b4e17bc20d8d691b4a399c34d872da5b210b22f7c607056608ec2d38e3f29de17bc72043f19bee169ca6184f50a020fc46d98e3f29de3904724823b0566181c2f7c4210e5e1a6c8d443f1a98611546d7803d0566369c6af86070566024c01e85a70ab615942b3912d0bde10c439687270dba21ac43a886f22da1f4c46b8c45052e50cca2c94450c6a0fc429e853f01b619b465793712695357e6af8e709b4f0acc01e84f51ad2399c34d85ee9ad3106ca6294649abf181c2d3912d0bde1c8c34a92368bdf181c11d85a7083610c4435886f101a235c2f78634900f15a44034bc18d361b3a403cd65259a363a3e1c1a502bd15a60068df70f862f046af8d650ad20a0c68a4569a986201c01d85ad04ee369c93c80f928b21f4c43a85689abf351c5e08607001a530c3e18807007637dc2d6878f0efa1a2c6af8deb09f2375c27d8def285e380a6afc2370b5a00ec2b38d5f1bb64a4413b8d969abf108430385cf1abe379c2398dd71bde44b4218872f10d61edc701880d071a52fc3528dc89abf10842b286732356309426d8c289a7f21d43e9945899af332429d8cce97830034a618dae900f0ae41558dc28f870034a6187c3055636ba3e1c03b1bee16b43e188750862375a3e1c565001a159c30984710046023c009803b0fa603140d2815f1a8d1bbe32383ec8ad3) (q (ReplayFast.packedGroup 6 0x1bfaadbc54723a156d61f683aaab671e0c3bd8759090a1d6aabbc54b2aed56c629b8504ab271354ac955af843a0f2420255ad845212dc748535f82960f2410c840510c221948b2880326bd244e0db8913249156ae06985590c8e1242ad4d1fb22d6012408a55a7ab4e2e141db8beaab4f0f241d98b86ab4b0d441a7816f23c106760ce82a2ab471b54a86c7830ef65432abfc79d029614fcabf55a1841a0462acfc3872a2d56760698555022a045ca74933f03b6011ca04559b841a045aa86c6472a1956663c1878905e25646ac88354ab2f135408a547d86fa4f74362947cab2b07ec8b055938c8e1a32abec7992af9478e8f18486aafb087cabe52a9a55215b2ac8c205075d563e11680eb01a6132408b558d89d21194296558b896632caac4c04b02bd561e307864aab0b15540f0554f8d76553aac1c241048a0d3aac0c619225955f61eb957caaff08642b688b9116e45948f7935fa6be05eaabec53f2af71b14ab4d5690ad9198e2ed85fc8cbf198c32f557987ae2e22abbc4e92909201e111814b0792201aabac5570a0955ce12284270d6e168aab8c96512ce168aab7c9d713b2168a4e8c9cf13a2168aa80c2f107551d9618793528e03090c12095008dfb1c043b286fca7c702149f1556d8c8a46baab5c54d0a6555a645c88b711f6233437d87692491559e05482a2a36346c49f35565922606da7e9c1671fa5558e1e7837d11f955862aa8490aabf01e42198452a6874d0ca0a473791f623343628736aabb55741be837116555576597837717d9556e10c9188a7c317ec9f052b5a6ae4ad2aacd1d708a520ae2a8882aaaaf517c37d555587320a82aa9c7a31d21529e322868ca8071e64a0c53e18c8a3a22940c2190f3214fc9a194a69fb302149f04f81a50215ba7bfc4bb096a2b3a7a7cf811e9e3f648064f499efe400c7a483131fa91cde39b87690df54bee0a5817a9fb30c4c1938fd88dcf0fcc37392fb280555468d8817e915714fc1e888aaaa9f0504282554d840a0d52aa5c165066d4c2e1e3930aaa930f345d34c6f829631baaa3c6e10a213df63d38e909e9f3e047a74f459efa3d12637c21918de05ea0c7c18f042955160689162900b1b8c1b586fe8fc31f840bd417d8446052c1e4880502f9550e09c8214aa83461c0bf51078e6a1cc4883553f8f463d660bf91870df520560d283ec8c6718cc40a4f559eaa0c447ac4c67827254ca2f7c18918ce3c2a0f3d5370a6506062ae85ef27fd05f60c081e702f94d7e0f681b699170c9c9a947fd8f3a1ff2632d29124060b6a624cc6515ce12dc63b4aed8aaa123a56dc1d707d92aa65768adb154e0d7c5544adb86d60ddc56d4aed95da07d41ae8ab296af2d5c0fa8c4906d62d325abcc8b06ee0d7c5ab4c8b99160d745bf4b6386fe2d8a7fed2751c553f4e111935e9e8b3ff47a283131fa554960519524aa7b064c0ce83eaaa7715343ab55398e461b42a90c1a1075d547603a91e0a7d701c4a904ca1a522114a64ecc9d096e32823ddc6c527d63a4224fc6c527c9063e103951d05b50536362879901ba158c11086fb11fe23e43fa888b03f25064461817b02fe127c090809b0e12052c0a6807b031e1eeaa9bc1a1032e0faaa9ac355070d54ce1cd82fcaa63089437181650f463a4445c9165109223ec19b817b06261beaa97c7990d8a1beaa96c4fd092154ae3718165252d54a6034806706a9549e3d182251d21038600880e09f3f0c4c7cf55258382035aa89c04b2a25548e8cd9216aa430d04137551f806e531a985c22b26153a6e0198e9a91df037c477551d873e02b4330551b873e0a92962d2c51d2154661ee82fc91574a248e788aaa6171eac98588aaaa2f08c48ef55158d8a4422a89c1d12a23057ca87c02301ad54362a987568377052c10c81baaa17034c1f640c78a463a42061c0c70006030aa84c1250f69541e96c9196983f12dc60f55059d063a425e1cbc30dfd540e47d88e4aa0303a416d54ff8d8a0dc487f4c0b85aa19a2601cc0307960ecc6054c0398060efc60b54fd845a04629b5c16726d553ee34e94f982460baaa7bc15700160312a7ac1231c55228e19d88a3291553ce16a82a095972adc56583c515b10bfe2c585870676522c00e82fe8f7b08f43de4367863e0d9a9eac78327a94b4e11292d2a74709149d148278566209a251c617094545fe2cf917ea8d716a4a354e4b8b5e392a9f4c53927d14d0625b9340a9e34fc486a539d89724e729ffc21f27fd067e38f819e8e0f135438347fd877e1ff24bbc21f12ed50a61149428a54714ec95152bf8b564afa8dbc3f9236d527e11b949ea92b00e4a4a5135807a10c2078c0f122694d9e2aa9366a9df1e8c48c429785660a5aa52c7b123bd4ce61e69338a41f132490753898cb652929b6c21d27114c5610f93149217153c9b6471d8e3a242a216c41b0859237e11b88de91571eac45554ed828236d293ec0eb24f9457e2b2915ea9d307ec1038116a9cb091412183e507da06541d754c58b5623da14bc0930c0e0a5aa5fc5b5086152b6330829ea953176c2ee8794866f1b8c19b54a3814a02847d944a18ade22242505485832e14c2a39c7890f061ae474653fb840a07f40ed50eb8c2e11c27cbc06f04293e5614293fa9f1f08b407382149eff3dfc187832721d93dfe7ca83111efd3df67be8311061e3e3a7becf7d064e) (ReplayFast.packedGroup 6 0x2ec0dc558d8e2e5632b29c227079e4542b28c15b02ba4a3a960c0e325814bce1bc92f28cf7193c25c867aac9f1b8437f52f3810a4f9c97991c8aa8f059caa3532b8f4e08a4995564d86fa4722b25c3e12431592626a848ca6ab08b42679354858709241615647a32e22bc2a2417d86de05f2b0ecf372c3a0a0413d8f9c8c27184c23856458bce1e528afd083210e1cbc84444fba2be1c4c27d5643a82e00b4947806905c1590612082e2ac7f1094247563d844e45429bfc56307ea194c9bf82d0ac77192c2475639884a166c2c6864b090d58de2c385910c9558d610d83d9017617ba9bbc3cb0f3e4ddc9ee56338aae1d7ab18c7830eee1a2ab17c28f04923eaab16c5f90bf647aab15c5530ebd4f0e89d909083df1e0c3bb868e83d30ed414787a90ca258ac16781e903de4f0ab15c82f23ee214442e839703ca4cc2b14cb4f2822222c41a5627a3f24dba0acc0831bed054e0ac800502a558962dd85910bf9588e0ff9180a9631e9ca585621835e06cc7b1531fa63e3c7a8d3c423234d587e16a955aaaef0aac825532584564c929aec4d526b9302e30c8c0aa01716e48054c8f8c46323aaa5c36b2a9553ce30c94f2aa3b1c5cabb482b8e2620aa990c5eb2a3910861ef9320824f108409354b98ac652e226ec41d09b920fe11e883ea33b13148ce5475a8ea3df2b0ed02504e63f1a9b2c5f52bf1469e2f185a2a337421c83c8f0f1f6e16c48cd9365234d586e15c8faca33710c4a3c803d1de9453e3d1856ca29b18c482ed19b0851400601e8d3f9a7e10c279bd0851f6e09dc80a4c099de23022784d14d205e453c1558f20882b105482e8f3705564002778cf0905760ac415b8ef09e133f9477b82ad1e113f9615c8fe4ac333f049a990a0ac2f492c244555b80d25842457c8af10dd3e6e2fa955a9ddf3bbc1578f9a9d0b16d40208e84ac2b3c7c13b8f00a6134c2484b54539f82430c13b901ea6133ee413b9016a5fb0dec5bd505d882a4172976c5e504d53ec63d392ed0cf5302e2f28c0a9df73ae4842827d2029105677d82ad08293bee77d82b31f613ca67f38f2905564152963c297209d40be8a682ad229d40365dc90d49fcb0acc15d8fae97733b2c1418fc897632ec45dc4fa7a6624bf4af84fa1813a514a781cbb318253bfe15a82a91dfd3bf625a8b8a9dab3bf413a8f029d0b4c24218406380c64b1a73dce7b04ee3a12759cefd04fa3bba753c5b520193a8613f8ea49d2f16dc86c4e939f423a9c7508e9304f63a5a753cea7050209cc7594ea79d4e3b527d0cfa1050a09e413f8fa69f4340bc7d0827d1fc940be1418275205d402e2d885ab2015584e2d685b30b724492b08c5e523c13a9e13b8ea6ac1f00dc92b521fa43e16dc2dc90aaac1b0ab47ad5609a5b63b24b048e94a5b7583496d8f9cac1b0a0c13a9024ac173b241408e94ac130a0c13b8ea4ac0f1a6c368560590f6117ab01cecb1d2a0ab475a52ffa02a3ae413a8fb6a33343141569044a073429c9a98fc69fff1e443c1878f0f124a2c8cc4fa5876e4bfa74fce9f1ffe09f41418fa49fff3ffc13a9038ab8b0b54ae255d9848a5762b00c04124ad57fe02d805920353a3e01f8e8e991f16c49064bb9991e2ee2afecfc105723c62ae5d12f2b9557ee82782ad1f9557e67e3904b055a4352afbd041055a3eea821cfbd055a410a897d12f209a0aa47e455e3a07e0acc84c5131855e44c48264f31abc63cc2ae5d03f21320ab47dc54758f4e4baa647cc8f0782304297fc18727293cc6ae592fe98133cc482c82ab1fe510263d2947508112ece6048b93076a2ecaafac7a9081157ce78f86f91e4557c63d4867aabdf47dc16855ed8f4e4d6aa81d5030cf157ae115891d8f562472af3c8cf0cf12ec6af38bb1076a2e42af4c465095530261e683b71811579e1e683b7180d55160659544833b49fc0ce925aabcb07f41068112abc7572c111821d1641550e3c181992a860ebaab2d5650e75226e98a889b270154162e08d888f771e8c3dd50ed8f4654148d442a78f221e3c30c82a721da02a410a4337866e07b41ca5475a8ea1bf20a6c3770dc2059c0a6554182ce55049f255e18a762c22902c7992409577e1bb957ea2a7454c9c055dd877a0efc5df491387ae244aaedc22b1d215766aa1802c95f312043ae40c78f461b840634aababb2576c57c83771555576e1b78371156557660fa8adf06fa2a9a250c79d0941575e19e83aeabab110403b55d3a3be07f41a955c983be13fc0ec55338f221e3c3c48355042a550ca9953438a7e4d0aaa1c7910f1e04d4aa150ed815a5722801d0ed0612400a870cfed21c20c4488b55d18bc6110aae7c0eb095557361bb957cab9708ac10f82251635572630c82a6ab8f008c17e5137ab8e44dc0fa837d12d9571e5008a5d06ee25baad7ca0114ba1b1453055a187660f241e58bb4a9ff07f4ad052ff96c208645dc480782ce201a0dac3cb29fd028e10e83c92b5e4bfc0da40a18146028410a418f8f221e3c16a82d7031d467e3c8878f2b72559c8cf55c58c320a8aae1c0ad042913ee27d8756a68f07ec9a355c1805600a417a8e8cab7f13f42789472ab7b090c1228a4f2a4228baacdc1fd2b35454e8a99414ab7705841aa49138e1214f40c48912aad31b143d19568ab6f0684adb515d8a7606248ae4c3986d630e2adcc6190541517e370816728be))))) (q (q (q (ReplayFast.packedGroup 6 0x15742b08cbb096610fc0f5446385ce168c237853288b715842ae855f0a8e32ea21cc465090d0e5635486ab29090a6646a947083e3109423385a283d712a4255878317f106e606984888257068499440038ac615842ae8003195502de2a49492800707c4001812b0ac215742598a7b14f232fc2a48c792339000e09581b9000638042b1855f0ac215742598a7b197632ac53c8cbd0d8602dc3c1865f09d20a6429a8207095502de2b0855d14f2158c655855f197629ec09581b90006380425991750952081c21f8299016e07ac27485330c22168a05bc1b91c02111c22482991c8602dc68842e78e2e1c6c2d142d18f5a4612167c0eb095d0a6622484471a22390c73480370b6a3faa0f9c7ad0d1d06e670081f31baa16a40dc41f39c0207cc2d48e45096610a443588932cea39ac0f884f103d507ce14c81f31ba90a5602680d683e711f42428ddd0ac6157470085a9085221b444684bd0cd621c4458886b22de000c2af84b308b607cc2ff82950c9636ec3918540853338042d48dd5085221ac43b94471bb2380469185a92ce603f42248cfa852b158c2af856126e244b49a684ad195107de191935283e7158c2af809d0c1a118a04fc31f28d501ae446887c80073754700806b013e000c0f941b9ace206e20f9c4b303e207ae243846501fd06e62b1855d2cc9000e2d285630abe1574214886b10da45bc44684bd0372115422e845b0006023c04e858103d616947f58de90b1213d40f8934d054a350419385f524ad07c62af85610aba32ea0f5c5c31ae106e66ee812b8abe15842ae80ff08ca32ea07fc5630ac21574655409f80d638042d285630aba027c07f803d1fd610c4436888d097a19cc0dc85c309e2361207fce010b4a03fcb3a889710e210a207fc06b013e03fc2428e0100d6158c2ae812b232e21b444684bd0ce606e62788e6a825716942b1855d085221b444684bd0ce639ac27a8d6281ff16942b1855d1a36170c69a86732ce212f204fc06b0bda091c2e3809f090a348a04fc5a5008610c4435916f013e11e46ee409f8ac6157cb33406b9c0201ac6fa85bb0b7e06e4435887501fe45bc40d809f1a2633c4b3480432cd63424686847b09f233a4a4f8cec813f21b4446886b22de158c2ae8dfb2cd212fc25e80fd013e346c23d8d7e813f01f401b8875103646e429b87eb0ee207c40f58767013e0c9c46f827f0c5a021474287ff0531027e2b0886b10ee158c21c80f922de59a42d280371fd621c446588750f9609fc13a809f0af61a7417387d9122e1f1405380a51b6d027e429856110ee158c21c881b237208dc08d841b0b4a1dcc3b8876d03e207cc04f831129ba0ab43138397101a0a242ec884d0671027e41881f70ee60b44429856110ee158c21c881b237208dc8b796690b4a3fac8b6841b0eda07c40f9839510220b3c095800f013e181c14a42cf8ee61dc447f880f059d204611b87730ee207c40f981f7055a189c04f880d0f6a04ac40747cb81f223ec2b088770ac610e411b85a5006e3fac40d841b0ee61dc40f881f304fe09d440882cf0c4e203434e87cb001e023c3ec87c5122f13e469747d99aaa35346a492011a791f160e98c50859f08dc2d2841b29ba0b3c40686250ee21d9c8b442cf8b020b3a173c23710ea206c435841b0c0e0ab440694dd059f1b04a634299864e054a144c69d06220b9a0dcc5a511ee344c6788043242d03fe43888b11bf659b46f640b78ac6157c2938e5d11ee21ac8b7966908ba39cc04a84851a6501ae7008df5016e16942b185610372014c035842910d621c443b8893116210e4b3a966d1c9e394c27c80fe83731694a69967724ee03fe2df8d71016e45bcb34807903e207ac0fb966328f2596c43a881b122e03fc63e87d5055a1f14021947910ea206c8dc88711162232c3f5881d22da01e42d287730abe07c40f581f70aba245c07f87d90faa1f5c95b884923ee213c8f78299059e31f43168d611a8a3a142a086d1037215ec34e815702a6552c004837f04c60a226b0c3271a8931f6a3c88751036237c6a24299808646e43b681f10c0e0ab414c8c7d29b9245ea4f8d44816f59dc03c87730ac6157c0f581f70ece362cb3194792cb621ac43a916f0fd6206c43b8d610b76363493b8d6311be19e447587dd01fe245c05b82ab056a22fc22e8dc11c663854a4e8e5e9b1b158c2b0805300d610e472b4d619b1651e4435887510361fac8b780791b1a35842d280431fd613d47344d8d8ee6158c2af81eb03ee1d9c46f867911d61f7407f8917055602dc15a88bf1b7e11747188e130732492c72e4d8b9b1a39cc2e18d8aacef03e42d296729fd710c47f596758abe158434d84e29b1b16ec2df8d8cace7158c2ae84bf2ce3223c214566d8abe1574b36566f814e00b2b35c55f0ac21a6cb359216acdb1cbc2a0566b9fd6138ab34c5630abe181422d54478ac61584a235667812a1172b32c673097904ce099802ca84f21dca1356638ac61574a3c888f097d596e2b1855d2cb5598635282e8acbf1ebc20844618c0a1182b2ed3230b0e4d5aa6bc4bb0972318a7ecc4bb1fb13f46110808529ad3dee7e8832706223dea9a7c3a1269d3f467a183131fa103b632e918101da0b72359d31b05f11abe35986af0f2903b607682a4acb751e444784bcacb31784137488f911e21bab2bc6a90d4e1e52b2ac21b07b2) (ReplayFast.packedGroup 6 0x166c3258425091e45a42a184b114e22a1c05988b11521150e8b4928d0b1a166c32581a50962167c2ca84250a8618b44e289cd091e02cc4e888b1a46e459c4764543884a109c85d90cb21a23f2485485150b72010c5338431091e21c405988b1273a150a9cfc22f081e08bca52859f0b1a166c21284270db214140e8963aa4b308bc1f09258842f14d410b80270032035a96ad2d515314e3e88f88ec842f109424484d1042e58fc2c6859b0c954b5629d8a8c842f58fc946932d0b3e00ac10b87512a324b549c789cd136e4e7c83790d306223f129cfc59f0b1a166c2ca853b13a14e3e05d8425084e3c8c7868f171e3a3c6c77985150622284296ad28d084a109c4c389a1131e09247e28fbf0a2a3f0a10bd63f0c8e1ebc21284890966188c2589161042e4e3c96a899b13524ca44d252d581764b529c7c59f0b1a166c2ca89c513aa4ca44e852d5805600640af92d4a5cb1ebc010859525ca4e3c1ee925b1a224b74a459622a71f00ac01080270b36165407682a5034609bc97481ff042608348ef8343231d4b96013859b0e2a1d1415292e525b94cb6212842729254ca632795eca5d702ec1248ef2a5cb07fc974525b8f5e0f74aca925aa5ab109c78e87730ea21412542d2d50a7a14fc54252d5934a14e44d052bb8aaa265a526c55314c125be3708a4c8a6b25bc4a184b11492109452a84b7257614d4803c4d1090d3dee0e885048a6b08a43118647138229843ce9007116e233429a899722d2294429c8f7a8a6b14fc29a5007a62a501480352bda2d2294295dc4b11492250c4b78a55096e08a429b92bb0c46191c4e08a610f3a15bc45b88cd0a6a265c2a78a511ef73c2c1ea8a008a6b08a43ce856f116e47bc212842707b25954b1a8f7b030629443818534a57715544b780270032109406b84d1091549de2a98486a453154c24751f1816e29424b7c94312de29642588a490972037452a82290206447e3ed88bb265502de2128427016d12c633384b0a0bf28c4384812b14a1401e5289169132d12c6211842501ea12c24b7c943010a25ba3b0c761223e415c1568fee8ec3417c3b09006a0bf0aa415b905ea3630a3c87451858cb612a28b4c19725a944c62698488a257131c25450e991da4d8c5a741b5a2b24b420bed0e9036a2cec0be8b96a1d330bc61b88ab1729439e1e88d4898a73524ad08c529fb70dfc1bd8b669ea33e1c7f9832722453cf679e83231a993cf67ed8f51061a3cf27edc30b064a3f6a805c5530a093fee1e29152911f223c2604f81843e14ec7c04ff9877250522a6c54d08e13dee29f821f25c902be05784708a5714ac28249179ef6245a308c60f0c221e527fbc16506d64f9a7f5c65d1c553e9e2aa84889f1b0b4c9cf843c9f1349042d186151f653e0e9d0822d042a045c0649162983f183c30a932695ab2b5460f8c2c9ef31624a2d4ea7a69e10343ca4ea18a9a45f2742c4ad264139ce3a984909cd7584c734d00b1ff2169c7fb4e5f966e0ddc5fb4e5d88ce110a61fc35d187d395e1eb8c929ca71dec9934e4f85460a7c30e83aa9c8b03340af4e4383a25622719c4430b2211c2709c6151c2538c634e82ea9c571eb43484e158ef21e243484e13887a0a8405482e09c034c846fdcae9252137b602092bc9bd312dc5b54ddd82ce5544aa34dd986fe059c8d895469bab196cae84dc181d20b82267c0eb0cb6133c8ba4dbf8c8e1a3a6ddc0d3265936de30a93709b1b08a4aa948e391c619e26c5d2bb02a536161d89131248924164828fc9056a3c826bfd075061e3dd248bc9171ff5133626682ce9ae3436479182b3209d358e137917100da3eca6b0c89309cd35561888323064e3de26a6cd4d061e0c848734d4d9f120c247c1482d905a489a2f7c53d0bdd105606b916b08293526a1695a12bba2eb26a2c2b526a5098608d82390d3a048c40687b504c238aa6a0c0e91a7b08b4069943c91374e040c3889b10ae12cc401811701664ffa297c4b91f4d066e0cd84eb0a5d34d62db94969a6740f4830838f20ed34be2e0916a8267011c09947e387e605943f14d238dd2346e1c58352914f15bc45385249a27092474a4d118f621042686c715245134261898fca99f758dc957470784621c1a678c7b12a2d33b697691710d2133a61988386866f0efc19b4cbd853e02a4ae14cab84e609d475c4ca99d424052652c7830f1e1deca5491dc98fb194463cc7a7265612ec9754c758f4e4cac25d938e97f304a4b304b63943a02fa510c4890c26124248bc2471ef643a41878f8c91fb16c42d585b52255237e2d58ea6817b00ec12794310179225e1bd8b6290fb2dfc1bc8ca4909b16442c485fc908f125438b48318b2a16342fe48118b2e163c2fe480f84865902345ce8d0d151ffe01c81ad01891f66011801302bd1f2e0b392f28ee7588477381b11e211dc601e842a8edb08ec04987b48ecf09f40ac40638472018a39bca2111ed1c5eb0294788d5744d494f96068ccb1e7c1b888fd10c21cdc42f46278d36139a19bc35f05ca1b8c385833711f254ba2ecc4b302050cde423884f066d15ee29f821f2675150699591cf2be913e61fe86650f2911be746869088c7087c8f84003800603fa22dc0452cdd07ae118840e8007116c2ae856114f229ec2af8cbb000612cc0f5958d08ca121c2e0865f18ea118a0f5c55f0aba158465d84650abe)) (q (ReplayFast.packedGroup 6 0x21ce4a187df045200844f385d914b21944b1f86232bd91ff60d18a4c8bb3068c53082db8c8e10942a990068347068c16d85d88a47131c33042db94aa0b6c4cb85370a724af20d1c1a30c46295421284b30fbe250c291848a8fbf12cc25d84b714b2198452445d985b6265c2aa81a30c4629543ce802113ce58fc05985231286036c2b5c229275e15ba291c2db0373034c4cb41a394aa0b6c4cb85230042279c1fa81a3037217648b48a510a7215ac4b78a5c8ad71e742ae88c7239a15aa0dcc1b914b2295416d8997084a12cc3308a49096e250c0698fa68cc3108c2129184837306e42ecc2db257506e652a82db132e45a452885390bb20b6c4cb84d3084a06e22ecc02113ce19444a1822909763ec216dc2db14a9148e21284270e16417a16dc1a314ba1e644b7802113ce0fd421284270aba087c29f856d116a4734463941920bd068e01089e70846109432686510ca629648958a4881db1324ae7402181da17640d1802105b6280224dc21f240a22dc466853f0f3a10946d180b30916188c78542db834603b42ec802114c2265c2588a490b3e1634211842507ae0b6cad786d907da444c24a910e85b703b42ec81a30042265c213842505b604ac5288a6114aa56bc98742db81da17640d18021146229844cb84b11492009c2cd8a550ffa12d452c82a5262d04461e2889a8043109c21286610256008454292d5135d00863308111264e008407482e10b2a09bc9ef844f244a02cc11884b107fa0b6c3d894a525ba4d748dd937b06860e846f7919485b716342cf86d9084e109409588b109360b6c51289b7142228541ec93f485b71f7c16d8a9527ea2a2216dc2db0a451f7e1eb83d313b9148e211842514d62a64362925485b7368c231897903da0dd40dd4287953e28644ea8a91153625fc4d483d92bbd044614380e9046200643c783fd0ef619848b081110d260e640c7865d084e109409584b104621dec8b083b12a2e1634ac38231016605841ab858d003245ac2cf84250db2126ca34810d090e14dc45882db14224fd450a42db9e9206ec4bf8973096a25f2088c2310ef645841d8951706ae19742c695870f1e109407483fd0b2a0b6c08880b327d608540c1849b28d2043424385371162118c50a897d0a4631ba088c77b2a2e0d5c32e858d2b0e00648b581111e1201e44c389c913aa27743cd89671f362762330c231004e166c1f582a51ca645820d1c5d901da1f7c05b922107ba009c2cd82a5264e1e3c07486610f5e545c11883fd005616540d193eb04291f7e8f885d9132e295429d821f0fbe12c452488318c46191c52c864f096a3ec23efc0ed084a154c39cc4d3090d1766076822d01d236ea29acd551a99126e4d789a9131e167c2c689ab10621b642fa86c521ad085e06b8f08836f08849d641038f4206da076c1030a6a03b410b41b781ba12e432785f50fbd03b61fe859f00421634013859b0b2a00640db849b12c6176439c81d707b60a948b589671e12192c23f865d01da4ba42a7937b04261c848ca87f3868609ba39cc59f0b1a00648b58967130625b44c086d907aa1b141248ff48bb308bc2c6859b294a192c2c6801922d6009c2cd924703ae0f6c1528f0912cd126e0db88bd12c506de24d81b7117a26aa0dbc49b036e088429b88bd131e26741bb8167010a05fc8b288b9229e269224dc1b70962167c2c6801922d6176439c86d90fe6499404286c50b1a00648b58423084a345c7708edf1d4608dc1248419138a272424d849502991fce1bb82210962109453b89dd01ba2a049328167010a09240bf8ddd1d3a1fcc24a930c8e7317640db9265010a163400c916b1a2627622ecc1b7096228945038a0d24ca07d4042816701ba0884211879906fe46240bf85ed0fe6114c3ed85d8820714d410b8739036e21cc4ee859f0b1a166c2ca89d10962271406e821b096e4c5445d87db020602144b34873834a009c00c80d7036e12c4439928d1292287c1248a1492934a340d280270032035c4a48a1f0492281a4a4c0bb096e134478c4873836e0694013801901ae21ca49bca2514221e6c31683d90bdd21ce946858d0b36192c05d88731de63c843168249144921ce9758a1890033acc1418ed48eab200495147398aa6085a291c16714f506de4aa894912b21ec429180270b36006449b80d7036e0a9497481ff22c21ce43aa83ea8e734a9c8bd8f08836f25244ac87b10a461094213812b036e22dc4398933043e4b944b0920512b906de29189331292256449b8a71084e109409589510312009c00c80d70f62087c29b858d23de23340db92130aa625843ce87090e761ce431182b9254e2a1c49e916b06263c241cc8fb4950f481c7dc494992922572538c3d31279299e3169414929314dc29189330962252425a864f0bea52c2291c53712ba24f44a686e10f4612c44a4837514ce256425a85f50a4615aa533c375117a4c444b083b1125e0894ab442178a6a167c2c68019042e25544ae8a6722d222f44a889610db224f48b589370a721b14124900894cf2574497837f129a49944aa8933127a150e0a5940c842f14d410b88bd0a8522c64588a950f4e2a6a458c7a10f462a422a1d39f22d20ff42cf8021004e166c2ca85430cba1ec48aa82a50e4203b47d9826f06864aca2a1c4b10b1a166c212864b0a862a7c53b848f01664e3c54c45438b1a) (q (ReplayFast.packedGroup 6 0xa8c2c6916b0e46167c2ca842702f61fb43f787f5113a210c47f93fd2a8e154c282932d0d761bf426d89d104921094196832f1e8e0f4ca1744db8b9e163400c916b083210947c58f911e9a3d742d5823700861834218886b101a136c12489cc881f109c3d182252aae05ec35d91650a0a22e429b914e86570064015815f02c6052c4d282250f46052c207832b1265103e1ff802113161c8c20789a909ae126e212864724ed103e076899b0ca6109425a935b0c46265c39c432b82960cac70384b3097612dc52489a886570ffc010814b1316036c1fa816706ee1584213832b0a0a4cb435d89a1235223fc8e681f90a32453a195c14b0e46265a0b1c16313ba058c5128aa113060ddc4ea859f0b1a1b64213832b03461e9411183c7080a335c4328141239a141429b92891531100e1ed89508657009c2cd83ff00420a8c0b1858d003245ac5128aa113060ddc2cf86d904923eac51280270b360ffc01082a313f2163400c916b130600ac1478a450656057c1ed8a508657109c21283ff004227e41478a4502562a34540856104924a2c4ea85050656100c0a58555135d100e1fa8425084e3d1c79c8f4b0a3e0b1c3f0432b844a2a62176d03d1f6e0ab48434287845231d20f6c523153505de41894c482c705dc0d19137050e058c0fa896d0446558c43291cd142a4a2429c88ab1422152c4c7416382ee068c143879f226e27f42c6801922d6167c36c816313024f7443291cd03da26ac2a58a951bc62a220f6c02b0032109c0d2935f02be56c20b1c79f02c607b4a97890110ce100a0f6c59f0b1a166c2ca86e112e9058e362879f0832109c9ee822328fa218442e86650ed21b7436f86e322ca21144278629191e4ddc29b850502825114197832b03da058c11b82ad0b0a0e5c41d82ec850f1e7c2cf858d0b3616544db89672ade279ca3e41778b3e16342cd8595081e05dc4db89672ade261cae689d082ef103c4fe817706ae0a1c24d8a9503ea55fc4d5449b8b3e163436c8427003200ac207815f0a0a45ac4fe8547004e166c1ff8021054615ec4c78a11142a368c24d80b312dd15ee3cc817706ae167c2c686d9084e0064015840f02be141429b89fd0d8a1bcc311873f121a23eca9787690af62832379c58d003245ac2cf86d9004e166c1ff8021054619e6afd90d8850f103c4c0896d12c655f44be41778b3e163436c8427003200ac207815f0a0a14dc013859b07fe008415189fd22d610940bb83eb0256270432582870cf226044b686c522123e6418d900e8cf328042cf858d0db219e452a42878c5a0a1a33cca5907de278450c898f1422194410c855f0e123c2c49b8907121e02cc46188cf1e521bcc33c4a5986ee545252aca0103ea26ac5448a9b0432052c38481890c5a55924e0c40f004e00643d8951701ae16342cd83ff00420a8c8b589c0949b1e749fa49c1933a26ce1b9898106ea25b21b9c37306fe07d24ced03d1f6e0aac78741779a22167c2c686d9084e0064015840f02be1414013859b07fe008415189fd22d60a1c325862d181243f47a88f87016625b44c781770a8e24da207c22f1366103c4d9858d13fa08bc2a5859f0db229544ce49bd884a2bb24cec0270b360ffc01082a30b1a00648b5859f0b2a477c3cb87b10c963c244ce89b712ce55bc4e682250a720ddcabd49b38b1a00648b589fd004e166c1ff80210546152c2cf86d90b2a0d5c52683db1382295452c8f09136e55bc4d989cd137a1e64362855f031a272494586e127ca23e44279419072e0b248144a598b3e163436c8a550b361094325855529c1295621381d71ef529361ff8021149a02cc52a8a5903ea25b44f0879901a6155449e82212622036c50c96390ca218b4259929294b316344fe859f0db2426c362854b1512155454a8539212929562a589fd0b3e163436c859b0b2a109421389b72ade2734362911b222614542aa9120949b163400c916b13fa009c2cd83ff00420a8c11781a50b3e1b6401585952b92065417e8a4d181226dcab791410d8a443482d9123007a4e0a526c58d0b364c4432549fd804e166c1d88a4d0042068c1518a55136e0f0c1ec89fd14a2263a52aca4d0346009c2cd802105460ec41eb83d5077e261c4de8a51a7b21ddc8aa4a4d87960f3c4db4a498cc2266a51cc5470a0928c61bd88aa8a97152c8b44a0d8dc229ea500c79b0f322a6a4f3c6e1139127560b38a808af715ec99d822512c5271645e81a28a5f193c29749c18e161c2451c499d8b3e1634013859b0b2a27441518f08932f15542a989ae92e7404c13a8eb687df0fbc1fa802113c125be23f8f0892c3082c3ca4959808616e4a4194e690f7125489a887b291925563df842892a306541d3487381ba21cc50384b113c125268738c529287464c296489b8f3a4572439c0db01c624f40768a069063509c43547df8b6223da2ecc647237506e6311902e834729542ec81a314c210940768a4909a606e43fe8997043e1f7a3fec0b7004e15640698a208373068c53080270bb203b405b8a5109a6295429b853b037228823efc83124ed03b6211842501d9176652a81a314c221cc9968a510ffa02cc01085d914b2279c4a180db004e166c11487df2852040429d87d5132e47dc91382a313820a3c44d48738ffa02cc2ec8a59128600844f38537285229523feca550ffa21ca44dd3991461) (ReplayFast.packedGroup 6 0x203a051c0a31312101408287fd0ee610644f289ef24da247429b853b096627b4244849108ca191c4f484b513e1028e4f785ef13e2028c20289df0dbe1dcc20c89e50ffa100443188cf10ba213c122842113c604144d882d10c461d1437989e91216563c4f689390e1a063425d8397098a08fc37dcf1905563f02379c64f096a57c22f7c4050ab20414323873e880b028c20c840513da0fbc1f2440593ee1f844fb8709083227943cf87730ffa454442f88cd0df6277a168c9b1020a08fc1218f08820b1ff43b9841913ca27bc3d5810523de217c3798404820b04144f789890166028c3b984190ed104164f7841913ca034c49c87730ffa04144ef86df080221943ee91cd0bde02cc47689e905a24cac4f84105936210644f280d31272028c0eb85ef01661ff44fb87f50f3e594c43287dd13de23b44f48465020a131c2434105936210644f2879f1272594c43287dd047e09044f8862d09763f24813827502091ff620c89e5044625a23fac9f713da10644f2877313de14e493647e18a7227ba2f7c0b301461dcc20c89e50c461f844fb879f0fea26241f4821d07de17bc4f647f5883227943f0862301a624e44f7822713ee028c3b9841913ca0f94a7283ef0e0627b429c937c8fc3120c0518245047e1d4432389f10fea26240e887e11e92277a3fac9b10832279432389f1014602cc3b981a52672219440189ef0ed34a8c4f683ef07c5028e3b989b1047e090c0ce80a32b95067611f82432791028e3b9841913ca091411f858f0b3a090c059876913e2192c24187a9033a424481f90631f72278c1c887e11312277c36f830f01451f860698939097627ba3b9c9b1083227941e389de8ed31da44c4823f0486034c241847d13de24e4848903f1f72423c84584b7013a183438b4769890a191c4fb89ef0a7e425239fc4d109211cf6122823f0e7344847f7831121c51bee92489f28de7277c36fc41913ca0dbc4b446dd8b42163c36c46bd8482405a20cc6bd0b4208fc2c789df08321b644d882491f9510664d8896913be00a411f8017049222f420c89888d7b277c36e86bd13ed1b7636e88bd13111b764ef8969034a00a411f80170296057c79d824506223d7a361c79b14cd1af636289f287df06841f7467b8e7e1d8c39e466585de0eba1b3c0410b6a0d9a330c3ab074e1874896459fac9e366caa3459b969a18b45a845958b7216ac7e3458da032429c13b8fba8a470104291457ba04e09dc7e4454b80820494291d4af0861147e89f909a8963175c031449b8ee64a1a213c3c518bd10967969115035e3e12211c21f043a086c57a43ef848a090c38f83ae865b08a425d938c85b71eac19641ed81ba12dc97095ac834702ec1478f0482c732ac65441498f061d6a076c79d0ad902de36186bd2a0d00ae3c0875a804f3fe4971928880433bfc777401982922a540b1801905b622c200cc149130200644ae822100423a44ad6932b0966009c53940218292167c2c6859b0b2a02dc539956f029200ac01089f50032257414381ec816f22ec3ed8149005600844fa8981003225741108163096e2764143938701762a6c05989ab0c8e26f2015c1490032257454a87ab016e29cc01595ac816f052454a87ab130200644ae822100563a4499584b3004d00ae0a48a9507fe230443391372391009e3308a9a803305242cf858d0b361654ab78149152a009c00c89f500421eacaed88c110ce260411283ef22a100660a4859f0b1a166c2ca956f004e05244c082250032068c3d595db07de49aa013c14902c6108c21284b32b9e29cc25a849b1535006616280270b360a8c0a483f501da29cc071814913024a340b180b7151207d412480192c964e644588a41031a4b4c53f4019829207d44c0802b003226ac20cc15f02963cea1f7c149078e07d2196ce672bb505ee11292c4829305ec0a481630b3e16342cd859512ea08941968a7d07de29f411287a30966549c45d87db119e12cc212855309a613144a68a6301ba0404999867a87df10942a984870c4627241f78a63081f12d499443ef8846109425895cf13d60a1c4a6432d85b6058a195c5ab257e173c96c417b94f605260bd896d02ce0cb40bd8163016e0fbc4c78149142224f450a87a310e645720a4c17b065a0064015815f131e1b840b38219084e285470387a3124a0fbc0b18723083203b4503851f081e0cac87680c70292050c2a4869b0b52284436888ef22b9147e1ab91370a331ebca8b442782c628542598423084a109c49e95cf140e12d428f44278966148a196c17b02c625b428c832d09662854213893d0a4712ec28fc49b1431109e2598423084a573c3fe432d82c6155c50a832b82ce109c3d1822521da553c962417b82c605ec195832d12fa1464291851f1389148e21284b3093612244bf80d3097624ba28fc59f0b1a166c2ca930b2ae114661ab9259226d0cb60bd8163065600ac00c842702be258c28286bb12fa4cb44bc87a312ee22e447d89b323510cae2a9816282f7059c1bb86e102c60cac0d187a50446201c196817b2689136e226868e82f70ddc8b288fb02f60c9437d432d84461e941bb8427080a335c4308865028223ec8e686fb0d76141429b855725122692195c163117a059c1bb86e102c600ac00c815f0656103c196821913490cb6370837702ce0064015815f081e0ffc01080270b36)))) (q (q (ReplayFast.packedGroup 6 0x8763d28a92830306041228243004249fc0518241043a26ec4c289cf030e087c19a88af202e0e4c16482c705ca26e416089bf2442201a172c2e513690cd61228243004249fc3fa42c18aba028c1fa824504821eac9b7886510ba07e436d88c2843b06041228243004249fc051828f14760914121802124fe028c147829105261fd4121823f2b960914010927f033a22c423e86470906423c8458a3d212212d438b41e98bda3f420c0c2450486008493f87f50581008601081e903021af41df80a3043a264c29f8a3a8583090c81f402181460efc010821d851e090c202903e82d7294c4a084b7148d00861df8021030228bc35e81e90a6e10142c7859d066a192c51d8407108621844328197113e1f74a07893f033a14dc1228241016611f424188ed0a6628cc3c0878322ae12a451a820d0a1a0d540b58a2683d30efc11f8243121600840c0821d145e07a420286bd212a153c51d8a3704564de210ec405077e028c121885a83d3060420283bf0146090c0f49391132507a60f48181080a1af41df802101460874517828f030e500442b8855109e200c41989072caa1b0c4a08a57260a2d3c523421d83d2101435e83bf014608fc9b6885d10be47dc42788292802087416082ad0a8e3fba160c3bf01461af49b6885d10be213ca0088cd0a4a101435e867b0d76060439e89fa843b07a40c08405077e028c2c7859d0486415c5a78a33043a4164160864b260a203a10ec1810d7a0efc11f80250486005c3168ef1147a035c23d84ce83d3060420286bd077e0084051823f048607a43798021077e1af4202818103d2028c121821d145e216e14790570a4b238c242833483d3028c4ca899f13261c2414793c7031a07a442b8855109e269c42d883310ba14945a788c108aa133c4cc46f3949e28dc3cf828f22a63e9415c8fae843b062420286bd077e08fc121879f043a4e547f293788303091412183a7032a0fbc35e81810753219c29f86f28303091412183a7032a0efc47180b303021af43cf818307521c0c202823f272a23bc485c6232b9523be9be822b1345219e4cf853913451bce29e8a828303238c0c083358de60efa0c0c24504860e9c0ca80b30042265435e83ef149e14f44338a2903060ea4381840501460fd4120848521c6415c81a8a53066a0b243ce818091c710140ce83be880b1af41df8021048a090c1e783d9080a25444ca46bd877e0084122824314be1af41da83cd148625444d646bd877e028c12186bd04b628b44339391148523063cf963d26da24c2458c23f1f7122be122906290e7034c4c243bf877e00844df89db1376273c3cf83b90aba08ac9b7886510ba028c1fa82450482090c80b903f20c6096c16482c7072226e4a0c81f90db71b6cadd4843948614e451b4223a2a24dbc111897a877f0efc4338a2d048a090c1d38195135a028c12d802114be090480b83c914450efe1228243074e065401083bf108626541e5898c908700841df83d1137d0efe051884304b60efa421c86713710efe120886700420efc1ad838120590efe120823f1f464d4c81840218146091401482410486005c01088af13b6096c4588403130a210c4da83d70296057c7ab4021814621cc328858f0b3a008490c864b048a08fc120824311620fbc20188671456264451689b90a7a0f643cd862d206e3fcc13b83be9163028c439865107ea22bc4ed89651376271c3cd870b0ac2275c37088c511f617d41bf964e915f163c2ce80212432192c37948738b1e167401092190c9608fc12195cb13a5219e122824104860ea41d387812a991bce11f82432b950efe4718f0a820b08bc9cd4021820a0fdc051823f0b1e167412082430042192cae589db126a274c3ce82290976474c90d9315280a14dc4c289cb045e15940cb881103ba239cb044021820a007c00b83bf0042276c49a88430f3a08a404686f30b42163c2ce8597138e55bc3f0c1670f3a0dfc370953f27ce1ccc95446f3847e09047548e9904ee275c7e889c680431bcc3f080a3048a08fc01282410486005c20183a9074e035c3c0820500420d54433825b1459219e05183d904b626421dfc2450486219c49a895f100e0f641e183be90cf091412180851086201c4338a230fc20f4c20189ac90cf0f641ea898d048a090c20187e0908716842c7859d0b2e55c2407c993017624fa1dfc93f080624c2082ca97020a284c1228243077e0f5c51d84031345041608289ce8ee7007c00b808d0b1e165c2fe8772900f007c11f8241002e3ee480b808d100309d475d4105952e041454786f3804a005c98880d7033904162c7859d0cd618b432590988147041405186f31022113c3b947fd845202140f647f58fea1ff44dd83d313251ff61dd83bd13091fd64da89fb078226323f0c7e1136a27ec1e18a228fc31f841df83d513751f864ed83bb14851dce11f82412c111da63bd81ff23bd085e11f80250486005c10b473f915e10a2386c39306660cd494b46f38482090c8d041058146090412191a102091536012859d0916153424846df8db60d52082c0a3020a1c04379870d0dbe255c25b8a6e8e1b090411f881128a51bce0518701047e09041218017151e1b7c7e791e68dbf028c08286df083310644a946df814604142f7c4bb097229a220cc4b5128d10164df8a5f078628ba168c8011cf639e2082c0f50cce) (ReplayFast.packedGroup 6 0x6448f48af80324a5243dc0191d19219e00c8b5290ab00648f5483b8032458a016c0190059168e00c85a28b0b1cbc2ba40bd8dba08fc1209609004200a400f8243002e161405e8fc71f563cec7e585a9011a057c07c81a503a23bcc0498fbb106700f45b18430817b1b7411f82412c1200841228029003e005c42a883b106609dc83890d7011a057c18885b701f206940e880bd1e3d20ee42a86dd047e0904b048021048a00a400f8017204a404c7a990290b5a0c44046815f01f206940e88f01017b024c15580bc8b0b1b7411f82412c12028c12282350486219c224858504b63e748129013202240a480d90190d3a10749a982930655161611f88670dba091443d85851f8e3ed47e5883b1f7521ee1228241204a404c8149019107753d493a92be8b0b215411f86dd0482582490f844910ce028c122823504be09dc83890d72162429c34e94f5083a4d4c41d82930b09219e0a086dd048a08fc4078f4f04ee216e6848fb48dbb08fc12086dd2c39215612082431087412c13b90108dbb08fc120960900421b743a883570d7609140148017071622f492d815f089e13cc224868d107e210c42d824910aa259242dc23f0486285c9b289b490ab09244c289cf138e052c10c87a328c1210e122823f046a090c7d58fb51f8e3f2479d8fbb1f863ef4303841b0d4a0caa41fc0a3047e090c4eb81f52c5e28fa419cf3b04ee3dc2407c245047e09044038fa9061e40aa403c245047e09041938f9e8ff3091411f82411eaa3ce23fac5b10f8d1cf6091869d107d1c360d7964685872234260419d82c2067425982c30aaa034c1168021004a1124228927d1442065c1f781db09ea0f94a42878326f51c1e1c4836313391bee2988a208de70904b0e46e78f061a4236fc20912c1108610f84208db716c443d46c387fe252235ec3b11e7919ee3c88ca48a831c4ca9d4403845615020c7c18f08051996a728020872316841c8455f833219922a8d4651add14ce01d8d348a5f16e446f45258f6246ea286c0a5269d13ee0018de4899f006416280a3251d01762af805c891b0fcca9544218f3a4d0a203c65d1ffd100e30c919e87670f5cabf43938ac21b9a1c8c6e922fd0cd610c920486670eccaee432d81e65752164cae918c90b1e1bb95308587562c0ce42bf80420ec41618a12833b034c0ce416382c63e747db82791d290af68cc8fc0833b067411f824309aa097637d9044833b273c0b080210762067412e822b26de21948e689db137603b41f785391395097612282431376100c4df419d82c2028c2d0823f0b1e06744ed89c7137e1e7438587b119e21c1c1ab89b512ca275c36c89c3044a059c37086c501c63d649bf82751f9506761c6816107fe0f94010416180420ec405183e102c2067415e828f137e09744e742bd833a0914210802107c20ec45178a3b04bb08ac48e84b32b5506760108245084205840c083e10762028c11f8241033a26fc49a822706da1004432885d0fba47dc12e82bd116601e413a91e72582132c4e142bd8f5a273c25b9319138509760108245084206041f089bf06da08fc956419d8042028c1f08245084205840c0866b076208fc120828f04920a4c1488929145e24fc7ce822706da097c12e840110c221140ce8fba844708fc12186471e110676122823f1f6a00841d88235033a3cec19781d10d3a16d4779880d10d644d20cec245047e3ed43918021046a0c4c09180411f961ed43a888d51f9206362d886308303028c4fd828f1369058600f823f0482090c00b81611f56404413a808d1d690586122842100420f841d880a326aa05840c68181137e589c4e1418180420f84122842126aa05840c682490301063601083b1014628ec5298a6906da2d3c41791f710a2217411184010ec64cd20c0d355045a1eb401083e10762028c0c08a47169e20bc41482bf057a188c05984d70a990606122842100420ec4051936f10ba217c8fb8829169e0afc15e8a330c4602cc992855914ca065c27d943a82c300841d880a3142627fcb138a048043028c12182c7033a4e44164819d058e060401080a307ea091412085590c8e0cd44e793930abe0634196893501b608a41c880b30726270c32984b711da1fe43ea816123ee213c1aa8903238a0ccc4dc439385924dd40104391804206042ac82c90f5a191c8ec80250b3a0e4423884c709210e4616480210c8e06042ac84d109190cb601082c90f5a060432391d90ab200942ce935501a611c4b2442c9859206040698181059208b4010832d0aa24e6a196c32d05920604012859d2b1e11c2196c2c9030200842ac91308593060401088bd058e22bc164819d01460fd41228241048624d44e989bf01b6194411387a9266240fc80b8dd110ba0e441c987cd0e1a230c0b086df13710b260ce82c70146090c9c8419d858e0914121802124fe028c11f8407127e26ec1968a3d059228bc45895cb033a40fc113862308fa0a4c148852f21161c5c847432d848a090c010927f0659101e1228243004249fc4dd818101a60b1c0ce4405a9d2503a1dfc0eb22e90cd601087ad0302191c8ec89ca865b08fc4dd86472b950b9678282a91de50b1e0c08021117a0b1a164c021117a0602163c2c7048a090c010927f059227ec1e389ba85930b1c1da83b313690b1e1228243004249fc51789ff077626fa160c7a70659)) (q (ReplayFast.packedGroup 6 0x60c25b801f030225ec122823f002e023404281b99d2a4d2475b41838372060a0f6d0131f3a0c4481441b980c606040a681b902d5053e91886d9029e15320dcc9710052005c0dc81ed02be26640a582411ea608fc79d801f0b2e3d94a3c886b10ee22b42218f6683db008405183db13860a3c51941b9848a08fc1218fab20760c3c2808f5a8307018c0c0814d014605ac0108245005208fc12180170306057c1ed89c314660a3c8278fab062240ea0c1c245003e08fc2cb891703723dd44078041085621ac43b81828373091411f85b5085221ac43b81b9064e0c4c7da41b9848a007c11f85970ff2060e45684431e890536071814d00c6060c53784b7151d060e071822707fe060403184b300420ec40c1836d02c210041f2866510c2217c1f787770f064adc41488cd0d221a3c2f68623037212dc3d58a75196e29920dcc5a10b1e16742cb89d1057e092407e828a8307018c012801701ae0ffc01083ed07c600942ce83ef08e212cc32393608303038c0318a05096e284a071c93b0302257c05189470ca6018c001801f047e00942ce859701c624fc1f78471126a09247df849508863ef2071c0e31296256c47c86e1280506060a6895700c612cc012859d0f5a254c32385530922121c23885410d7624ec4ad814f02d608ac1b8868d0bda10220a7c021004a005c72a414d8832018a071c94b125a256c37083772a5d018e0718062828f3dd47af83111e75038e33588110179018e0718181029a17bc01083b10b1e0094121801700c6060c0a38985132a264c47083ef075226b432384d10829051e11480210762028c0a3814f01764e1c3ed88bb10c64c549b78a5f145e1c54ade414780420ec429d814711c226fa0c1c0a301b600841d889cf1346294c10e896e80c7038c0c0814d0042028c03189cf1476268c05d83ef07ba086c9c38a83152e1f5c0c483a923de5952031c025029a005c06b80e3030217bc01083b1047e090c1148063130a264c1f783dd133e26b40dc93e880c708a40518063029e02ec9c387d50fae1f6c44291ef11764c540f68a33148628dca088455030614dc323848e83071c4c01083b12426060cab541ed80420fbc1ee8a8a829f26ec1f789ca80c708a42ae80a301b600841d883f5031214ec0a389bb1386248c1ee865313b626d498a879d27d21c24250930f116a229c7c0860511861b240314147845200841d880a301761d549c340e38302053401083b101460fd449889471242254c49f821f0ac6038c32983ef129e062429d893503da0f744af893b262a1e749f4870909424c3c45a88a71f0218bc31488c300c71b044038459029e051c2ea806283db00841d888e1128106060c0814d00420ec40518931128e254c49a821f030e0a3c5a78835105e473442893730ec63a420c0c14d0146060453489cf13460a3c10d80bb169e4d8c9c34181804a053400b80d7071a17bc051822303da26340c089b5017643a2111c0a3048626640d189c283db00841c683eb004a005c06b8029003e088c4c2815f12ca02340f2c14b010a3a2a0a6c5ef0042028c12181ed07b60f840a689db0f3e290a0a6c02103da0f6c2f780a307ea08d40f2824b14d224ac509865314f225ec0a68a92849700841ed824b146a00841ed81a507c2092c519879d0fba1dd43818709146e028c32980210a9e079c22a93408fbb1b8451f47758146194c3ce82290aba0fd44618775118e22d43ea8837111648dc47687dd0309092e05182430496270c3cfc28f09a24112125c70b0f3a157405183f50ca6092c41a88c7169e0a3c4e385a10b1e16742cb86e12add092e3ce898683cb00841d880a3128e254c49a893f0f3a1c2c1478b4f106a20bc8e6885126e6079474841ed8bde00841d881ed12a657ac4a041ed8042028c0f6824b13022a5c53483df1476273c1479629169e1154417882b10a24f1c541424b80420ec40518a4714be0f7c51789bf051e58a45a78455105e20ac428824b149d07b605180db0f3e08a43ce8981148e194c5258e9103da22d4af7827904fa031c52d47dd806201e405980a3047e09041219411169e0274a2188830fa6031496d91e70d0a3c223cfc0210762028c11f824114a61e7cb1e88650fba22cc03c84d123cd17be4ab85ef134e028c5378a8f004225fc54e879d1306295c1ed89d3147a0a3c5a78835130f4734ad64983951e260601083b12bd525fe01083b101460f841ef8a57147a274c9b7828f23f117be051895701b62a3c5378021076217bc54e897f14ae1eac4b789d292ff008405183dd13a628f405d91b08bdf4ee405d89d2883317bc20c497d8b76192a4bcc0731f2d25d629e963492df02ec980496d9182076a4b4c0b10c3e0a8a4b3c25924be17840ac496381e600b246fd21d11bd1fc61d7821505a61fc2453c189043e229a000c001001205524b0c12509cd04aea05847b025525762f1964492a30f54924494d89da1ab409f401980323e224a4c0191f0504ce00c813288b7006422d42e780320b9a345c0190d1511be00c846e927b0064b2149398032594249bc019274124ce00c932e925f0064b16492980325762492c0192a89197e00c865e923f0064adf491d80325672487c01928e5243600c941292170064a04490780324f42481c019238d23be00c924091c700649ea48df8032467246ac0192745230600c8c3a9163) (q (ReplayFast.packedGroup 6 0x3894a318e1a84bf353c13f8cee82a748240a9812504bd0a2e22685370aca159ca5b854e849b111c0068e1f1c720a2c6be832b0a0213cc6ab8e510082049412683a910ea1fac0a881af296e34b21d4c44710d2355a126c44702f20932195c447051635f471c800d1c3e14dc72c85b525ae14146ab9299232e0c7c705886b10e2048c34e811b11965334a7a836b0d9d0a2e00684471c3e09fc126c4511a0d08ae13f8d0e841709fc682418b8bbe110a0afc00d1b9d020e023815e801b0a2c12c878f0efa15942b3822b049a056427985bd089a49ec195800d0106107c6798d7b1b0e1074019805b085604944358893070e0cec6ba823d29ce1ed41d48d808107003401f82370516096412681590b7a49ec335844d09e6020c35d822b0ace4a441ab855b070e0cc419d8da9041638e46718d051c7a38fc704841d00b61a9418782e903ea20f437e87e9113222443e088ff02aa055ca3d818b02e605d429d81f918c60374261420b849a13cc006828b04b205641c3833b1b520e2c01f85bd24f61134120842b10d621d408d88930fd636940ab81a51b520cc43c7877d0406082c34791610ea20f841f5869524760ba4a618e111ba63832006c24d06560a2c12c81590b7a49ec22684f3001a08ac2b392910f1e1df42b28d5319de355c6ae841b006e10ac02d886b1a7608dc1c3833b1a9625640948d590f6a0ea604786130d1d0cae14582590a9a0562144c1af1bd9093611582890a5609346fb42bfa99211c2144c00d0a6e141494c84d905161e3c10985650ace1784226828909122884a61801b1b310a262f085ed048214dc15f8487255e4b2c0f682890d2a35cc7018d4704b2375c2db91972c0221ac438811b11963724a7a86d1253a1cac48c42bf8f1e1df42b28567014e11c423e868f10990036115828b0a6e1e3c3be85650ace140427a82bf001a113434784870922213472d400d851608ac28084f5057e05042b392910efa114ca76800d1cd60cac02584770a36361c28a83a88a3708ac28d8df68a2b0cec99e90db22aa142a195cdf719d60a0c2d042bf8282159c94882bf08a600342418d24857f09043c2878b0bc24abc0f686b905270cec1c3422b8516096422881591bee14dc195850529da08ac93c804719b6113c034824104261df41018565022e2474065802d023a04c41c3838b066245842b98deb07520a4c7248e091c7638f43aa83110a2a533c4544293885221ac44982bf0526386215fc7550c4e14e429e82bf17490ea66bd83a91aea537c21447558d361d547048e3b29ce0c44a4d82e88eab1a6c214806310d60afc6b045738f0a1df410585650ace530c30983af0eae0faa195c28b04b211446fb8cdb02b2113c03482410a6e1e3c10985650ace136494c84f51a8e1d54022808d019600b408e832b090e530c2388fb30b224d5a195c41d086a4b2c23e822b051235cc11b8e031bae37246ef91970d3a21ac19585730c1a36ba3aac5370426080c2b285671442004c08b808c8e0701046c546dd8a6e34ec6bd8d871b420494364c0412976055a363c6150ea2192a2aec0fd0e6d0a2e2ae852b08a20a2a329cbf317ea14e45fd428b9b2e35cc13a8cfc8513159414494ab05163572317c5b7062250d22b1c69b0d3a158c6c345ef8aca385ca558e6c8bab1b442c088d08b4314dc6c88d7b1a3a00340a088f10a0a158e94c8d748abb14ac6cb85291bed153e5108491002634ba2a6c5bf0a6e15942b3916b002601342268a208a5714dc2b2856704a645dc91a93ba8a5309dc6b944a184fa33f220cc27902b11056021925688030e6470b43efa95637aa1f0c5c10f261e14107877d0f160d544b388af0db10ea66c085151b0d0afe15f828909ea0ea428a8e61062238321d4ce6f0622384215fcd810a2a361c94c84f505110a4e4ac8e6082f7059c0bd428f844a0ddc876428b9cde0c9c6c342898512359c69d83111a950a266f98e19061e364212fc1b11c5d096e02c805b19b5093628d8d7284971ae42d14235803e31ea115c5a90b5a364210ec69b0d3a38fc94c8e08842f14a429541ed8c7e19142d141a3802649720c0c045104105ae1fb87b10d5d05861ab8cf106c5053e0988e4281af049427240638b72010c95040298b6a1cbc3df9216804b16f46c4401f974a14f4638401780520094511814f003e08fc1208017141607d4046896b0f3207a4b044025805224ec012802900c600844c683e102c227fc50b87a902d5009605180291276249c0d28021048a08fc01282350482090c00b80d7136a085c50f80bb03461d441268f051e023c34791829304b6097c34e880b051105ae1ff89b500420ec4b1e886510ba200c427816b131a0f8c05d83ef141e4a8c509416b936a028c01083df13f64f1c9ac8a0e829f00a449d40e38e460fb2014c0630ee6038c00f80170996023410e816b030200841228029047e0904121801704f209d40a78fcb1f563ed41c583131e76057c0d283db03a220fc0f686c701fa024c419920a844f1eb46df4223864e3dda10ec245047e07ce83590c706223f020f6c245047e060e7798f0d06223c8a0c0c245047e09040f6416b848a08fc0dc414f848a08fc0a6d0891f6e0c4483040e3829a018c32d84cb01c504061148100829b204436e40e3804216842c7923103e61b62031c0210b42163c03184b3029a05ac0a7806301c6) (ReplayFast.packedGroup 6 0x5422239c00d1bde13c423c8ddf1bd60254a84446381fa1f1a22cc09b1a490fbe02e91911cd9026e04d83ee883301740068def1af616ac95c8d8709ee4a646c882551ae9100602e800d1bde4ae473184f72532399412a8e0e87df379c00684811bdd026e04d8ddf0417003423d8dee813712cc14585670136114c94896088137375c67e84471bb60a2c1f7809b1ae60174a3c88750fd621ac43b807d010a00dc0068def092a10ec2bc87170016023c3e281551a8d026e22385ed001a37bc2b3809b1afa016c24a8afb15fa2bfc24286e10f461bfc6c788ff0fea4734112856c813702cc0068def0802082c2aa809a880300346f784851bf90fbe2598e4081371f7c43a881b00ba537415b886d111a18140068def0ace125438b84c1097e026c33a862d08c6154c5e543e1844a1b8435142eb8d4a0baa1d4c28b1ae50bfe2c585fc8517375c91a917b1bee16ac6da804108364c7421a805d001a37bc27e84f1051633ac6938d391a6e34c4a6292710d3621ac43a81751b7a224c3f58d1f0c4e055ca61818907c10a2e8bd931d1bee0bfc43a87eb0516530c8bd8df7263a106c0068def09fa13c417f886b07de096c6da8041075204943b68dae87df10d468c8d0f1a2a33dc34d8dbc85ff53142168d14851745ec6da8df7263a00346f784fd09e20a2c1d481250b56010420d843500ba159c0ab81550432069c1f78d1919aa3454685869b085a1814355886b101a1ca4392823914120bfc50143ef80ba01040928157034a0ec40068def09fa16ac20d825b298a21ac438811b0eda232c1f78e751b861a6cb0396010e461e648a983eb05d610021f7c041024a01740aa8157034e08640068def09fa380c1f0d4c510e2232c435889310ee16ac02e869b2c0e580406b87990e4a122c2228ddb1bbe3374a5c948e875300346f784f11bd50a2e020805d0516096ca62886b10ea1fac3e983a9035a055c00581250ffe0aec73643a9912645bc2d58041086a01746708e351c5a38dc717948d012a181434d81250d56464431380d7024e58040aa87990e4a08640d3823905ff52e466d428b9a0634646879495245a4afa12ac5b50515083e20d841d1c71017602e820f0892376a107c05d041637dc2508cda8417111c6ed405d80ba37dc8bd851480bb01742f684330a2a47fc229405d87c216a402e856507de106202ec05d0a2a53b4227820b0d36351c0928435041e00346f7847304aa4afc435889312c213941c38ddf05fe365c19d8dc885ff21dc11c88ad08b2137212ac41d00ba0ea428a94ed1a8e083c0068def090211fc2398e091a56391c71d8039012a18142588d9d0676095416288271b660e6417f82528a2b00346f784ff1ae614541f0c3e11c05146e1418df68a2b0c9c6a343e1875200346f78753083200946fb81590a520ea40068def0ea6106401283e089c317043634419841e37221f0d41f02b212846fb43a98efa080c8b0838b00bb01746e7420f841e0c4c1158e02841f083c6a3435980224b22107c20f062200342708dee841f53b46b9405d80ba45ec107424d80224782107c05d1b6a0c7c10781591c05083e3c583570efa083c12c83530406477c1ac405d80ba08ae00684fd1bdd017602e815f801a13fc6f7405d80ba364418f8d3a80bb0c6c18e8d66801b00341b9815e801b01746fb800d0502057a006c00d00ba09340ac822b1bee09ec70e424d80ba09346da822b1bee003470e857d1c9109366bd822b84560104738422b80ba37dc1268d7329da36d411583a904f61714126800d264634021d4c05d1bee16ac00685370a0a4a6413d8e291c0a0a2e189929c845701746da94ed001a14dc0ac8505051608ac680428b841e00343c5805d29da14dc0ac850525320d449418d96849b01746fb828500ba09346da8df7001a0a0c6bb424d82820934145929900ba37dc00683a91c3a38142d581230a4649c40d78313061e34a471494b71aed0ea602e82851bed0cae091830502a90a2e006805d2b621064712424d80ba37dc0a084d90ece56c200fc01f0a7e14e45d1405d849a017496b8d7284bf046c5fc424d82be09fc2288cfc82a70214061405d88a2375c29b81530a0a09341058d472532136400685650ace08ac66f8e291c0a16d48cb869d11e20c4c09186c9253a21ac43a8871005234a4226811b1196389c23e8e230da2017471084950a7e32ba115d29904560c7c1828e1884574a642b2822b023a048c2778cff1c321a540bc85b5232e362c43881a5119654e458f422b84be08ac3f2886b02aa465c0bc8d1884bf33fc70c8179299908ae08d825f0d3a08aca7a425f9a3205e4a65422b8b6a465ca66887106d650820a9c15308a2082e1058041006e33ba105cd53006634120a9c15304160a2c6bd420b82a6003470e84510415054e279800d0516054c19585b928ee21d43f5845104be08ac092920906e6373a115c22b1c490cae2798d871a7604940068d7708a210ac679887502f2521a0a9c28b02a635cc2de800d0a6e16e4a3b886f11ae0f8418d830f1c0a362439187511c4e0cac1d48db087c316f400685371a9e0c0c6a58d890e461d446b2832b1a860ea6a61844d090d0cae156863882a700340a9832b0752353c18a8d5087530c6c1908e1a865735dc69d83171af1054e27986dd09e600342dc947710ea1fac0a9845104bd054e006815306e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x846db84bf033220ec09a91bf07561ddc348412b814a187c925812b08e11fd61d5924a843b029410e81c700e20ea2161c86d092a0b0a3f8c0d111aa456422947e98e8e115a09ec13d0a091f7e01087de8fcb58dcaac4661a642114a14fc5bb004217e43d8867f0cc1045e118811684e30114034912d014a1644138829e8fbf238c1d6466184b6168a138c021005a09c40cc82ef0cc11f76098802c8faf1354ad485bf2ad91f56397873521351e2e3c5885a8fa30c6c18f8fca8f8b0c6c7e047c183ea30e459e47b99f96452486c47ababfa43123c7c78f10311ea67e08f19056a42423cfc2010422045a3cac89329cd1e4e3bc87890d1d1e3e01c87e90fa253da3c5c3271afd1e1682190b28efb3f1482482ad21a11dd69f790868eab3c243aa924a800b00142c085ff09ce144c23847738c2a55523b3c0cb00591d8e8e884708eab502ca60472b8c3611c237ec251269a52aa36ecbfb170a2fb45188bf48d8f0c841918f748d673edc18b8f3a8d5f1abc83b83211ec11abe18a830320c504fe08b94e9027e242a355c19900591a8e0b6813e87cf0ffc36183e720ed1a4ea9391cf2c99189e76e80fd222d14d629a8f408c230e6412842e3899e0b8a2f7c07100da04822d0c4b5155d160e09e86b7291115ce01f94bf10e2232c435811b02461a742b6862f28820ba22aec0370ab9019e033808900ca08722b6c5b91b4d159e18994f48acb22fc91694be89bb011c26e45638e2a0f743ad40f581ea4e222adc7a3100a461c7fb454f87ee0d0c1a084a10a9b02b4090452b9f96435c1418ecc8a53048449b84dc800300043f8416b800205aa291c00112f1146e0008820830300040c0451580022572284c00112d913e600086b289bb000434944bf80023e32258c0010c2112860008ea6893b00044a44473800232f222fc00109f11176000945c81430004050445980021aba22bc0012cad10d60008f8e883f0004a544419800246da200c00126350fbe00093da87530004481413b800204ea14cc00111810a2e00088e684b70004625422b8002463a10ec0012319085600089088427000492f420b800246520bfc0012385057e000917882b300043ca41218002085206bcf952c1502de116891c800b002c00280c0813f04840d38156801b15e422f40018002003422b8dee813746b4281405f99ea4fe202ec5810da1000604d845102be01040068def1bee317443788d700021154a6184790416017413d827700be057c2d5817f0136027c05b80611cea507c6c740b781363474a0f8d38813f026c6e2941f1ad50176000820b001a37bc23c845502fe057c0208df718ba21bc46b85ab02b2017473a8d391b8a018633991a280bb017c0af80411bee317443888cb0df2027c34d805c80bf0004105800d1bde11e4a61815f008237dc62e886f11ae017c030805d801a37bc000847902fe057c0208df718ba21b43dc85ab086a01742fb96010ce61a742f7406182be16ac0068def0bea13c46988db9234639b202fc00108aa057c0208df718ba21c446588750fd621ac44985ab013601e402e81250d36464431396072572035c10c92df02ce1fda000cddf1bee026c02f800119b609dc2248d7c8003000402f806102fe12cc0af80411bee3174436888d10d621dc04d8503092a365c2608069091603e4955406182fe057c0208df718ba21ac43b843500ba19cc2fa8d8f04ee336c0ac84951cea10ecb0080070b021c5a02fc001013601243c7877d02fe12cc344815f008237dc62e886f11ae21b43dc85ab086a106c2b38dfd0ce6181431885f722d6161c2e294d51c06376c05b849514d9000604d8ddf276600046fb852919b205fc0af80411bee3174436888d10e2232c435916f10ee16ac21a805d19b6056424a8d910876158c003800900c2017cb0086d108ba1b242fa889b097900060bf815f008237dc62e88750fd621ac8b78877086a0174140827719b6125421d80070012018402f800108ba1b2410c8189013601e42ad8cdd1dc5083e50e919682ff057c04d84511bee16ac224844f1c9a339c03c805d001a37bc2ad84ff1ab6010420084fd09e210c47328e6310d621d4438869b024a21dc44987eb119613943138157013e581c2848189043205fc3f688a50f9a4b7c02f849d1101080e03492f082eb50fca75415f8136114404d8df702be05d42278e3c82eb08ac72485a9086a026c2248e39041e08740068def092a38eca618479041636cc7238d2b056619cc6de829882bf37dc1158e49013601e402e800d0ace318c630815f0df22d24112816726d2453a0afc05d03e9026e04d8cfc80c71a6c031409b813609fc1d4409b85160fbc6bd828b07de33cc04d8d1d04b637dc2238d7d00b6057c69d841b0062336402e800d1bde084c101856709fa13c46c88d870b6a158ca5f812525725804435887510e21db40ba88930fd6232c6b580d709ce4644b0394c3089a062438487991b02360c0898095297203f44a287b484b7057c69d841b0062336402e800d1bde096c2d5841902ea13f427884311b22361c435887510e2158c092916f11261fac465960101ae139c36881570eda1bd40c487091ad6530c6c080950f6a160c11c845f2972107a1f7ccfd1bae116428d815f083600d411b805d001a37bc2238ddb00b613c49fc935310d621d415c87eb1a8e11cc1f78e6d0172) (ReplayFast.packedGroup 6 0x8ee93e85fb0bf208ec26a839f000247f47e0866b01f20b0c2288e948003000424c44c3a4ea2fe224cc099262e13542fc89bd04060e7c8fe9603092f09fc1c582ec800349f42fd85f9000208eea60924b2b6e49a2000c0f90cd60adc000809908a208ec24b84d5073e034c05295c50d1e1eb447483ec892f4234847879f211508ee7608ebf13723af2000c4d501320e7c05295c511d217e40008ec304fe026e1c5907e800313541cf80a52b8a23a412c8d95048247f4022810b020e080c8df880f03de1a3c4a38001123a1eb41f44099938a0e7c8fe89ab0136270433580f91f5626bc7ce8d6d0c0e16c401b880b11ee0164435886d10de1f1c44688d7098618c43ce8225088e21dc4d7841b0476000c3c285d70932125c8de880d02ce1b943829297118a026444f87b509be143a4e2c09b13770e7c8fe84512c0526ae04d89ab01360ab42288eb48137026c1cf845113760e7c942958109aa23a48fe8f9d04f24ab2161cfbb1f7a1e7c7df409b9382026c223928512d219ac07c82752032406c3cf901c813727042288447250a25a433580f905863af47608ebf0086026c90b42c39d563ab475780430586485a4e0c39f23fa135415e839f23fa13547e084d5073e47f4942942b225a17fc8f280a5048601140858107089602247e090a1203e42b44a3802d046e51e42d9841b0bae0e644b2886b101a41ac35290be937b08c495a49bba3fa3a5204ec60d013921e62d8872f2299027604e849510f2140a4dcc495111e51e2154d055055243f24d5c2ad04ea40424d4cfbb056e42a24a3cfc121220adc8624945935226ac5d683c3177d1e7e24a880a88e74bf45b0439f89aa045497c8f09048626643cf959b073e022404584730ef21ec43d68d1b040603a442ec49d07d911ce8dd868f04061e2432b955506a90e7e26a811525f23c248df928510b90d1683b8fb7056e421a150c2a107f625141cf894685430fec15084730c3a0d124dbcf29136e0accb0d49b79dea0ab478349b5a12e3aec13e901693673c3c84382bb20ed26c66c295e3248926beafb90a8935b3ee484b893d85063aea151c0ad054a0a8c0cc865d127926ae1da83cf176926a61e683d90782324a03bc077126d269e3d68758934b3c7c15d90d4897f3d8c193909a84e312fc13849a39b5a0aa46b749a19f6e0aa481e42e5878e0f4c1ea8bbe855f4f2417282b5055e3eaa4cbd233132d267e83b8f0f056a3eda4cdc63d0c8621544844999920a3ee478882b92131211e3068846866f0cdc5aa49979b5a4f2c6904995a0823c4c15990a8932716ac2d390a8932340f484382b31e1d263e0208f3a931b0d444c387790f12456a4c5c5b31d2d26261108abe930f22bc1a8498587ee05ac22b850491bb011492e88dc85c3083431b82e092a702b4a8d48dd91ba254a4c1c44d115126061ae8c8892ff0dac1bb8c46917f115c45f495d845e52923e0c7c112ba0ddc61f495d92ba2d02310c6210b4525ee05682a492bf16ec4af492d8112476a1d7c38704620fdc34293c10c8e0fac2fc92b508a253fc9a3892d04160cfc1d74979a3761eb41f649718f421bfa4b7c7a30f32333a4b6c5b50b72323c807496b8b7a115c36c490781ca241a17ac2f50059259e2b4853f0a722f4a4b2d46d02751c661fc815902ff05fc38c495b8f02256a431d3bd10c648cc07281208abf157c485495f8962192a4aec35f167d251630e894492b71884457495787ba0e1238fc71f2a411c86258872092a70114a928180929f17047bc864a9297192432088ae8d5706640908135075d167611883f7020e249406580d30d5604822c7c59d0b1e192a495d3c1019624aa4a4d3bd04b905c600d8170928f04841a2c34502b1244e0a58912928b0e84150494188d245d249fc3eb04621354ab680cb01a24d1c373937b02320ebcae080e7048a00b2373c7770dcd24ee2a98490926b02ec5d3493184a21412355c6ab07d524b63c0839d06a924ae2af802c821f043c0848120924f381c5724909915e05621fec3fd05ba3ecc0368908924701b4137400184ce0b1405183fd07320a6c1cf883b0001203e00d880e92433fa47e683131e7d153e205854e923b033c4104833a2ee094c0088832923314fca6c491785a60d52484c21304dd240e1a181588e331c642d1480f8022203a473cb4b06d6311a471c5990549238627886b891834b3c94848bf88b21412164c2c908a522d6925848e9167075c31d48af8dd61ba42d148a989fe124230dc61b02b1229e2278486914b1b5c2d1489b81a200b244cce1305b905c601181709123113c27f8488910b2a9c571940d15c9220e5a68c6d1c0e31da376c159075e10043764869962a2c341d98ac290cb19242d14863873e02b421e485f8e8a1d2c0ac421187b22d9a100c2010422046207bc0a901ed21764b4848a90b72eec1e08c9082af2ddc0ab484f8aaa077241fcac115de2c2c2108b12907b12442a394c0906f238c21e48359dd23cac7998f2529ea49d4a5f48338b0e09ba3f9c5e90fe520be12c8d9508020d2425885a2905316fc26995a8904f066409045c38b8656a2410c26f126e20ec090480f803a24f2405c5b1111e23da403c20703fe07723fcc1cd0386048200cc02101d21fe400c4803895a32823fcc65d262e4d1c12d8db68fef552462d421d814a087462844bf8cba528c022893d07fa)) (q (ReplayFast.packedGroup 6 0x7b43c98d1a819f26fc4ed89d7139e28c443940c98192033c016455ba496540493443af8ab63ee2151c45102f908b606983ae82fb05f426b91af022a4b2c9bd800105860e2c9fb417d89aa0a8c9bd8691045a05f22afc38b1319156e9a9908a82fb164c00080bd016e1e5c161868d00f24e141c5838102fa2cbc6088c1707662e22116c08b01120a8c2c8937b017a385437381610ab6099c11642a3a6f602f434886e70d1a0584045855f26ae4c5c60f82a30bb20a6c6db9357262e1a340b086e70116307c151829b2496000405e808907f603a424e82c31e621e5c03c84890a6e13f41c5838102fa300c6088c172ad230521e5c3cb165d1766045808907f64d5c074849d0f3d157e9bd838b0d11156e1fd8d1b041a21721b0d13d20ee1f447b14209832e0822116c66507f60fb41f2849d2ace157a0b0c91d045a05841b08001165e2ff41c48c150bda000426b85fb2b523edc608855b04ea53ba116c91d09ae0d840008b2f17fa0e2460a86dd0d12305c12c822d27e62e2442591cd066a30421b0c4d70c6a0ffc1c4800106c21b743d685fb08a256a497f85d919d91b763d68feb19da1a2231ac63507fe00041c483610db91f7e29f8c368dbb000436e80010fae1c867db935320f11b761ff83c907da41da344d1af0b865872116c4d7045a24b46a0826886c30de41b08b2c8c6b067446943d1972a0f4461b463387a22e12225c71302b10f2e59d83d1162d082610486df032a1c821e4c3cb07922e5a1f0ced121ea00dc2d8921710de235ca3891a520a625a487b439f873e0f847f8827f1db50f8614082851d310e7e87d8fdd05063b421c0c6dd03e90bd62d8905d0c690b0eaae8c1506f22ce2138c633049d096e12c826b04273654109406b9822303c60a83e1165d00663bb87830d1100063eb80010c8e0004161868504e24d1c34185bb04b60e7c90c85f900324f043ef83810002096c1cf82c30b7609c434286830bf200649e0866b01f240fc848806b1d763ee49908275202d09c61618271262e080c12d8001008a1a141cf9219004202242fc844b08fa1bbc06980cb03da0bd44a246efa07e424480b908d013a423a161c2c304b60e7c00084d70dce4d1c377861527824dc405292850fe20eaa377c2c309ae4d1c373825b073e48641d689ad0703034c4a242c3858609c612d810d02160e7c00093c104e24a12161c08904b604343738107008a0e7c90c802100024c5c16189a307020b7c495849d12890e0616193170112096c08686e7008a0e7c90c800101a600844a2961d12560e02161c39f262e096c08680010cd603e481f909105864c84035c47d211a01ac84742c3873e4c2212dd59705861fd4000839f055e185490c802109ae53a437785bb0d0619fc2fc85a3138a096c4a246ef89ae53a4acd87f500020e7c157861524321b9c70a89c5128a0b941d589c90dde0e241b1899e8ddf0cec377899e93930e7c90c89c7ac3a346c1c448d585e20e0214dc3ab053623523fac451073e1354a7492190cd603e43738449212e42348488fb9055e422ca3c827710da405c140888d133e130424a8389211e0cec3fa49c59a82559c69e49c19fde3b64141911c8ee300f45b1877093770b945ce83cf175526e61e08b9c935703240678906927f0ed41e68b9a920f0fec41d802d024204e41aa48d389aa02da2fbced322060a0c7f144358f3a4b9a089c0d3045a47d4af29303022610d448344df8b56234c2fb439f89be00041cf84d50c8e26ac9bd91e9022a560449f49ab8002191ca8584d5073e04524aac0d727ed24fe069893e92532494af2491d8f62567a462c0411dc90db61b986ef06da0dd45b2488f863a1bbe0fa852f86fe0dec5a344998a5e25521cfc39f09aa137c377849926f6218e32e955a901f41e483e908320c242044ac8fb68ddf00041cf80cb01a6041c085804509be135470a86e70c8e4a149e086ef26f61ec4a8b808912520e1cac883ea8ddf00041cf80d30ddd1e7e9bd83ec873f1354acd84df1c2a55b4045839f0f3e1974aad8d1b06aa045c122890b05e621ea3cfc39f01161354acd84df1c2a1b9c9bd8d1b07161e7a3e3cf231f960aac827479f8482000431f864706a21e7c133955507da0f942af8d3c873f137c1cf865d2ab61c1e1c3961c873f1354acd80010c8e137c9bd8707073e0fb23cfc0010c8e4d5c6a083ec8e0b3c6485090c71ed641ac47890c08c63585477942739f82407c139907e89bf137c06980010d0a18c426f82c30e0a47a434183af2a2d1c1606980010d0a1a0c33f80450462545c4968387075e505c2ce46e59d8e3f1413a90228c63137c24cc0d30931143e9058ebc89bf000434284510229126616183ec892f3c4c7dd82ab20810e7e000822d1a82218a161c64700031354000868c849b414c7ee82ad21f908ee9a88f9c81c7094c8bb85870499026644792168003111c000406b892a13040358fa080030004859927d00020e7c8fe8fc909aa43142fd85f90cd603e4854947910da2234260849521760264071931724d204ac27494c081c700041cf91fd1f9213542fc8203137a25a424b8eca8133000426a90c501f219ac1cf91fd1f9251e4436888d0982125485d9285204e25a413a89ba8003111c04c823b0002135498b82030bf226f41cf91fd0cd63eacb018fbb2b96034c30385b111ee21bc46b80e30c61) (q (ReplayFast.packedGroup 6 0x1d8e78f8fc72aee40e2383cb810e0e2de45ba8b6a84bb0974b0c4707958220fc1e28aee8dcf2f1c56084b717ad1af678980391ec9196601e8ef28c1b17d456a460ba6a610a47e58ffd1f69125e0e184971f891826304903882eb3c4c7b28fbb007205d2304c60926a616b47898f65214a06bc3c746099de63cec7dd8fc5035e20022e4d0a120d6431c2b28f6a8993078424d8b930bea2e5204ec75d26a6427484f90192142027482044978386073424b8fcb1de623c47da43c78f4a0f1a16fd41d00d2506c07482de84cf099c2d1441d89920efa1c9d0b1204a430c825809d21710e3e00a9262804f1344013428b9ee23f1c1879070825f04bc0df828a8343427484f904121164194855841d0c1a0e3a013c00108a21d8c01384790c7e191c32281a3002e06849bd86590cb6184c31a81fb2a6e4b72013c02708a238543b193b30002068c1c993bd0cba46049bd820d138d0e4e0138763276611441c9870688df070c9a943938912009c22887632766191c3228001002e06843d8937b08de566422484fd0aaa10841f582af0dde1d7419181ab970a2fec1e28bea83431144013876327660e2cb0e40278ec600040d18027277a0b4c0d08449271106863b181ab08f2000422888630346009c9de843d26f649e49d9861303420e4c133838906c612f68418fb71e1e41e48428f610b5a1f5c1cc906102460c3c144439388f218fc3228001002e18d20d5c00100d21144373941d1c2a218c0ac879703461d8c01393bd05a610f49bd8259276619ac24491750a6e112435e826f07120d8c2e48fb720fe3c3c83c907d20f651e404a849510d621b438b8877111a18243058437097a0e4c0d58c848d7b13f413381ed05e2238210ed449043914d635e853480cf006c03340618b4e01821e3c37d1fa50bce1e395a685cb0b94179452f86ea14ba1e3c3c7127d15960208564813f00e404f484b807a536a380c70110cd135626a8dcc908f1e844b745638f5e158a0f6c7f503d9210e25c93068feb000400b47018e02005a39ec3990b161624ae382a48c87190c31e8001002e168a109c25904251cde01b87368cef1e8433b44a187ee12821bcc7a125dd009e000845110c61a443cb937b24f21d8c32386e72766188c39e847906f2119457493212712081c0ff87f503b60eb4157849b05862e445cb802717110de63b1873d08f20004034808d005e1144431937b24f2191c9d981a30c264f8437383791086211c974820709e61bea423c83923c1210e161838b105f3d8483c8fb7191642223c7c8011f763c4c3c7824e90034d4c36481231f690de637382af04ba0fb40d2948509e6073424b859500020e2c4ce84730fa2362c1bc837f27a51fd610381ff03b60fb239ec48908921144431937b0ec6191c9d985550e7a0fb4157473d85860e2c3f841cd9e763d6c1558ee6838758541558842830307340e18180871f16a41c7873c825f020c097828a803b0c9c00e8f708fe33edc787907920f641fc81e907d0126211a3ebd0771f6e3c3c83c8f61064235123cfc3d118291e2e7dd90a905723c4a3b2cf3b1ee60ae477346db9e1e41fc83c907b210e1b6c83e476388a21a323aecfbd1f7e3e747e0809d1f551b7e7b28fbb061e41921f0c001002e0f8236ed0791f6e3d843b290608d4742ac7dd83271ec91a2624584710c67151c24846218432244a2ecc323061a3f5a2afc3512b0620ea1a6c98704820d322adc37b06f22db2239c47306f20dfc65144d7ab0624ca19bcb4b16f62d6c19b8b7c827304e409044d59b2a09e467c442787461b7a210d0d71f9609dc81444078dae21ea1f3c42718990cce1998e5687c321ec31043c997f618cc5f643b982821e2a14dc29b16690e066018bfb07722faa179c3c92af2305a151c3c50841009e9f688ab004e2e1a14dcb2f167622ac58b422d8f5a1d72113c3fb0d0618fc0f688af08020d520ced0331fda09d476b417d9f720586400901680d717bc8f0400180d617ec00084d7044e0584ad1840682c301ac2fd81610002135c0ce811529fe089c32c86570f120fec0be83550462091449680a10b460bcc44d419d88a201aeac98000803b09dc7a94001803a058403580010cba135c08a958129fe19643c49219046226f491a892d06aa582412285fb10f6566417980c907d5000600e865d09ae01ac08a958129fe4d1c000878302c219ac161817d01a64c841f683ad033a19fc1c5838118060f820cec4d708a505f63c48d1a819f17ec2d1406b8112007432e955b0f061dec3c4816100d64864a8b8231019e041cac0817d07d65664a9982052bad05f60ce89aa819f01ac00e81610116022432e955b09ae196432b87892b36045c1aa80e5048a00b417993e10b4501ae26b8161000201acacd80cf124901ae00e865d2ab6135c3c481611a460d54122887b0bf6529a00ec17d0546007426a81150f624864a8b91e9045a23a200ec4d50abe07bc0b0817d0546045406580d10002033c2ec82c30bf217ec06993470bda007498b8265005a25e42ad829b090e14dc332806b06760f9a332c4f109fe1a8a00ec4d50abe1e4c0b0817d05461f5c08a8001019e17642fd80d329fe4bc400e838b07da56241c083511b120d821f0c3e1213118d63b185a28abf05840be82a309aa045400080cf0bb217e42fd94ff0d0618fc417855e8bb317e426a94ff1a46) (ReplayFast.packedGroup 6 0x41e42ca8659086221ac43a88930fa61324023806188920182023d4c10a2602c412184bd008e0224016813302624204a3d90608993132478744bd88f212f492543c7803a11243048493279e068c013807906da41e4787908520f600f42d5843110d621d443b87d3110222b4003901524ce49e49ab8f61078e164c30b899f0ffe41da30bd3bd246218364ce882e8c1347fc00e836d0a133edc842802707722c44124860c89c740f430f8688899340f44ce9458878f0db48428fb723361dd48438f610ce60c841e34497a0f23edc83d90150fae51e2233cfb71ec20c3c830444b8f5e112a210c6170c350076228801c85ff06fc284408ba3ba1ebc3a0841e803b0e2c045801d025f03ac08b401d87161124045801d071e0fdc0238083011a08bc032812f095e0bd63bd929a803b47fc1c780170892022c9e7838707160fdc0298027003a13f423384910b8222bc0ba80b70d5a52f4a82865f0e2a1ebc0ac40b7816e0a2c4a78751099102de0fa80b7207105d64b4894f0ea20aba00ec52f08ca007423c8505295613bc0a385930c124d5c4b48496803b25a478493bf02ea1a8c0a388c5067617d42bd801d05ea181c7d5417585fe02de2fa8bf681170e2c271811701ca18c4271838b022e0394118808929d2022c05e813309fe02dc51086fb22fa502c3bb83eb22c1022e013805309c60e2c08b80e5244a022cacd94e901f20e1c05e880102ea13f4279894d144212448be938482eb05d42a384eb0a0905d630994c108e23c240ba8591118a10849ab885d1865138e1c3838b00a6009c03c801703460e3c2f884e30c634ecc2f9d3230b121a222f8c3f709fe020c510822f032e1422271c3b916220d5c297842109fa13cc51084912816188c2e094bd05161b7c2fa85f3086221ac44984e30f5e45f43a8959489c7144ca0586bb07722c4436c88470d2a0e5437387070432052caa084e31ed91086297921f118a1a8c21885f1083621ac0a3833b003a18c42108f9d1e761b1435f8239101a17fc23885130a8e1c347e2452f8d7a010401e8ee68727092479d405388a2014a060c4ad0771014e029852f0726430c78c90a1216e00f404a85ab086221d43e980c10ccb0a047e0926704f6407a281c501218d0e4e2978053004e0e4c912811701ca122427e84ff09164ecc9de846f09c31f4479d831d1ee911be0fa876306e617d45a643938a5e014c1ab8449024e04fe01383b906ea2c42093c4ab0ed212a2029c52f027e430c78c90a1216e41fc2d5803d0862025443a87d300a6030607c9225022e030407291ff12921eaa029d0a11e3200f486185ab086221ac8b790b7012a112485685cf071e0e4c02493b32646499c04690c50b16407c029860508c208e4093851309de42fa1c9c1a30a5e0bbe0e1825d870e3f04a29927906763dac187906a83870fdc12e96190f52514c206934f00d21b6a09fc48b072614bc22493b3027e045c0729225277a1fc209fc891070e4ecc2978393091204fc27e8117011602f4485848901ca4894a748449243e1a8c32c843110d621dc2aa85530cca0cec177850307d64c2419093bd0eb904fe224808b022e122411880e52b3613c405e813f12160cec177843d03850e4e2458449004e4ecc1c990851f6e3c3c83e907b0fe241e42d69135092a21ac43b88ad202a49e4b0f8f6109520ee41248321105e138483b41c38eba070c04e4437864a3f2a1dccc4929ae2b8425a8ae487274ecc2248027070e12244708393041a12ac2aa84fd0aa60ee21c9c48911c20e1c9d984490a5e009c2aa84fd0aa60ee425584a9279e07fc3c4877b2ab60d548b0858d0ee60e4c3ae801d08dd0ee690f8b111256231435185f50be2196421886e710d621dc1dc833b0842140c362814b17010ee64848f450772125421b8cb1197224645b5492b989217d4a6b90b921621254570491d861a0c8c7ea452f88a214ba3e2c7c51ed514be297848a918b23147e34535877214d2447c28b207120568508fc1218e322c7b5462f88be4fac115452fa766009c1c5836d20f23edc787907d0cb20254a3c887510e21f4c46588150e4614bc07c80c1017e26744cf81a509c20f8c84483990c5e4182297c38b0a5d20561b6838b2766223c07c90791f6e3c3c83e8659012a51e443a87d3018202fc40a899e911f0e2c9d9852f889214bc25493cf2ab65872297c4490716009c24484fd11c214bc7e090c7111e41fa297c38b162214bc8428fb720fa41ec41785f5049250e225fc4bf1f71244e1ec83cd18bd24267df9069062242f22d0c85f24410a9e55885a1155909de25584a9279e07fc10682a6803b09dc00e902891d33dac19390c68a073d9c7b485031ea50da61b48b4291c30e3c2aa808291a715541f548c59ee20c9c86b41478772051a44dc591183e4d5a431c04310c5225e1fd8908907b445479a81ad1f2506d60da93ce8db71fccb0f81588cb3010c32c4061a10e3c3c83c907f210a1b6c01e92170ce621bc04c88d700c2124c41e903c90fb225c43e48738dd639744574867807a2312431c03b007e3baa42ec6730af520fe3d596189003242c08b47d7a35a22b23d2c9691e110f1e6098c33166e0f1c61242ffa9e240e2107c59305fd05d681c820f1e26410404981748d9f508c367869b20d9083e9a98ef31f963eac79d803d041e51623cbc99710be0aba3c7c58b0c95)))) (q (q (ReplayFast.packedGroup 6 0x1e8c29f833507b24a0421a88bb0df21dacaf342738bde4bc2133c37316720dd4595424b860e3ed2121c0e92acd08ee688836c84070c747dc4135826a0bf20f8d13d20ed02de1b98375016d073e5ec8ac309762f720e2c5990f1d06860d081c5161e12e465a41c5896a12ec58041c3867a0e6c09041818bea167a09dc7470e82225a09cc6672ba1044621f81f0821b12dc606410b839e071409040f98486421205ec2a7097637a2044c23b204d0076228801c80d319cc7b940658642537202fc1cb03820482022c78912b500760348065011201141c395170ef61ddc00e81eb246a14641fb81070216017c10184dd07d602f4046812f1ef203249308dc1027244b435540c98b0e20e2046c1c303e9017e1c395170ef600740f592350a320fdc083810b01a6137479b83eb20f248d47db8043021a41fc083800101f24564a0d82df24c212bca5183992c6e04ec233908701321b743168c68808b0db400e806900ca0e1c8428dcd020e042c0448001008a48d47db808d20ee017c26e81811ec1017e0109079008637340d289370192048408e812d026a3d84357805e811b01941c3836d003a48d403480890196034c1f683e30e2a587400e92351f6e41e4a3c886d111a3734083810b09ba043483f908501f2090409d811104861302034c065070e0074022808d00d248d4b0e41a19626333c25b8cb883333d8c84d831320c505b62fa888280cf10dc79d406580ce00740228065011205b4a8b851903d61de4ac1859c82db007491a86f3003a04341b692351f6e4214083810b00020fec022849d09ba3d840b6907703030c840fa87210bea1fda0b6c3fb003a041c085810d008a12741f180cb124a209c01641118e46007491a90790e961d44844812f09323cdc34a889b04262192032c067003a48d4022808d00ca01a41b68f3680cf0e2c1fd801d00ca0224085810700ce057c26e81d100420322033c0bd003a0e2c032810702160224086923507f60cc4022849d00ce48848b087790ef6060409c811d004605b409a89070242320412c819903420a341528f79028e07d4088824b0bea40e2125c147128e44ec2fa913913523f1c7b8857321ad04460008c7f189e31dc0888ba6834339ac7d995cb04e64d5c99085870b22164c16786d9015e051c30581a08303041c085800107f60114b1b80cb124a00b4483812111364d5c0cc82a5264d019e1c5806501120074022810707f6042c91a840d00ce008c0b68965024216740cc85530a0a06043a186db2959060600e923507160194085810707f6019c09a840d02da0224086804512ca16740c082730e46154c28284870daa1b5c3a1824b068622bc2ff8e6b28a616342bd885d2299092e1fd835508420564133955a83030fec4a584b10b4219243a2875106aa1794125406787160194044813880cb00741fd8045002e068c1c7808d11ba4e2c41d806500ce4a6c117818107de1de4a9494bd126104e600e80450ecd04d609a813884e757e4447425d9766216c781413b8926043483f810702160114120915905be00b483d813b092a04ac83e42438ce6421a101c0d30039068684e8f650b9e06820e1c37f06d105d62e084b10e82192a09fcf7121ae0c4c8384133a69a0942097c4e11f6e3d841939088822f17d433b9526803b113c00e40b786b62d62041c3031e7501867b0908906264182013c321004d014e425903c808f3c241cc8998804f0c3c831401d808e00740298f19214200f403080f9244a009c4b49045010643142d882b31a7d020e83f93b31f8209cc14082032185009e0138061008e489407c801d2142014c8ff8f19007a3f0404187d310ea51e2041cf190f5651644b49044804f0184023811701ca00748508f19007a4ecc7e085b908a210c40e188750fa60074029812f022e039423c90c10c264ecc7e0922529d203e401391d101063dac28084f5218e502c18894e320d5020e7e08f19035e0c9c0618175218d018600e80b720fe020c0308049240e19948614083803a02dc83f93b31f82114404140b7871e068c00b801d21423c6401e804700a602dc86285b1086221ac43b8893089242b4099932324ce507c2c4901f218e22b424984710be2124428985271ed6462c85f4133803a114405b825d107d02de0d1801d008e4ecc22882ee81070a04861404786da011a030c01d06ae20fc3e2927904e5011e04d801d88a247fc00e804700c204bc2248133279e014c013808312d23c2409f8375277d020e00b81a3071e11e40418027027e13840ba82432a0a02da121c7512cbd020e1fb8083045e0bfc923413f83ea0dfc5538b4b09762d32099d3cf025e124c02990791e1e421483d803d0b5610c44358877115a4054933927926ae506caad85870b2212bc0ff820d23be0d343d789691b121832030c04700a6018409f9225022e25a40728133092213fc27e85f31e1213841b98b2a8267011c030813f022e039400e95170eee014c912896929d2009c9d984790df611bc27a84f309c10186023801d00a641e47879085007a16ac21888750fa6018407c922512d247fc2644061803a41e484285ab1e1e00f4218886f11ae014c0d18061210e19cc8d184e280c34ecc2844047878e03e400e806106da0f1c023801d0892124c9e782cf2ab6125a023c3c701f200740238061a7660db4030404786da0f1c07c801d00a6) (ReplayFast.packedGroup 6 0x113403b8293055e0b1e28f8940846b030411a886901c2186c937958908fa120c24285050f5658dc67d84530b3a03cc22140d5819a035400b81bd0b1a146c2294235858e0304434893f12b6597c0fa931d19f6071411a841719f6252211ac4890a0a136421283b9107211942778235071e1af42fb495b889e11344a4d31d12a924fe98e8361060204c44a48cfb127d25261fb81490ac61ebc22e493fa63a0d8420b895490d3491c06042c7a63a154c67d893281af007406b40c1a63a0e2c1b6907703e207d47db82c713420ad4787848308fa4f04060907e83bf24dc0ef482781762e92163c949127d0aa661b8c01058e30c20e7c6c5039e209c43482a88ebb0f4c1ea875c92b324e409041938326572244dc15d02b600b211ac2350ec6226a3f8c7f10a7e14ec665494d816e4ca246ec22f11b91096212883d97422e947038b18884b109441e48dd83ba06440cb84ee8f570fdc0a487ab0f5e23724a4cbf7159212ec5fa406380c63f024a3cb2f05b62cd24a2cfcb21360ad4791494183ea099c08bcb2b17ea045c5fb40b7844a02da179c2f3189a26e45f642d785ae559a49fcb2b17ea1a4c5f647a98f522052374c5930dd25692380d27b041e1c0235ec6bd1ced24ce00e8954924f255493d81628633249c18c8f75062e426a18cc319063e3d8a495cb9d06fa2c62493d07721120c947b0491d9e5e03f476c42a98552073a313c6271e6524661938e94920f09f47a940f3895a4c8407945118dc2059c6cf851091233ad478280fd2089109644884248f7b433c86490710f7a42e2470c0152912164ca4548dd917e13ba383c70707710e7619f839d02b103be07784ae918300b407789408ed31da457b48ad881a1eca452cf3b26a63d9242ecfcb205209d47664063a18e428403190be8b1b071c2c6483f90ba0f5c41f46f38dc21bca151cae515d62ae41518adc910b22140fa489b803e2baa13bd45704ed1da63b48af4912306c40d98eec911f424486383231f81220e5a88c7f110631a2446c45322b25822441c08502050da65908abf17ae0da45e2488184522f249948bdc8f8b1f140fa41e58966114c21987d1030207940fa886919a22dec1eb814b1ec521a625d8cd307662dfa0f2c4b308a610cc3e8818104361f5c43481e516fa2de41eb85f5212d21a625d957d1702052c42d47d790d231ac3eb8b4a90d312ec6368b4d10cb02146ec41818302209c0fa4181908e21942a18b03161606045574543aafa2c142a18ab490cb2b8c5738181154d1f460e788470fa22174110886509761f5c5e6486584421f5c5e7485d964212ec591485b89765034660483f96fa12ec5c04839974a2ae425d8ba68f8b2b9c33b87c4905f20bc57147c595721f14572482f924e2a9a413c8691565200614996088fef5824149851e8fe30aa466847d7810a37723e8cabd1546060456047c5843e3a423d5c3f708961524015478f9d160c3c75b413b82760e22369c03700823a1a28fc51f0da63ed41868fca8ee73eec85382831d791dae18580271f6903ce25584a901e65842366c20703fe07621cdc20507360d52267c4cf1f651b0e7e290cf05063b1a1f3c6cd22310cce1f38d490d860cca3b4c4b509762bca1f3c6c307ce35223b3c4b919350a9e1538b6909722de23b1c4bb12cd15a638384650ad11c1e0d086c5162115a658f85690e0e1b140e747078a7e14f46628cbb0ece2c1a2b4c5690e0e1d8c6688b0f197e1d9e4238fd08ec712ecaf0475d8e0e2c9a39cc8470f3a1e9c669470797c22f44a068bda81df03bc4b1407780ee05740f04661a4f619820a4c77b029100ae3bc802a8df712d455d45d98bb24382379c7a12a0625c236ec41f255d1ad699e8c870d6a4f6236dc83b06a91b4e18483231d9e0a0c87946cda222439488589591fe11afe8c994848cef17d433b455b8ab61ce22ecc91d2005156e2ec9009061243c2293c6e7157e12e45e2435f8ab6327c1bf852686bb0d7c1ae837717fd1af613f828520091abe00d843c8d57132c91746659e22424407e8eba8c9717e40f64631aa4615d22a6c0a90a99186e00a950e8c1b04c422e42118422183458d4211879a084203bd1452b92437c03b461790f61a3a309d10722121ccc882460d879e2c9a305cb91156e12dc5c54609a1364264397909486bf2cb459c835f1655142659a8b39162e368c5994499893214241b645f39d863f0414190c28a13142426887b109323854ae9808c8be33dcc7ad82b31dcd14262fd825302c5126624c931d25fd1266744844d0be217b400084990a122b5c5528ad3092214dc42c86e115a117c68fe92fe8b432b3416d8ad28b3b4b2c749458d82b606f4291802c8563086c55740b78452087c551408d816e0232154c53d1989093615482b1049915ee2d891ab242d15de36a88a48a4f156c5af44d780ea135a284d17b0ee9138e109806a84070a144d241f1a27a07c4101909a89c30c1c0fa44dd82b2107c33444c9966a2cc459b44c1895e03cc97844bd9f821276761827f20fd12661b2907e892f107c2d1446f915e0d4a21fc5e11ac510de457834e886b42a484582bb1e250f1ead2917086eb3b2c74a82b91cf9021e01b808685630ac415b8fac85530aa47f34369810a0884081435b91824c8219acecb05ff09fc7e442ef8da615dc36642df9d0a4a42146c62d0f3625d2140c62d044a)) (q (ReplayFast.packedGroup 6 0x2464766413b922626ea085cee71e460c4c786408b8ed2327425d8766804f3d8c0138fb880e73dbc837831321a5018e974892305b9007e00e810b00e617040318017003e213433d808b0275007e00f845300e6042c3a3874107160fdc28a8017021b19042bb410b80c6253c039c01d003e018c03987910ef61e0c36e931d00560e2c20584530bc60432039c10b00c6005c015838b070e1d2c3a283f700e5042e031802b0716102c085801f19f6114cb1b931d021b58249f5818f1c01042e1c3838b00c600ac00f8cfb08a658dc98e960926423804901854e80e7252c0ac4063803e005c03185c100e6197433f887b0d5a00742299321070e1e241aa816f1ba901ce031801f002e01cc7bc836926f60e2a057cebd01fa3c4a031c64700c501ce3d686910bf208d41c34063803a018a037c10d1821018e031801700de19fc2dd86830bf20e1c31f88af0e320fac0d2838b0816007c039822705c20834150889705ce05bc1fb81ed080205ac198931d06ae15540ef889b0282544c04786e5243e479c287842910d6046c05781b9030603f43b840af8ca6221444880af05563c0413a8e7c815f3ed45fc8fc280e70e2c20583f7070e19fc34185f90b764fac03983430b461c641f5855503be06fc0ad815d11620482031c387071601bc33f85f90b764b740fe8227071601bc96e81ff03f61a0c94d8387263a19fc2fc85bb003e005c039833b0b46225c14f82e706b64e2403184ff0fb2314451040638d2a188c29a81df0546121433281ab128a018c90f842910e2232c36883d907862e6a039c2591b2a18542588343087d01be00f845307160fdc3d881c5045e079470a937b0962196c6ea807300de148c085805f032e02bc24441e587164c440e2c38b07ee0e1c00f8453038a102c1f58e1526f6196c6ea92910736148a0e2c017003e114c31f8645038a0e1c45792010701071698e9608820b0414869416d8dd6117a045c3f7011633ea00fc4830716134400f844f089a12cc45e87af038a4c7423f875107ba1d1426286490c82188c00b83871296225c0b684f51002005c35c85a30bca58220b6c16d1262051a0b6c1f503ca1b0c282931f09b205b20e2c8bd0966188c015874f0a0213141c740c184fa4082035ce7d04fa3c0200fc38b09a211fc2628475263a113c22684b300d60ffc20596370c1e19a43c1877b0f12005c1c3801f2c124fac132822b037e014449b401fab0e17041f583870f06079cb1b860f0cd21dec3c483570c46005cb0480c10d861dcc16a93eb0676099411582d90fe22c7c32c95432a7a0864016801f07ce0142035c4d1038a01ac20683f880d701ac1fb84d108fe131423a81c52c6e4c74227844d0966005c1ff840b082e0e1c8aa889927d60d0c104895903b5105e1c383eb269a071491883570c46582419d80c10d861dcc3f88b1f0cb2086400f814707cf060c0dc8909012a021403f84f50a861ef42fa8b0a803f211c3e2801f110501ae268806b081a0ffa035c4d107ee0714b1b931d089e11341ff840b07ce01acb0443e788160fdcb1b83eb07ce58221ffc1c507f34e14015406b84d601ac1a1820887cf09ac0358343084d0f5e7e0909106423daa1c7c49b01810da62e0826d0d0619fc354836912d50e061c5838725ba4dec0fe865b25220d521b4c8972899073e3ce81cf0e750d8649581f481ef0b4c07b430188a64c8424c423587f608d217ad3c506c10b5e1fb844a85a3186416b42c7848a1f72113c7f5044d0ad61fc86ec855f090441042a9862615ca130c31304c108d63d6899a83bf1ec44c241cf844a1f820c9c3ff070106466188c270a7a2e42077c4c501dd060633380ef81de230209bcbfb05522cea031c0631f75045e3f88bd917c214e45ea411186c2321c1804105a14a3dbc2b2906e81df110407740d595aa3dfc56984b9183903060608369016e1e8c74880d516464ca458e40d58f460dfc33b8ac10ffa2f1a060cbd911022b0a03bc6e70a4e12ec37386fb0a4d018e84582b51e2500ae031802b0c36562493780e108fa120c24280c1263a14143d5963719f6114c22180f32c11018e01580c1045e120c1fb806301aa589445e897c80c708bc24281dd0a0a064446e87ab038900ae03b823501820fdc00b8193022e122408284f50fb2018c324814900561ebc225875b14421c3c08893a7095d018e20b8359028212241ab931d2c6e33ec22984330886119409b81f5110a018c41c821b0fad018e860801f00c504de20b8453086605042448357026e1f440c081df123a189c2b487f10ec6073c2fa8cce83bf1d741eb883f277e216c6184137882e17641498e9e820b12241c380170a0a041432485630f5e1eac3ad924b04a20e3c09b8855280e1e1c3304105a63a041208bc19300ee08d41c3833106ae03041fb931d0c4612cc262844f089a11d40ef84f50fb2045c0a4802b0ac61ebc306843d0f2e0b1a08bc14106ae1fdc0fa8117110a079405d821b05a2220c14983d91dee27041f382831cfd07965d28ba7129a2e7a0efc5052266136437e853503ea045c417883d1cee086c05d883507b20f044418563010a2d120c9c077046a4c7423f84ff0aa6041667d8357003a07943d44077818208bc00b85552b0a4cfc0ae810503be064c03b8a2108820bd40774077818208bc0c98555249a10f400b8235263a188c259844f088a) (q (ReplayFast.packedGroup 6 0xd74143833712fe26020d5c1f511ce50a41438652826f1d7c09b842715522d5c3e081ab03ea239ca148735058106ae1ea835c826f112c09b81ab15b104de09b83bb08be310209bcc35026e12ec618445f877632541438c96889731ec5fd8c3d15d60a1c63f41d383a61d7a21bd27b109a10da220d0772112421c699873116ba325c5788c83192a3f6464c443f803a26d2214d44f003a1352213c61321fe43e439790fc88273f1478e82b921a10fee0d88dec877f1e443bd87890cfe257a0ecd37112f607621d3d0651eca0c4c85542f3832a1ad41d3423589520b44255420185f204460888201046a513c3a587450716134c00e84530a2a475a11ac111259624ca100c429022224cc089c4d30b85044600e84d3022a04443bd84d308fa0efc06587af003a1d2c01081131e6216ec3118001268e490c2fe8dc10bbe4ef492782350ddd0446213801d09a60fec21f811305f20804220870f0e8a1c548fe838708260444179817c8883000436e4201803a080221fc0010b2e4aba1fdc3fb0c82134c2dd801d000253fc408846f115e198c42f8429a4420e2a213c5bb000249ea209c2310825031e0fa8bf5018e2fc2212c4b506bd05c60b8854c878b5964357843e818b024c41287cf11ae311406283c50c71105e3d8838a80cf12fc3638066881f123c26294c0880b131424843ff83de269a0edd37112a6076a029d0871e1e014c83c41e9a866236c31c40c7965608940f48bf704ce0ffc2fa80c687ff12cc25d84b515922fbc2fa80eb0dc208943d191890b3e1bfc03c843311fe483caf491cd000625dc5f941e984ce07a40008ac927c62caa0f4c001159212dc5f784c70cb62fd459587a303d24dec5fa8b2b00022b243e58bec83d300040f48ac887f30fac4ae83e487ef162c2c388a287df1eb42de87410c7a19fc3f48496871f078ca058ba8859b000408241cf92e63ed20c2c8b51e1104d60b1960900424a6c98887790eee083c4268135030a0834366838706aa538c9ec89392acd0616117813525364c44b04820f0ef2058c2a88387030a0814ae4418587de0e3a09ac135045e081c427813525364c443bb8779041a5824426820f0042058c0ad8939070e0d5417e912d27b104d60108163026a06140258387019a20ea0c2c22f026a08144274135a5364c44b04820f0ef208bc0b1855107de04d4a9a4003962e2e545c6837f17221e8c1128003018e4dac2fa808507ed000e1bf8b910f460614259800300022e4c2fa84b50b3e2e2c21982ce82af1a74091815680072adc0018b90830b2c5c5ca8b91030a2e4c32d81cf171506161fc8ab70976061416643f9844a00045c98b950bea0dfc1fc43798f4e12d497a837887f32e341fc8efd018d0fe65c685610c9a196c3338b9317060fd45c887a707f212cc25d8ab701d62c5c5ca86e10bea0dfcb2788590b3e23fc47c84331142230caf493fd0a2e2e3a1fccb93172a1b8458b9527117223ec2fa837f12e10b3658b82211716199c5c1865b17261e848e99526830b08a41668185010a2c5a166c7db117636320e7c001156e1e8c3fe400389762e4c58b8b8d0002182c5c883f901ea2e0c1fa865b096612a42328b8f095e036455b80850452000c0b392f317121ec45ca87a306fe3f4416685ed0fda1fbc71586ab113a1f344668b971856188c9fe8521039d0fe60008ab708662e344328b9487ef2e4c0008ab687e3034c269840485f3007496142f785ee0be401188e287cf108426e43d990c6219a1e8c159067e13e21e7c2d304390f3618994fa8793000400f41e18ab207821e1d0711d6e0f061418fb4877b3cec7b882831d150ede7798e7d05063c7a1dac5ef0fe508ae1a1822a84bb4b443338902846b09745d8840f04690e9627f848e83db07b465383d9177902b619e80ad02410e6e3979606846b08d41cd8baf076a2eda1cdc3c1079a32321c7c13506a90e0600084c886d31ccc3ea90d886b7434439890d2861316bc2d390d685cf48a4172c5410e561d5a170c77b0f061d6216ec74d11590b667418970857f3dc44838e8a812b025423042b183ea2fd45f98da317090a8e4b6920c854311f4ad99174853f090403a802c846b30345c583b7180902b605683a511c604d2115cc0b02b1089e47e8227224e16bc89242278b4e16a4894413b85ca04ec1e442098b6a1efa0bac7810eee05d20f6c3d1079e0f345f041e7931639a20f2d40b24960a9438d852c832330ac0c841dfa2ca227c166955f2a8d071610c82b0832f24bcb184105820a13d427f84d1032d06ae1dd83d515e1065e00b801f07161ec4346868f0bf6243c0cb95130921065e00f838b0f6204c494d9589092104162688105003e065a00cc92f0031065e3d6950d0d1d0416268801f002e1a343c981ef0bf217ec1c5944f0a4a1ec40ac91830cae21ec0e28197034a45548bd95b90aaa1414ab984ed020a051c3298f09019a0afc2434197838a134400f838b0f62460c0f78793289e05640cb8491090e029c875419789a2007c346879308a20e2c29287b12306005c2fd81ef289e056443d8387123e0bc419d917b07d656e4ae588150c1605f45658197035612dc1de8c04838b005c268801f0d1a17ec1c587b103de1e4ca27815910f613a451c41b984fa435a0cbcb9118620f14603418f8b2a3eec2d690a6830730c41f88ad882d70c247af415d9d16) (ReplayFast.packedGroup 6 0xed63f9800681d3111c074839d88a212621cbc5ed000d0da600e84d319650226044811880df01bc566435b87320a42111c9211afe0c4411142e785ce4d3a0abc1570785069e21481a682e310a40b842e78852153215fc42907dd0abe21483e6852310a41e840ad885202b20e1c42903850976214825c845710a4115427b88520e72139c4290db9098e21487f8848710a42714235885209ca0bac42902e9017e214805e842b10a4210420b8852217a0fcc429117d043e214810e837310a42f741ad88520aba0d5c4290a5105fe214851482bf10a422e40a1885202820acc42908b1054e2148456827f10a4a2a41358852107a090c42908010476214820a822710a40af40fb88520562062c4290241030e2148001002e46d410a8576818348d48bb801305cd02fe07d8e8a810f0c2c1868f7480ff3f1c15b90d480b31e040bf405788f63efa003c01d000d002623b83e0800f58240038009246a3c7a004c007046a58241218efb0012044c86a4009801226d411a8007204a0164b04923d006e16c415d842d10d621d4438886f103a1fac3e988cb11ae031402b82bf009e4844911858b03721cc41da88d10aea0c342bc85810c0241c43658c8702621e84198826300fe03f4416407f8fa61f0c0614057826a06b40a940098166001c6f88df5046a582491e931d21aa10b4435811b259a0afc02b904b2382002202bd60922ee004c1298589259a0afc9db80070e7a0a9408e8369027e0e34a7c400980ae212a003d609000e4b3415f4007846a582413e8007246a3c02003c27b037208d4b0482431df648f4a6288750fa61f2443585ab04fa0a444da931d204e001c042807d04aa404c0048125018218441288d5f2021002601b841b0eda02fc1294007a63a409c004825300fe09540439013000e1cf40d5873680ff00dc20d807f03f21db480980bf8e7a4042004c0370016002405f8143010d0a46a6288750fa616ac01b8325035a1b24381800b10fd09ee9db960884870a1413c9024818303048644235ac1208d49db8ecc846b58247648ebd04860054026806b04f63b2c216823510de160434a869d0d36235c75b8ec505fa0e343db8eb50c2226d415d88d084f73b24b048ea504f6044c77d42359d92582411a82bf048601340358ea51d7a16ac20d85d1047210b4435887110de046c6de880d1196235c75a86051d82492c129838d079a3adc39e89b5064a0ed2121d1772c1108d6966960883733b340dc9028823b404c75b827d20e104261fb916a820f4f3c4b4823481d3196c9e784c0807700ec2d981e881cb0ddc24f4089a46a00040448243109a0392073c27d1f39039607280e9020e039c04494912c11022608380e9023a4c84084808908a504760839609011310a4083960301d207fc10382730112016411c8001135e106c01b80d102c609d47e48fab088e485c408878510d6242c2eb881d023a1ed41488ce904c50ce637c8f74859717841e3429782f252ca130c2cd24f507e68cb886b02360d6c1c341a78d0e1a044b541878b6a52020b2c41b122901562d7869d006608248cb96010e521c94435805510d90246020841b0d3a048c14b842d299a37b4394872510d621c410c81a70236232c2b383cd284605949c086e310a6215c428884903f2232419c80910c02098206fc5b107f5025e020820880ab159412a821902360f340c385670d3a048c11e80410836037c1cb8607101a015420785cb0919015602a80970f69037e37183f302ca048c11e80410836214c42b8851109223ec0fc88c919ca201406f85cb0cda18041658654816b061ca0a8a1b1ff624443b6805503f101ee86380fd1e45017602e857a801f02d403d800e876b0aec1da44418d3a485221dc03900660104740440f8fc6240440243cb881e12421ddc4c5279d0ed639885af0ba90ea62da81230d3a51fa104c209297d0da686b869d20e1044e089801e852f16bc368929f085905de99092f108a5047e75c907920f605dc84240fb84f23d4a02bc0930b62157420d86070352069c01894c728de23dc39b879b10d603ec8b682970ca219f447581f9023e015c3b6435d9196208a1adc3310acd0cb63c683b485eb10a41d4421f87ba34320e2c21f038903de03680f685e71e5c78442e387621daa108c21107950a66b188001002e1eb43ab86d50d1506ae1599010833b36dcb0b41818f4a122a09bc807090a1b3209ac0390ffe06b4005815080b70c0c83a400da2de21dc02d8495001a10ea082c20d06a2248a06ac0d501df012ca8840d58a02074406a96330c8e00aa06ac429038e06f400b80cd113617bc27f81d1272e0a6428080d5020a126206ac1d10a0200ac21481c7037a005c066889b0bde012c27f81d1272e0a6409a850109ea48d4059848701de04ac0c082e3026e1cac23893d90b32538cae580d50bb2031a09bc01728161afc29887810eee1b6c09b929b070904de17a8137077206720c0c783290a43aa077c429038e06f400b80cd113617bc14c81d1009602cc232832d01de06040b7877b2b020bcc35a81ab06ba110209ac04b026a008c722413589a210a42278c51002e226c0de81c70bde140427f84830afe1d7c91a835b026a1eca1adc429089e314400b889b037a071c2f7923506b60d76628857f25360e2a1adc44d1d250cde948834e858318241b4835a83572aa45ab87c10356))))) (q (q (q (ReplayFast.packedGroup 6 0x91c038826f068e18dc28084668393178496b807104de0d1c31b8501029906fe0df81c901890ad602186d2807f010401f8e9a808b011478c42b197c62fd45648c7d17ed0abe59b8aa5165231f459a42ab85723efa150d34b059d016e18e805a83db07b43cf4277a79e09da03ec07d0ed9024e04985b9055615720cac22f03290a6691a893285230094166427b8d3a0c4cb0042738886179c19b4257a63a24ca122c35712ba0db2116c21906ee4bea0afd25102bd04c60989498842b0a1476141e784da16f43d682bf0c2d075619983ae839b006c26b41c38d021242087c0351d1d033606086df0af606b2055d3a92c310056052938a8013002400a86ad18ce091405580cd124a043a066c015001202aca5b8001019a04dc19f86eb003a47744aa40cd8e921d4c00487430ea2005436b801d0d5a091432f88ef019a070c229838b02fe475a0e1c78900020abc24340cd803a53fc3c4800106a6084c8f140ab80121d4c3a884d3092100269db8751001202ac2808051089e1d440048e72802b005406687530ea2124200ac6ad05f60054a1b825707ba0e641ef8753071e451c3a883b101660d8c1c282ed00061424158814b1ec1033626986ad05f600543a880ab8ea6002424786ad18ce1d243a18405015650dc17d838f0732008c25184710b220ad2055c0090ea61244227844d091e1ab463387490e8613cc066917d01560bf401184a305220732055c75300121ab463384f322fa123c0668491089e11343a4803b07ba08cc0e6827b038602ac25141cd84ae3a4a078cb2516360dc458c4045835e3daa004c1cd073201143a987490e861ab412286d7053221ec09a80090d1d011602286d70d5a00ec30d82fb01c21d4c3a48743048a121c22d80f10aee225c8d385db08a503c61228215109a21cc22940cd8e921d0c1228213069203c2022c6d70d5a00ec0e6861b05f603841cc87490e86091423b8045026e243433180cd000d073601d86ad0c360bf2066c21323c1014e000801710f500ee45e81cd071624cc45e805303aa0e2c0f387530e861d241ef801d039a1c8c0d285bd026a0db422685fd09321a3c07494f3019a3c2401d41e7917a014c1c581d5039a0db41a28fb720ee14047b08321018d075602981cd06d2005c1e3893303a71d043a382bf04e5065e0cb822c83a33cec7b982b71ec500ee7878fb7210e00ec81e41cda76e014a0d6d0731f920c3c7b941a387963c2207fc0ff1785015607f8054816b03fc05a409181fe02420b8c0ff252d05ae07f917282bf03fc404415781fe231a0a4c0ff118504de3a4874301f503c610a8576819b014c1b480170ef61e240668487042a43ac1ca85a2818303044c78fba8183010c01f8f64804f009c171816b1e75026e163855e80a7026c1b480d5018203c445e82c300a603c404d92cd034a3edc8448f0f207a16dc049813680a703c404d92cd06d222f402983df003a0b0c0f88bed15922fd41b282da80a7014c078809b259a22f40d2843d011e0b0c90f8f0f026f1ac483c40f180a6026c96688bd018203c409b83df03a207240df820b02ae03140a4843d1c260d2c0b84157826e0f7c04d805303a2030496688bd029202a421e413781360da406a80c101364b3445e836d133d03c607880c101364b3445e83df03a204dc0a4c36d133904de00e92cd29e6058a078c559029103061b4801f00a703c4b1980c1117a0b0c04d81d307be04dc0d28052826f075445a40c1813607541ef81d3259a061204dc8bd01360f7c09b80c122f603c40ab81ad0f5a21340af81a2835b055c07880c122f604dc45e81a3013604dc06080f102ae15643ab871122f60f7c45e815fa6e2057a0d1c36d0ee9055e060809b0e961d142dd81350bfa030404d874b0e8a04d4321867f02b255d2078c8bd0715030609b809b07be22f4060874b02ae03c41c5815f86da0bb2078c09b02be07040e588bd07be04dc060874b0e9a055c925942b26e220ac07885910b3224c41b680a50396001c169826f0346017c00a834109de203a0d1c2d30359057e04d80c10e9604dc45e83df02ae1ee43b294f10afa0e2c3ba4157a46a45dc12980130b120a948e085f11ae215f41c58990818315640ab9177002a026c1ef82530b160bf40098589054a161c008931d057a0a849fd927306aa478457480c082af0af41508331026e026c1ef81a5000e0e0c0ab94f30f8e073400e91330882255419d83c282af0a840038157068624ca0abc09b07be04dc15082bd000e057c1c183690e46069410580fb05e6079c3dc87650e220a940d1913302ad057e1a4815f01f60bcc0118eb0857b026c1ef81cb246a075c0e0800707a224c415e43d183721e243c196110c5e24ca15ec36901360a8400b82bd1296082a15ec1370136075c15088bd07a21d5c2869235057a113c1c5895487a3026c0eb9273117a12cc9eb80cd0716157a1c1c147067604ba150c007106622f41c1893284b706e413741e184b617a413786af07f904de45e809b07be04dc1618557071624c4030413786d222f456482c3003a2cac1c592a48137026c45e836c813758cc98e806706d222f40f08647090604dc15083b901350f1e1b4801e83a707440e942cb8cba1ba4976849883bb017c1f44105820a3ecc16541538b7a054c2d14065856e019207fc4fb098a03fa0d9c1b30d6106560ca83db03b9) (ReplayFast.packedGroup 6 0x70c0a94111a1523c848398f731f9243440d681230b720a22086c01f034e54b205dc8750176534200fc01f0043044417c80d302d20fb408682f908fa0074269812d004207242ce4021804200040b4858f05f2032c0688485021a00742698453025a24a40ef878906a60d440e6829f058e04f20efc4d302d2007417c80d308fa04440868453083a4a4409d810d087d0446086801d09a6114c09680010a320442096c12d02d30084100412d8716000400e84d3021a1f92088d63723ad008626981110ea200843a08747021a0074320812d08a50446000894e821b05a417c811102d21d1c3a0813503be008408641df846e05a60008cfa8213042400888e081cb077c61a8c2d18662cdc0728555000657345fb40e5845a077c61a8c2d18661e8c61286e1166e08945fb95cd0d8a03943dd800328c20a9c288954111fe12cc0a08539086601e44508c2908a64ff4a8e826d02d108b672f8c3283bf077c1168c1283bf30b461987a3166e0894612837d2c9a1a4c43084b311f6077c2f6964e845b30b461987a3184a2cdc1128167117a000c5fb814b06ee08b40bd945f0fda12cc2f6889d2a8e10cc171c01d08a5028e16280a3121a04da170c54708710b6e2628032857f1ebc17242bd83ca0f2a154c0d301a90a9e9f28e83229d0a5e013802500cd09ee1928f5e810f021c0cc4261a59647f47444043806e010c74a425990f2160401440719d2a3af475d80711d1509563af82c117f50856196821482ff00840bf40598eee0162125c0091b11073600881cc821f010c08742438b7e49ea11fc2a904f508de3a8820083b7076c0ec41e9856607a210ac62f0485018e32e806283e70faca0581908357154c46f41a989a600ca0bfc17f05c1066e3d683ff0d1e05fe36a84068113022408a41738cbe13320b2c3e500760f8a0adc48315f10556592836f177905368438eb920f241f4302951e80b7053402d824b1f9505461068916825b05fc2bb40cf8bf2033a05cc3d910c63be401c8f42816b0c4c02a40978d3a00f420d831311e2048c04b91970aca09ec12a886b03521e640b9811b016a0f32055c30f1d15023e99092ed095d013603f9096808b066c4a1403380663dac27a8044806701348bd801d1d8600cc0bc907f009a0114850808f23ce13cc86381ab003a3f048f39353008a3b0c86293a900aa160c835408f9f82050405588e8809b430c00e804d0be500ce00e8ec30066023c3f380b91f82050409688e902aa048c8358045003a479c2c184bc825b13cc02240b9803a0134861804523fa13c499b408f90e20074761803308564282022c01d1d8642fc04790c70a0213f47b590a1218200cc09280b90b8a04b483f817929763dac0a891fb008904b604790c702b602e600e85f3011e431c280801d1f82127405c8f6a811f04b485f869b0d7600740b28f6b011e17ca0b2c01d0be613fc860801d1d863f0413f907f0d7608540f9888f029e04540b2422387ee49ea10ac01d1d863f0413f907f214200d401491e7218a06ae1e49242825b1aec00e804d2186023c96b8f6a8173111c05c404da1423b0c01b85ed0836378422994c5042a21ac43a887102361fac465812d1ed606ac35d804d0a6e088c83585c902461a74189827b04aa0f341d4809700aa1bd40b982190169088e2f68222809b17b42298215025a06ac0268223a402001a026d0c10d763dac850906b0e0a1a74189804d04b2025a0d5d0c709fa52dc99b415ba96e08da096c503042a17b402784f5217e428476194c510e2232c435889308a608fc2d5869b09fe430412c86d102b6142c3ec923f06b241ac096947b29ce0c3428990b7212238cc25381ab08160e2a0add0a11d8608542f6804f09ea42fc34d85ab298a21c446584ff21820964368803b0446056c8358109000d056e0ad830d2122390cab04215842a41fa11bd41f022a13f40b2c01f092102e68568451011e16f485090bf024a3b0c0208fc1046e16e40b280ab1bda58640d280b923ce3c6493d800107920384978825f8a4a0e2a055cfc102820f5c187906b00120092047d0a1217e04942288ec30bda010486385b50d36097c8bd8fc1046e0c9c13085890b760a5c85696192c1e02ac0b2919904ea0aa4848808f054a0e648354297a18e45ec7e083270d3642842288ec30bda09d48f392012c1e0aa48354261a18e114412f917b04c2479a12fd0a1217e0494761829720fd096639793b12189090613f8eba8447007c00e800119f6114cb1b91d7071507262298803289502f67e4831120e501c61909352805b02f4153400da2f61784038826f068e0cc400681c90c6e09642f68fb720c241e401684f328f2130c840402da0c23edc7b09089055207d2006d2d700e24bc431b802d088e08340fe92e905ea00740e4800d0bc201c49788637041a4ba4137834b039209048cd811d0d0a20da006c08f016241f475c8fb720f2466c83d80350b7210c4342886b001a12f2016c02d0c6e01c42f0826f068e0724111804b009e16ec3ba84f50b4a00bc198825f1fbe3f847e684c30861097e12793531026437412f9100844718dc03885e104de0d1c1208436805b18dc038812d0bc209bc1a3801d048200b42238437011e16942df84f51d723edc830907b20f2420401a8237025205920e4d17b0c6e3edc12385e100e209bc1a38637057a072411142bd8bc2)) (q (ReplayFast.packedGroup 6 0x93407540d38a6e077c0d480eb02b600840e4838101a6000c2698487004a032c0f382bf03da0dfc0ea41ed8fbe30ba0f3c53703be03ac0ad802103a60752075c1c9088e008429b802509a60b3c9a580eb003a134ca7e95e90321077e01081de83c3079c83c41df83920be48fe801d004a134c22382a3011208c40ea81e103ce0cd402181df03d304f40f841e79f7609fc75e41df88624a7c0ef41e19f9609fc76641df8a6e134c39782ef1fb60a840e941d5839247f400e8025054614dc2f681a91b9641e4843907722be3ae4844804311ee04f4438820904b2232c34b86990cea19bc07f82ee83a706a40008473084a21f20adc4d302b5073e075801d09a6472a0e6d097050a3aea078c001058607b4239887d01e208441408fda839324cc00e84d3246a04520c6c01d28f221bc46b8871119600a439785810d3a1a5c34c818d05de371c1e185f50f4203fc337813a8187106c39640198aa613440278001002e006409485f90f26030a0e2cfc9276e43620ced02720521cbc8114193a1aa435c39790ce82b31a7c350814882570424003412989a2016a090c73d22d504768398f0d056640ea067c6e101fd02368dc812b102e16041ae405b809e1a3202cc04f0d1d014602785bb032617f2027c01f009e1a0c31f8001002e033c33f8121004a19141ce85f922f6016c90f815908a2191c028878100b20f141fc823b02210146341867f0c7e19140008017003e047444b81e1011a0e348308eb920f2420447b92750251013e98e863f0c8a000400b819d003e007424c85eb0b461344180865d22b201d40288e15038a072400981cd054a0bc40278272839b007400f8dfb0931072604d80230162133a028c19d09a218fc3228001002e007c0e4801d09320c0402885eb00ea456432e85a30722008c26780b1038907260ce801d0391067626882e2809f11a423c8001002e196c268863f0c8a007c24c85eb0b4601d432388730722067410281fd068e4d9c18094a5009e1ddcada92ce809f4d9c23c863f0c8a000400b801f093217ac2d1864703f21c6402783e506660e7a0cec63f0c8a000400b801f093217ac2d1834d05e2067470041c589a207120e4c4d108fa071600f82df0931070e573893501c906b6012800682570adc398812a830f0c2c0c341a7803e095a0cdc44d000d04a609482ea832f16cc12741938bba176c105963682d71bc437b86f902d505fe01282cc81230c4c04841739086222490d411182220d3a030c06102d30c7c1838f5e82ab043c127414f888e041a09ec12f029e016a078c36101e20ddc0aa412b8b6609c2053d60d1e75022e053829480e3193c8f691b2807f00fc7a1402589e6111c226802508a204f42de86bb0bda022c27e91dd0cc621342ee8105090e124405891fd025601c413b821f02a70e2c493412b81164ac2082c84d027a005c0e9897c811704f400b85f90116074c1df86830c7e054a045c447089a009427e84870922041c0954071807611c416b8033162201dc045837b08461022012c44d09fa114409e80170b7a01c42c985990d521ab435386d5041e0474243849100ae029c31a8471020a54dc01241058b261264165810480e304f400b807103a6192c67d40718b7a01c436c41058f260412038c4fd092247f42808451027a005c2de85ed0076079c8ee866324f61c042ee81372b960ac4157800300e2052c8f9413d8b7a000400e8447027a13f427986d510221134426816903a605cc24380cb08e24d1c750416989fa11340adc021092104f600092b0827711340194135835e07a2096c245001904460068350821b022407240f59e760a0c7b840b7838a02dc4c4408f836a09a4036808e81e7116c45340e9851a3312066ce8b1d6e0c4c1878ecd276e3a5205cc64f0f4e4d0202bc0e9082e460a012c0f300ae45ec00084510792033405c80d501c24bc401282cc817302e416640f3a6220e2a02bc44d0cba0f2434787ad00ae04341664057a2f60f24066844d0066111c07a81ef0a4a0004037865d0d1e1eb4a5180f3052e0ebc096918125d2044402b412d840e064c1d6829d00ad03ce1548c5080af0f241308001002e03cc02b411185a600041e780a52b8a18dc13086150c3a187c14e80cd025a134414b8525026a0752079c2d300020f3c05295c50bc218dc066801726e203cca5087f3004e1064088813b0f6214940a9848104a904ee01380cd02760eba088c2630efe054c12a40f3800209940709311071103364cc95cb019a44b4268825e80af015c06740cdab96266400085910cae187430f812d0222033431b84d10d1e03cc3d880f7043a0a5c0e8813d01c209bc8f0848706621c74199906321163ee4a3c886b02362fe42b3909309ee426a09ec999026b098c24341119332195cae5861d025a0a42066c9992b9602940888e4f03f60332096c7ad02b61a3a088d18103fe033696e838a80af000400b85930b32162c89693712302016410381ff07564b7446a4025819a0a5c05c866b003e0094060850f26a63f24a37860500ad00960668297004a007c08840cd8002005c00f80cd032d04460e7817d0a1e1b9403891f302460fec9a985b11f91033605c8001002e007c240819a8173007c08687ad09b605fc8bd87230cd616f43a9824b0a0202e4088812d0bfe03342bd8fbb0ff63c4a096c7530f5a1d0c09a8001002e) (q (ReplayFast.packedGroup 6 0x16c268800d009e122c02b863329820064074806312760094166806f08a23ae4001917b136d006601282cd0bf613443d8805900a6007404080190822126416583f905e2006a037c4d1001a013cab0401b801a013c1358269011e164400d868880db0b0c75c8201010a251a006c01d001a05fc09440119f923ee43988fca8007000c079806f115606a4042829a801b1264094800d048a0042031c1eb08e612dc1af401181c211340b992f0801b098424c81290bc241e475c804f210e16c447b88751036018c00691e1002200dc0128fb7009e421c335908903d2023412c94dd20ee420c0f782ec801b015c0068019009e00942268105010204448fe80eb05da0d1407b839903b9018e2fd804f210e41e42d88eb9006e12642f0866b22e25964031801123f600942268fb703d24224036815504b20d140f7908282e702041b6413f96a202140e741018e7a094a038c0710a6e07240c18b9d043605d40808c5b0972037462c87a70ade22ec3ed81b7168d01c609f8c5f03062e7462c81730a76315c080807102ea072406e80a118b505ce0808c5b18b21e9c0ba802b039212e406e817308aa123c059856a827f31640c18b9d02ea00ac0e4810118b614fc0b98455091e04fc243418383ea07240808c5b02ea12e4327803b18be2d1c62c95271176233c9d28bec82eb040462d81c902ea12ec62c417585b631520a7cc791efa1dbc16c410198b20404074413f827e134462d413f98b202cc0e484c518aa23b43ed8b471176053a080c1c9096e12ec09f4071805607d462c80b30a92316c038810118a901c63d381c90976037424784550bea01c20b7c4bb05b5053e0e484bb2a4e07d209fcc5b00ae3152078c0f1174e0a1c5cc40b5825a02d2099c01f136104b6020818680db013c0364105809e1e4a040c04f0a4901762da805c801f020400740918b5e0242080c4c5035503a62688032814312ec88f810080a3334466680e9027d00ae015804f129e00ac02887470142190410240a1809e05d4109800680a3013c082402b834e013c028802a80d301a47b840458266011202bc4cb00ad026e19c8f6080af013c02b805a80db01b41c584510932026c45487930141026e4548451093217e4025812d0ef21dec1ac91e104de528c04d412d88a212648dd835925e101b62fc84510f6214940bf849904d64bc4036816f06b206fc98940a1809617840e381bd025a096c05081b90135034e6f687030246034a087c44d029d01a60348032807f0ad4087803e800300040e140f38002060a045c001011502de00080b6802f005c079420b80021c1a077c00101dd06ae00b81aa80df0004037401580020052104c0010465035600080d481ef000407b402b800200aa016c0010059081e000861a840b005c2bb420180021682070c00101c1068600081a083fb00041dc4077800201da0f9c0170c6907be00088b283db005c22d41eb80022aaa0f3c0012a25077e00b890c83ab000431d41d380022ac20e7c00115d507260008ade8377000457241ad80022a9a0d4c00115a5067e0008aa48323000456b418b802e168a0bbc001158d056e0008ace8287000455a413f80022c3208cc001161504560008ae6821b000456840f180022ae2068c0011581033e0008ac481970004587409d80022c12010c0011611005e00b800186d20084000838a81133d6c79d8f73055a2292000c02105f248d400e80f10462134c8f480d1268e08d406586e508f653fc09f801f011224b41d88001109a44b40d4838100060004072802105f248d4059835709a6033c0c5816703760272078c0d101e20be4269801d23d20004426912d0aa60be491a810d09fe0a5a086c02105f248d400f95cb018d03c617c801d246a032c372802105f248d400f80cb09a600748f4800101a221348968761004a45c419d855b018d0346269801d23d208c400e84d3125a05dc00340cf983212d461140cb8a6e033c17c80cb0042134c00e91e90462007ca7f9347125a04fc2438177035a0afa067c4d3003a08c4010801f0112064400080e501e208c400e84d3019e046429b82f901a2273c48584eb03e5033e07881cf186214dc269801d23d2067c3cd8c1d180e193c38584d3003a47a45f383f500420d5c6178c230bea033a078c4d3003a08c4078846b0042134c00e8231003e0004086802109a60074118801f022a02240014115835212d401084d3003a08c400f853f01123082078c02109a60074118801f00020434118801d09a611ac17c81a901a212d41188021003e00742699347023202244e18003121614ec60d84eb1d41034e092814321de41444258f268043072441481c9088e008426980f102b6041c17681c9088e056c269810701e2009401082a301a604520adc0f1003a008426980890462074c0ad411589a6007408a81a9135e1e14b01877d008610c423d886b04fe45bc7d594671f7d056e00e81c9004a134c08a81e901e20084151844701a606a4000908320f2421c1a28fb721120bb483d8043086221ac08d884d08f64dc483e838d0732181424a871720c2002c71840f18392009413382f901d707a439040d38042034c0e48025076214dc3af80eb07e207ac07840eb803a134c08a80d3076214dc0e4802523fa00843af842701d60d140d4800101ca308425a8c3081d70724223802123fa034c1d884d3020e) (ReplayFast.packedGroup 6 0x3d8402c80611e760c0c18a8f5f00123d8a030d3b700b301947b0812f00820c640308059005604042f840658092007c02e8065276e1d92032c05d246a0e4a02fc00d07620aec0e894b71dcd0176280804880b30d5c91a813d03ce00240418f5e807f0a64017c01f001a00cc01f8673005e006c0038109246a02bc08992cd276e0e9a01fd0a7005f007c006801b000e00bc90b886b023600fc084801f006644e40068673259a20cc9db80690662159c86b403f803600bc01f92cd276e48d40208ecd00f6044a017c02f22ed00fe01f801f001a006c90b88711196001c22985eb00ea4564990923500ba0164ab08731071604e490180010a9e3c4201fc01f001a00cc35d84530036001c08492cd246a033408580fd1016124c948401b803e00340198453007e3a547dd8fc70086485c339886b10de09f444988d71f3a017c446920100ca1aec0a384ff1f8a161400d849080cb48041e180750fe617ac9f593211f96140479d802709fa13cc05192911f863de41c581970272480c3528961081607e412e8513018a062c1d1922a80bf114c01f8033003e00347dd8e951f8e19cc13e8f9d0086485c435811b111a480419883c317f23f0c94882df0926026407e8ef308f63f1412c84f31f9500fe229801f001a006401f8065034206ac15b82b90ee6485c43589ad000e0a0c44683b7023648042f5932127d63a2c75b960306620d0c0a882d5014a14342b380fb0942017c0cc8ecc8357007c0068e6b049e206491c92170ee50686032801908a6001c14192010f1d019600c803f08a6007c0068ec9214e3dc490b88751036019484b81a105162314078c6ad001203c436c41a180323dc400f800d26a64fc4afc8007014a143490080750bd64c848ac95c520e21fcc9f582d30a9e02d407d805f21ae06663a483ec81e30fdc0034003800603c2028c00300a10006001800081cb000c0724197800622b20c3c0030485060e001822a8303000c493402d800600b20bfc0030e7105d600181a082e7000c0fe4077800601da0aac003108d054e001859a826b000c6054131800649ea096c00303a504a60018bd68243000c661411980062de208ac0030231044e001811481a3000c068411180062d32082c00318ed03ce0018b2281d7000c63f40e980062dca06fc00317bd02f60018bdc812f000c5c0409380063322047c003198102360018cce8117000c65c40878006334a040c00318e501f60018bd280e70c9c020406d9d9a1cbc763406ba16a1cbc85740638aaa0b02024c5530056018c80580d5074a01241c5803b0fb200ac20282be809300ac2a98063201603541d28049007601ac3d787570fb21014395406b80c6402c01d85530056035424883a5009201ac90885890fb248fc1048471094a044a035c02b00c6402c2a980d50922113c2598049034601b2031c4f5009252ac0a3923500c501262a4804900561d7a024c06b09ea0122035c7130a92502c298816503f61ebc8ef801f0a8101262a48049008a00ac2a0875f0f5e04040394045828e019ca4e8044809315240158049214a01042a4851300761c8c28286a3074e45ec015800d04a21bf4113838d011614bc0438f12809315243af85410f5e0594a0584eb09d2010438f81e3011a00341c692730a261c8c040806b22f604bc1c1804880d701040358383000d01ae006923500fa3c7c8ff948900d502367b7831f064e420c7e2917b23fe52248678ec704fa408a031c02b001a0104b158553201648a49a5927300c60b5c0b2838d00e652741c5807c810f02047b28135208102063db870d1eb501ce020838b00c1018e0068041079652ac1d38169021601cc6b480631eb501f6929831f1eca3b9c3db8f5a80930cf468d4041810e42ac04090d70b563dd402080070092015c83a9235263a0c14091908923fe3b3403e93b510660b4c16a854f071501f60068f23085a21ac20d8d71209e01f480040498102001c04390d72156042418c9089246a4c741428f23001a3b3421680492cba21ac09082c522da4b1a043c081003a14aa040d17b025e051c228885d00df000c11140639b56024481d405b800600740a94059803a0b2202bc199010e09ec83a4053824a037a025c02b0095013e0158490809713fc06a84908033007400f80d51306012c00c8311048e255400382930785012e1238501130614aa01ac1072981006612384ff09ea007400c804301aa091c00685af08624d4c43882b90826232c1cd8f1a8033091c00685af1d7a429485180350e5e1a6c36888f51036065c00d878a801b003400e8eca801b00349668018801b003403c900c801b113400c800d246a3f2402590a9006e10ac43a881b004a0aa486c801b29ba142c05e401b8552012c91a81e703aa572a006c003215200dc2158871119621d440d803300323c8400d908722f600947e490d90546024c13a8533209a409c84c800d026241cc05e94350e461244ab0818107d60b7410581b50742097200dc2ff25ae0066001801d1d96006400d90d5004a43648548f7322f63f2413a9027047e088c839401b803a2ee400d92351e41006e00c801d1d960e5c084907321523dcc1238df9038a04b404b401980060074765908700320a1413c90d50486409a00cd0871f92007413f8eca801b42a4012917b21b23f240fb8c8b26a609d484c8f73017a04c4813400389a2)))) (q (q (ReplayFast.packedGroup 6 0x27c04a8d6d1f3a3f0c11c869b2c0e04948c89451178214744068729296608640b386e10ba605c202bc001030901260008f09008207fc4cc820d05ce0b443c5800d0012012401d801d06ea015c3dc80b500be1d9202bc0011e12010405484fd09e60182024c19706b5010600e800100821d94009c00100262662020c00106ea1e2c006804102f24fbc024803b00ae02d43dc84fd09e6502c0d140578002003401d812313321e2c2d88f0900120fac0a08009000206946f6814702ca13f47bc822f03b501260008f091332002402394b507d60bdc11780ac808300044cc878b001a0024020803b008e234c0c24041801201240008659024601042b68ef2808302ec2164039814e000696680008027017c006400fa46a1242000c039246a00ac0009079132a10d48ff917b005e13140038833071604d407b854e800301d491a802b001a00048ff917b1d923dc486b91c1134a02d4057909680034c740098075246a14bc2f6800d00ae47fc0178445025618b431485ab086221d420d800900fe000411e80791d9a3dd4020812302a6044c0078dec80f308f42d5869d0186173c7b380b51d7d0006316907520ce1cbc2e7906f09be1554362800080af003491a80750072372c7b090891e1e26cc4c882b302020244830401380ea48d429785ab007217b4218886b0236069c003801d001a004c7b090891d7226cc03c8990802720cc19891770026038c00e923500ea04241a180571d163b342b38eb680af0e2c0068009027e010402b80830be202d408e408385aa128203fcee71e4639f405a8f0c80f302d4080906080eb00aca5b85c522d6004c01c84f309fa01d415e899080eb171400494b701923de427e84f3004a45ac009941f005e0024262848f08e207cc0f29537026500e6015803880b702847454039a46a003403a8083007201fc224807900b500e600680750112020c03c80390576269473e85cf089e14bc21a80330ce6137ca0f95f2807301e478890971d7600e42e7844f086a4f0c26f86f9283e426a044cf6305763b9a03cc07904060732041c075001a4be421a85b100b6061c22395ff089a00cc041817908c609e4780407f9e2a0aec8464075a2f601fc03a93b7011101fe99191ff00ea16fc2e2808880eb01d403c92f9014501d62f88101001a0d5c03f8f71276e026c04c8f7502d201d2051c01d0145017e02f83a48147003474591d51d92488c08080991d9a3adc37c830700e9022604c808923aa04040504089811210ec04c800d014610b443a87eb06560a148e080af820241c2051cf1f0afa3c8a050ceb706ce3b3204cc78b214e265485581010df21384832408982f200742b88ebd1cfa47540808eb7060a048c1b38ecd09fa0a24763408380f201fe0c380be80f7034431680ce80bf13fc02f40758b5e01d44799239006f10b421880371cf901d62d7942305de1b3c39784f120dd012e226804a80cb01947918ee71e260ec42788f1b024a1a6c77985b10c46465c20a94cd1bda21ac4388893119600748c5960706ea368c3168069810a0452032c4ff0c46123c02fc6230282124403480752422488c27a8589098a0f2c2388d710fb201ec2d2806500bd01ee9d582b3209101d60348623034501a602f846d00ea1194311806909ea07943aa92231ae101d678e82b309ea079482440698b6213d4032c72f00120194289940b07d6069439f854480cb188c96681a280bf188c4ca84f509fe123c05882bc80b739f415d8eba80b32c9c31680f28093050c316812c80773ed415c8f0c804f0aac78b40239f860ab48234009804e00240d6811100b201245a58033014203742628b48802f03047dd8e951f8e3ef441892168013154c015800d004e00ec00b8501004a13cc01180e1040e52dc0c7805b24ee113c3618009056e017c7dd8fc3024a0fea004d4b700761404012855309e60384015820700b649dc22786c3018200344d6800900ca077cac095f72bf2580c90b828310d63efc7e187951f69019601286d7026e0ed40c0405b88ee07b401f4023804e07d402c85530056003478e8ee70a5e3c7c7898f1b242e169c092886b07f6046c78880091e1a1a94174833106d60e1c787401780b2154c00b802b004e24ec2268f1f0ebe0ec40fa803b004617d408240178056009c01d85530ebe48d403285c701de402c10380e1002e00fc23b86fd00d214343ab87af00b501a600686792bee0224afc9603016a0f02032c03b01de009c8058553005648d40608207001a111c226803302e6041c17086792bee1df427780298d2a00a202cc02700ca00ec02c802b001a000431582bb056602cc2a9850109e624ec24784b32bd601c410f924b0be226c44ca9049001206bc06940658076009c02c802b001a0aec059855300474d2c939893b091e12cc26295eb00e21ebc16b82bf0eae008c3ec870f25ed016641381ba80932d2c0d684bb0221009e02493b700b20504034802700ca00ec1248fb71f72007c012807f225e241400a82071d2a364c0734069849200ec034820701c2002402c814100ca119c012807508ee07b40174075801201640a0802505161b7c95f886b11263ed43a98fc51f7e539c217406980b200240a0806508ce1d443a187490ea61b5c36a848f1e121e94934924b02da255a032c305062e0c6c7dc80091f69016602e805880c307940d1405980ca) (ReplayFast.packedGroup 6 0x51d2007c229044a005a006c001001e00340008177010a2ca2007c17704522f9a006c00117ce0004072817717d2040c0b78be4801745ec097400589fe002c0078019000a00ac006801d2446457c142806c800b003c91a84ff009e13d400c800f246a007400580010056003400280111d7a39f401e842d298e21c42c088cb22861404766400580560034222801900160004002907b213a5314a8f88710b02232c8a1850121690016015800d0016003c00e9235003211144c9801b0cda19c40258001003e372c78790792102053408f94c52a3e1154283886b10ea180c303887711261f4c0ab903d291e222c05884931086001200fc2850015006e000857511b248e401b9079050a3af200cc00f003a002c27f804b09ea00bc222801b0a02007c006800100d6173c0728501003e00341848015246a0504312801921a6429478e86c1018608f4003906f07ee484200dc021001e13fc00e804b005e12cc00f800d06ae48d400581410036008c247802708aa00a40658cbf16fa08844438842805302e400b817b0139009e04b808d02f6023a011c1550ce2021a00dc01d009600bc2628021003e0034005801b0ce2022a00dc021003a012c01784b306ae0504262801a8043017400a401b96de32d40bd8cac8033007c006866d0ce2189400f82c107620074006806d002a264c1ab82470e5e1c9c8558f231bfe4334197827d108206740a4815902121734061823d20e9003e00e800f00962552007c00b09fe000400f8501003200347e5881f003a3a547dd80432a3e18c42c085f52799002e00e804b00163f1c00c89548017003c259804b1d9213fc8678df10002050412392351e3e429c018801b06ae007c28084f5001a089c0c990d7002a432490b94c70c621a6c43588710c06180444988cb1c961e8407f867d0dc22394a1284e5108a002c0d98328803700ac0259085001e429c91a84b3001a16c401b887110de232c46b84ff0096433c6f8800109ea140486490d712361a6c72585850c0618040b5400f89fe00ac007804b005e255200bc001033d005600080c6802700040724011803a3ae2004c4330b3d000e0728b39166a17d4114814e800300ac01380030002074400e801100260094026803f090213cc004893d1f7100260048003001a000415b83d50029002600e8011004a009c001800103a2008412480010006572c00980a50012003400881d100423de415284f309fa079402685a70d763ee43598fbb1f863f141e9801b0716152c2598445032a005c08b828f17b50086008800d0006000427e84f3002a0adc4d640159f723eec7e280531f85004600980010006572c00680230b5e009c0e88067005a081c00a80c1002200cc2828035135a0adc7dd802900421adc28992f6806b04ec00980010006572c0168011002a002425980348067004400080032b96004c016801500121204019803582ea043c01f4011802600b400080032b960054070802700ce0744011800d00221cc475d908b135a09040be8055068a5284831402d8006018c2aa80030002009c03380132b9602940048807005a065411781d9295a1624098804d01d617d40fa402d805a000c000802700ce01c2016c02d06ae000c000802700ce00240e780eb080631ea016c0030002009c033800d00120d141b98152804f0354009402380060034000909b056e3f2a010cfb91f8a06c4b2340038042004c0008481006611ec0118003027a002400e803f088e2b6c09381728043004c0f38001000624cc22880230006000422684870042009c79d8e8b04fe3d82013c0010182008c0098003027a00340138fb705da41e48419089293a0632013c00102f23af4b01949d00b5000e00e80230026079c00680010006120423b8027089a14ac90f80c10e5e141437e81470ee600a690b8871119650d41e1402780261204000844d0d85000e011801303ce0ec400680010006121c00d8447004e1df486990a51d8e3dbc01a949d008a015483740278046004c0f380030002006c01084470a0a121c060800d004e081c01694ab006a4bdc0a38679005226ba016c033001a0024170817500ee18b4036853f00d1009e011801303ce000c000801b0012065c2238505090e00cc1ab800d034a07040e5802705c2085c0ba872f042a2172013c00101820034a558035028e00e433c89af0aca06347da40218a0a00cc000921f001a002401682e1021e52ac01c89af0efa051c5b887028007004c01983b101660034004853708f6075c2a3800300b2009c04b802116f9009e3168119149a03a2001c0270c5a000c094812100a218840824003816e0d5c07688b7119a00ec03e8709017a254400184ad00ed00ee3ce83b107664fd40404027876205d425680270042024c06f817f27e9008633a84bb00f64fd40104027816e2f6c0658cc7188606241fa80db02be059c65f4023804e13cc27e802507160e1c20680130002007400d84770662079c060800d098a1dcc0cd86c3242e0cec43583c30236224c01d824917f2008c286818280773f0ca738fbe804f009c0128001210a3edc00e82831d71009e012800101ad004e000804900260094499401380021ee4024877513323c2402080a901b21e2c32c800d0b62106c90b886b10ea21c48b788930fd6232c0098765025e0d9c01d8047293a0a948a580270bfe015c27880650572)) (q (ReplayFast.packedGroup 3 0xf0c14180aa8043006c1238146803f006c1238147004a0a2a00dc01d048e006c00a801f0a0200944d683210779007e00f801b004601bc01080148047005400d801d048e26b4191852a80430074123802106462172010c01d02c1007e00d8247002a007c0f8401b800a006c010802501e1008600d801f803a091c0b189550b7a04c200dc01d048e006c00a815d00e603d403791f28037006c0008247025e4d4a00dc01d048e078200cc015003212ec00b837f0bea003432887a307ea003c00d86e128be593c37980ff10b2052c0a288ff0e4e22849fe85170d422254273401b803212ec000810c8033003c00686510bea) (q (ReplayFast.packedGroup 2 0x1e9c00b800f032200641bc85f506fe00240ad40038002004c005801504ce00740028007010a2cd425d8002800f033400d810922f6001a005c01300020054133802b0016004407c80850005002600680090219002e0028025001500661628018801b0eec006401b9d2a001400a8021004a006c00e8247003e) (ReplayFast.packedGroup 0 0x4c00080030352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34749 : (runProg 6 (evenMask 217) (s34749,get4 s34749 0) p34749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6293 := (m.poolC false [20, 23] [30] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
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
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h86 h88 h90 h100 h102 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s34749 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,Z7276,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4380 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R Z5351 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2701 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z152,Z3668,(R (R Z7506 u24 24) u88 88),Z152⟩,⟨(R u20 Z985 20),(R Z4692 u107 107),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u102 Z1965 102),(R (R Z5586 u90 90) u124 124),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2891,(R Z6721 u98 98),Z2891,Z2891⟩⟩,⟨⟨(R Z377 u24 24),Z3864,(R Z7646 u98 98),(R Z377 u24 24)⟩,⟨Z1289,Z4882,Z1289,Z1289⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5984,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3097 u44 44),(R (R Z6918 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4116 u76 76) u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5055 u76 76),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2518 49),Z6204,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z7104,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3512,(R (R Z7314 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R (R Z4416 u90 90) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5396 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,Z6464,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R (R (R Z7524 u24 24) u88 88) u98 98),(R u65 Z221 65)⟩,⟨(R Z1071 u86 86),(R Z4732 u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2002,(R Z5747 u112 112),Z2002,Z2002⟩,⟨(R u49 Z2929 49),Z6761,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3895,Z7729,(R u1 Z411 1)⟩,⟨Z1305,(R (R Z4917 u76 76) u112 112),Z1305,Z1305⟩,⟨Z2314,(R (R Z6046 u24 24) u88 88),Z2314,Z2314⟩,⟨Z3175,(R (R Z6957 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z660 79),Z4172,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,(R (R Z5109 u90 90) u107 107),Z1482,Z1482⟩,⟨(R u113 Z2538 113),Z6264,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z7176,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R (R (R Z7401 u24 24) u88 88) u98 98),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4508 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1798 100),Z5453,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u102 Z2787 102),(R Z6556 u98 98),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3764,(R (R Z7548 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R Z1100 u24 24),Z4765,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5861 u107 107),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2972,(R (R Z6798 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,⟨Z1375,(R (R Z4964 u76 76) u124 124),Z1375,Z1375⟩,⟨(R (R Z2369 u38 38) u42 42),Z6111,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3208,Z7042,Z3208,Z3208⟩⟩,⟨⟨Z705,(R Z4272 u86 86),Z705,Z705⟩,⟨Z1508,(R Z5166 u107 107),Z1508,Z1508⟩,⟨(R u113 Z2572 113),Z6343,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,(R (R Z7208 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R (R Z7489 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z937,Z4552,Z937,Z937⟩,⟨(R Z1896 u38 38),(R (R Z5560 u90 90) u107 107),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2847 127),Z6628,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3826,Z7581,(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),(R Z4818 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2102,Z5910,Z2102,Z2102⟩,⟨(R u63 Z3024 63),Z6862,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4048,Z512,Z512⟩,⟨(R u20 Z1399 20),(R (R Z5008 u76 76) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6159,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3229,(R (R Z7083 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨Z722,(R Z4316 u90 90),Z722,Z722⟩,⟨Z1542,(R Z5192 u124 124),Z1542,Z1542⟩,⟨(R u113 Z2624 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3405,Z7232,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z7289,(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R (R Z4397 u90 90) u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),(R Z5360 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2712 49),(R Z6412 u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3684,(R (R Z7511 u24 24) u88 88),(R u100 Z174 100)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4704 u124 124),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u102 (R Z1972 u98 98) 102),(R (R Z5648 u112 112) u124 124),(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z2906,Z6732,Z2906,Z2906⟩⟩,⟨⟨Z383,Z3874,Z7687,Z383⟩,⟨Z1293,Z4897,Z1293,Z1293⟩,⟨Z2204,Z5999,Z2204,Z2204⟩,⟨(R u63 Z3127 63),Z6935,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4130,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5077 u86 86),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2526 113),Z6220,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z7127,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R (R Z7319 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),Z4426,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5409 u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2762,Z6492,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R (R (R Z7529 u24 24) u88 88) u98 98),(R u65 Z232 65)⟩,⟨Z1081,(R Z4738 u76 76),Z1081,Z1081⟩,⟨Z2024,(R Z5823 u107 107),Z2024,Z2024⟩,⟨(R u113 Z2943 113),Z6768,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3927,(R Z7768 u98 98),(R u1 Z426 1)⟩,⟨Z1309,(R (R Z4937 u76 76) u86 86),Z1309,Z1309⟩,⟨Z2329,Z6056,Z2329,Z2329⟩,⟨Z3188,Z6980,Z3188,Z3188⟩⟩,⟨⟨Z682,Z4180,Z682,Z682⟩,⟨Z1495,(R (R Z5113 u90 90) u124 124),Z1495,Z1495⟩,⟨(R u49 Z2543 49),Z6292,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),Z7187,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R (R Z7407 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z875 20),Z4524,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5518 u90 90),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u102 Z2796 102),(R Z6568 u98 98),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z275,Z3774,(R (R Z7554 u24 24) u88 88),Z275⟩,⟨Z1142,(R (R Z4785 u86 86) u90 90),Z1142,Z1142⟩,⟨(R u102 Z2060 102),Z5867,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2983,(R (R Z6803 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z470,Z4020,Z470,Z470⟩,⟨Z1382,(R (R Z4971 u76 76) u90 90),Z1382,Z1382⟩,⟨(R u106 Z2380 106),Z6119,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3216,Z7046,Z3216,Z3216⟩⟩,⟨⟨Z709,(R (R Z4292 u86 86) u107 107),Z709,Z709⟩,⟨Z1512,(R Z5170 u124 124),Z1512,Z1512⟩,⟨Z2594,(R (R Z6352 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3359,(R (R Z7213 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R (R Z7493 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z964 u84 84),(R Z4634 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1901 102),(R Z5565 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2855,Z6663,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R Z7596 u98 98),(R u79 Z334 79)⟩,⟨Z1259,(R (R Z4824 u90 90) u124 124),Z1259,Z1259⟩,⟨(R u106 Z2115 106),Z5955,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3057 127),Z6890,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4062 u76 76),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u20 Z1403 20),(R (R Z5032 u76 76) u112 112),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2470,Z6172,Z2470,Z2470⟩,⟨(R u63 Z3237 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4338,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1550 u86 86),(R (R Z5325 u86 86) u124 124),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2635 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,Z7237,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R (R Z7293 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z4404 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1654 u88 88),(R (R Z5369 u86 86) u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2731 113),Z6428,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3694,(R (R Z7515 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z1026,(R Z4712 u112 112),Z1026,Z1026⟩,⟨(R u102 (R Z1976 u98 98) 102),Z5660,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨(R Z2910 u88 88),Z6744,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),Z3878,Z7709,(R Z400 u88 88)⟩,⟨Z1297,(R Z4901 u124 124),Z1297,Z1297⟩,⟨(R Z2214 u44 44),Z6019,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4138,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1464,(R (R Z5084 u86 86) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z6232,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),Z7148,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3539,(R Z7343 u98 98),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),Z4472,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5414 u86 86) u112 112),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2774 u38 38),Z6523,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3746,(R (R Z7536 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1085,(R Z4748 u76 76),Z1085,Z1085⟩,⟨Z2029,(R Z5832 u112 112),Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6772,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3978,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z4944 u76 76) u86 86),Z1341,Z1341⟩,⟨Z2344,Z6080,Z2344,Z2344⟩,⟨Z3195,Z6990,Z3195,Z3195⟩⟩,⟨⟨Z690,(R Z4254 u86 86),Z690,Z690⟩,⟨Z1500,(R Z5134 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2547 49),Z6304,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),Z7195,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3591,Z7417,(R Z87 u98 98)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4536,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5530 u90 90) u124 124),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u63 Z2815 63),Z6580,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3794,(R (R Z7562 u24 24) u88 88),(R u102 Z286 102)⟩,⟨(R Z1154 u24 24),(R (R Z4793 u86 86) u107 107),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R (R Z5871 u112 112) u124 124),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R Z2990 u42 42),Z6818,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z4032,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1390,(R (R Z4978 u76 76) u90 90),Z1390,Z1390⟩,⟨Z2384,Z6128,Z2384,Z2384⟩,⟨Z3221,Z7052,Z3221,Z3221⟩⟩,⟨⟨Z714,(R (R Z4300 u86 86) u112 112),Z714,Z714⟩,⟨Z1516,(R Z5182 u107 107),Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R (R Z6359 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R Z7217 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R (R Z7498 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z969,Z4640,Z969,Z969⟩,⟨Z1923,(R (R Z5577 u90 90) u112 112),Z1923,Z1923⟩,⟨Z2870,Z6700,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z343 79),Z3847,Z7629,(R u79 Z343 79)⟩,⟨Z1274,Z4848,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5963,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3075,Z6902,Z3075,Z3075⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4090 u76 76),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1407,(R (R Z5047 u76 76) u112 112),Z1407,Z1407⟩,⟨(R Z2479 u44 44),(R (R Z6179 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3242 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4358,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5334 u86 86) u90 90) u107 107),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2656 20),(R (R Z6389 u24 24) u88 88),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3434,Z7245,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R (R Z7310 u24 24) u88 88) u98 98),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R Z4412 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1659,(R (R Z5391 u86 86) u107 107),Z1659,Z1659⟩,⟨(R u113 Z2739 113),Z6448,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3704,(R (R Z7520 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1048,(R Z4720 u112 112),Z1048,Z1048⟩,⟨Z1984,(R Z5707 u124 124),Z1984,Z1984⟩,⟨(R u49 Z2917 49),Z6753,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3882,Z7720,(R Z404 u88 88)⟩,⟨Z1301,(R (R Z4907 u76 76) u90 90),Z1301,Z1301⟩,⟨Z2302,Z6028,Z2302,Z2302⟩,⟨(R u127 Z3163 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4158,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1478,(R Z5088 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2534 113),Z6244,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z7172,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,Z7380,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4496,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5418 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2778 u38 38),(R Z6536 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z255,Z3760,(R (R Z7543 u24 24) u88 88),Z255⟩,⟨Z1095,(R Z4754 u90 90),Z1095,Z1095⟩,⟨Z2040,Z5836,Z2040,Z2040⟩,⟨Z2961,(R (R Z6794 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z3990,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R (R (R Z4950 u76 76) u86 86) u124 124),Z1366,Z1366⟩,⟨Z2351,Z6100,Z2351,Z2351⟩,⟨Z3200,Z7037,Z3200,Z3200⟩⟩,⟨⟨Z695,(R Z4262 u86 86),Z695,Z695⟩,⟨Z1504,(R Z5144 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z6328,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,(R (R Z7204 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z7442,(R u1 Z91 1)⟩,⟨Z917,Z4544,Z917,Z917⟩,⟨Z1886,(R (R Z5538 u90 90) u112 112),Z1886,Z1886⟩,⟨(R u127 Z2837 127),Z6600,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3816,(R (R Z7566 u24 24) u88 88),Z300⟩,⟨Z1174,(R Z4798 u86 86),Z1174,Z1174⟩,⟨Z2083,Z5886,Z2083,Z2083⟩,⟨(R (R Z3013 u90 90) u124 124),Z6835,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z485 u42 42),Z4040,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1395,(R (R Z4989 u76 76) u124 124),Z1395,Z1395⟩,⟨(R u102 Z2394 102),Z6140,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3225,Z7067,Z3225,Z3225⟩⟩,⟨⟨Z718,(R (R Z4308 u86 86) u124 124),Z718,Z718⟩,⟨Z1520,(R (R Z5188 u112 112) u124 124),Z1520,Z1520⟩,⟨Z2619,(R (R Z6367 u24 24) u88 88),Z2619,Z2619⟩,⟨Z3394,Z7224,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R (R (R Z7502 u24 24) u88 88) u98 98),Z141⟩,⟨(R u20 Z978 20),(R (R Z4678 u107 107) u112 112),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u102 Z1958 102),(R (R (R Z5582 u90 90) u112 112) u124 124),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2881 u24 24),Z6714,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z353,Z3858,Z7639,Z353⟩,⟨(R Z1283 u90 90),(R Z4857 u124 124),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2169 106),(R (R Z5974 u24 24) u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3086,(R Z6907 u98 98),Z3086,Z3086⟩⟩,⟨⟨Z579,(R Z4104 u76 76),Z579,Z579⟩,⟨(R u20 Z1411 20),(R (R Z5051 u76 76) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2514 49),Z6192,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z7096,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4368,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5338 u86 86) u90 90) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2679 100),(R (R Z6393 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3445,(R Z7255 u98 98),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7277,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R Z4389 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),(R Z5352 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2705 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u20 Z155 20),Z3670,(R (R Z7508 u24 24) u88 88),(R u20 Z155 20)⟩,⟨(R u20 Z986 20),(R Z4694 u112 112),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z1966 102),Z5597,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2896,Z6727,Z2896,Z2896⟩⟩,⟨⟨(R Z378 u24 24),Z3866,Z7682,(R Z378 u24 24)⟩,⟨Z1290,(R (R Z4890 u107 107) u112 112),Z1290,Z1290⟩,⟨(R u106 Z2181 106),Z5988,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3124,Z6929,Z3124,Z3124⟩⟩,⟨⟨Z618,(R Z4120 u76 76),Z618,Z618⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5073 u86 86),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u49 Z2520 49),Z6208,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3254 127),Z7106,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,(R (R Z7316 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),(R Z4418 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5404 u86 86) u107 107) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,Z6468,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3724,(R (R (R Z7525 u24 24) u88 88) u98 98),(R u65 Z225 65)⟩,⟨(R Z1072 u86 86),(R Z4733 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2006,(R (R Z5748 u112 112) u124 124),Z2006,Z2006⟩,⟨(R u49 Z2930 49),Z6763,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3911 u86 86),Z7732,(R u1 Z414 1)⟩,⟨Z1306,(R Z4918 u76 76),Z1306,Z1306⟩,⟨Z2318,(R (R Z6047 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3177,(R (R Z6958 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z669,(R Z4174 u112 112),Z669,Z669⟩,⟨Z1483,(R Z5110 u90 90),Z1483,Z1483⟩,⟨(R u113 Z2540 113),Z6272,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z7177,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R (R Z7402 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4510,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1817 u107 107),(R Z5505 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2790,(R Z6559 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R Z271 u38 38),Z3765,(R (R Z7549 u24 24) u88 88),(R Z271 u38 38)⟩,⟨(R Z1102 u24 24),(R Z4766 u124 124),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5863 u112 112),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2976,(R (R Z6799 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z460,Z4008,Z460,Z460⟩,⟨Z1376,(R (R Z4966 u76 76) u90 90),Z1376,Z1376⟩,⟨(R (R Z2370 u38 38) u42 42),Z6112,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3210,(R Z7043 u98 98),Z3210,Z3210⟩⟩,⟨⟨Z706,(R Z4282 u86 86),Z706,Z706⟩,⟨Z1509,Z5167,Z1509,Z1509⟩,⟨(R u113 Z2574 113),Z6344,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3326,(R (R Z7209 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R (R Z7490 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z943,(R Z4628 u107 107),Z943,Z943⟩,⟨Z1897,(R (R Z5562 u90 90) u112 112),Z1897,Z1897⟩,⟨(R u127 Z2849 127),Z6632,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3827,Z7584,(R u15 Z320 15)⟩,⟨Z1181,(R (R Z4820 u90 90) u107 107),Z1181,Z1181⟩,⟨(R Z2104 u42 42),(R Z5914 u98 98),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3025 63),Z6866,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4052 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1400,(R Z5009 u76 76),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6163,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z723,Z4322,Z723,Z723⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5313 u86 86) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2632 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3408,Z7234,Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7290,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R Z4398 u90 90) u107 107),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1644,(R Z5362 u86 86),Z1644,Z1644⟩,⟨(R u49 Z2717 49),Z6416,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3686,(R (R (R Z7512 u24 24) u88 88) u98 98),(R u100 Z180 100)⟩,⟨(R (R u20 Z996 20) u24 24),Z4706,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R u102 (R Z1973 u98 98) 102),(R Z5650 u124 124),(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨(R Z2907 u88 88),(R (R Z6734 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z390,Z3875,(R Z7694 u98 98),Z390⟩,⟨Z1294,(R Z4898 u112 112),Z1294,Z1294⟩,⟨(R Z2210 u44 44),Z6000,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3128 63),Z6939,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4132,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5080 u86 86),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2527 113),Z6223,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z7133 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7331,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z4450,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5411 u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2766,Z6500,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R (R (R Z7530 u24 24) u88 88) u98 98),(R u65 Z233 65)⟩,⟨Z1082,(R Z4740 u76 76),Z1082,Z1082⟩,⟨Z2025,(R (R Z5824 u107 107) u112 112),Z2025,Z2025⟩,⟨(R u113 Z2946 113),(R Z6769 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z429,(R Z3959 u112 112),Z7852,Z429⟩,⟨Z1311,(R (R (R Z4938 u76 76) u86 86) u90 90),Z1311,Z1311⟩,⟨Z2338,(R Z6064 u98 98),Z2338,Z2338⟩,⟨Z3189,(R Z6982 u98 98),Z3189,Z3189⟩⟩,⟨⟨Z686,(R Z4184 u124 124),Z686,Z686⟩,⟨Z1496,(R Z5114 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2544 49),(R (R Z6293 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R (R Z7188 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R (R Z7408 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z876 20),(R Z4530 u107 107),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u100 Z1854 100),(R (R Z5519 u90 90) u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2801 u86 86),Z6572,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u102 Z277 102),Z3787,(R (R Z7555 u24 24) u88 88),(R u102 Z277 102)⟩,⟨Z1148,(R Z4787 u86 86),Z1148,Z1148⟩,⟨(R u100 Z2062 100),(R Z5868 u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2986 u42 42),(R (R Z6804 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z471,(R Z4026 u107 107),Z471,Z471⟩,⟨Z1387,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1387,Z1387⟩,⟨(R u106 Z2381 106),Z6120,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3218,Z7047,Z3218,Z3218⟩⟩,⟨⟨Z711,(R Z4294 u86 86),Z711,Z711⟩,⟨Z1513,Z5171,Z1513,Z1513⟩,⟨(R u49 Z2595 49),(R (R Z6353 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3361,(R (R Z7214 u24 24) u88 88),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R (R Z7494 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z965 u84 84),(R Z4636 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1905 102),(R (R (R Z5573 u90 90) u107 107) u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2859,Z6667,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3831,Z7604,(R u79 Z335 79)⟩,⟨Z1260,(R Z4825 u90 90),Z1260,Z1260⟩,⟨(R u106 Z2116 106),Z5956,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3062 127),(R Z6891 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4066 u76 76) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1404,(R Z5033 u76 76),Z1404,Z1404⟩,⟨(R Z2475 u44 44),Z6176,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3238 63),(R (R Z7088 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4348 u107 107),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5328 u86 86) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2636 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R Z7238 u98 98),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R (R Z7307 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z755 79),(R (R Z4406 u90 90) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1655,(R Z5370 u86 86),Z1655,Z1655⟩,⟨(R u113 Z2732 113),Z6439,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3697,(R (R Z7516 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1027,(R (R Z4714 u112 112) u124 124),Z1027,Z1027⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨(R Z2911 u88 88),Z6748,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z401,Z3879,Z7711,Z401⟩,⟨Z1298,Z4902,Z1298,Z1298⟩,⟨Z2295,Z6023,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4142,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1465,(R Z5085 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z6236,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3262 127),Z7154,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,Z7346,(R u1 Z37 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4482,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1765,(R (R Z5415 u86 86) u124 124),Z1765,Z1765⟩,⟨Z2775,Z6527,Z2775,Z2775⟩⟩,⟨⟨Z247,Z3756,(R (R Z7537 u24 24) u88 88),Z247⟩,⟨Z1086,(R (R Z4749 u76 76) u124 124),Z1086,Z1086⟩,⟨Z2030,(R (R Z5833 u112 112) u124 124),Z2030,Z2030⟩,⟨(R u113 Z2955 113),Z6776,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3980,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z4947 u76 76) u86 86),Z1355,Z1355⟩,⟨Z2345,Z6091,Z2345,Z2345⟩,⟨Z3196,Z6991,Z3196,Z3196⟩⟩,⟨⟨Z691,(R Z4256 u86 86),Z691,Z691⟩,⟨Z1501,Z5135,Z1501,Z1501⟩,⟨(R u49 Z2548 49),(R Z6312 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R (R Z3316 u112 112) u124 124),Z7198,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z7423,Z88⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z4538 u112 112),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z5531 u90 90),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u63 Z2826 63),Z6587,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3799,(R (R Z7563 u24 24) u88 88),(R u102 Z288 102)⟩,⟨Z1167,(R (R Z4795 u86 86) u112 112),Z1167,Z1167⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z5872 u124 124),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R Z2991 u42 42),Z6825,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4034 u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1392,(R Z4980 u76 76),Z1392,Z1392⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6132 u98 98),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3222,(R (R Z7054 u24 24) u88 88),Z3222,Z3222⟩⟩,⟨⟨Z715,(R Z4302 u86 86),Z715,Z715⟩,⟨Z1517,Z5184,Z1517,Z1517⟩,⟨(R u49 Z2607 49),(R (R Z6360 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3380,Z7218,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R (R Z7499 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u20 Z972 20),(R Z4644 u124 124),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u102 Z1952 102),(R Z5578 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2871,Z6703,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),Z3848,Z7631,(R u79 Z344 79)⟩,⟨Z1277,Z4851,Z1277,Z1277⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5964,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3080,(R (R Z6903 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z567,(R Z4092 u76 76),Z567,Z567⟩,⟨(R u20 Z1408 20),(R Z5048 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2509 49),(R (R Z6180 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4362 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5335 u86 86) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u20 Z2662 20),(R (R Z6390 u24 24) u88 88),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3436,Z7246,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R (R Z7311 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R (R Z4413 u90 90) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5392 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),Z6452,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3706,(R (R Z7521 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1063,(R Z4724 u124 124),Z1063,Z1063⟩,⟨Z1989,(R Z5728 u112 112),Z1989,Z1989⟩,⟨(R u49 Z2920 49),(R Z6754 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3883,Z7722,(R Z405 u88 88)⟩,⟨Z1302,(R Z4910 u76 76),Z1302,Z1302⟩,⟨Z2303,Z6035,Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4160,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1479,(R Z5103 u90 90),Z1479,Z1479⟩,⟨(R u113 Z2535 113),Z6248,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z7173,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R (R Z7398 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4498 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),(R (R Z5429 u90 90) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2779 u38 38),(R Z6540 u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z261,Z3761,(R (R Z7544 u24 24) u88 88),Z261⟩,⟨Z1096,Z4760,Z1096,Z1096⟩,⟨Z2050,(R (R Z5853 u107 107) u112 112),Z2050,Z2050⟩,⟨Z2965,(R (R Z6795 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z3994 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z4951 u76 76) u86 86),Z1369,Z1369⟩,⟨Z2352,Z6104,Z2352,Z2352⟩,⟨Z3201,(R (R Z7039 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z697,(R Z4266 u86 86),Z697,Z697⟩,⟨Z1505,Z5145,Z1505,Z1505⟩,⟨(R u113 Z2568 113),Z6335,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3321,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7443,(R u1 Z92 1)⟩,⟨(R u20 Z922 20),(R Z4546 u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1892 u38 38),(R Z5539 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2840 127),Z6608,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3817,Z7567,(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R Z4813 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2095,Z5890,Z2095,Z2095⟩,⟨Z3018,Z6836,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z492 106),(R Z4042 u124 124),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u20 Z1396 20),(R (R Z4998 u76 76) u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2401,Z6144,Z2401,Z2401⟩,⟨Z3226,(R (R Z7068 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z719,(R Z4310 u86 86),Z719,Z719⟩,⟨Z1529,(R Z5189 u112 112),Z1529,Z1529⟩,⟨(R u113 Z2621 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,Z7226,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z146,Z3661,(R (R Z7503 u24 24) u88 88),Z146⟩,⟨(R u20 Z979 20),(R (R Z4680 u107 107) u112 112),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u102 Z1959 102),(R (R Z5583 u90 90) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2883 u24 24),Z6715,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z354,Z3860,Z7640,Z354⟩,⟨(R Z1285 u90 90),(R Z4877 u107 107),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2172 106),(R (R Z5975 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3094 u44 44),Z6910,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4106 u76 76) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u20 Z1412 20),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2515 49),(R Z6196 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z7097 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4374 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5339 u86 86) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u100 Z2685 100),(R (R Z6395 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3451,(R Z7256 u98 98),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7287,(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z4390 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,(R Z5355 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2706 49),Z6404,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u20 Z158 20),Z3680,(R (R Z7509 u24 24) u88 88),(R u20 Z158 20)⟩,⟨(R u20 Z990 20),(R Z4696 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u102 Z1970 102),Z5600,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2897,Z6728,Z2897,Z2897⟩⟩,⟨⟨(R Z379 u24 24),Z3868,Z7683,(R Z379 u24 24)⟩,⟨Z1291,(R Z4893 u107 107),Z1291,Z1291⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5992 u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u63 Z3125 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4126 u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5074 u86 86) u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2524 49),Z6211,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3255 127),Z7121,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R (R Z7317 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),(R Z4420 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5405 u86 86) u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2755,Z6472,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R (R (R Z7527 u24 24) u88 88) u98 98),(R u65 Z226 65)⟩,⟨(R Z1074 u86 86),(R (R Z4735 u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2007,(R Z5750 u124 124),Z2007,Z2007⟩,⟨(R u49 Z2932 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3918 u90 90),(R Z7766 u98 98),(R u1 Z415 1)⟩,⟨Z1307,(R (R Z4919 u76 76) u124 124),Z1307,Z1307⟩,⟨Z2319,(R (R Z6048 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3182,Z6960,Z3182,Z3182⟩⟩,⟨⟨Z671,(R Z4176 u112 112),Z671,Z671⟩,⟨Z1490,(R (R Z5111 u90 90) u112 112),Z1490,Z1490⟩,⟨Z2541,Z6280,Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z7181,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R (R Z7404 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4512,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5510 u90 90),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u102 Z2791 102),(R Z6563 u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3771,(R (R Z7550 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1129,Z4767,Z1129,Z1129⟩,⟨(R u102 (R u100 Z2057 100) 102),(R (R Z5864 u112 112) u124 124),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨Z2978,(R (R Z6800 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z462,Z4017,Z462,Z462⟩,⟨Z1377,(R (R Z4967 u76 76) u90 90),Z1377,Z1377⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6115 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3212,Z7044,Z3212,Z3212⟩⟩,⟨⟨Z707,(R Z4284 u86 86),Z707,Z707⟩,⟨Z1510,(R Z5168 u112 112),Z1510,Z1510⟩,⟨(R u113 Z2576 113),Z6348,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3327,(R (R Z7211 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R (R (R Z7491 u24 24) u88 88) u98 98),(R u65 Z115 65)⟩,⟨Z960,Z4630,Z960,Z960⟩,⟨(R u102 Z1899 102),(R Z5563 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2850 127),Z6652,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3828,Z7585,(R u79 Z328 79)⟩,⟨Z1236,(R (R Z4822 u90 90) u112 112),Z1236,Z1236⟩,⟨(R Z2107 u42 42),Z5918,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3030 63),Z6884,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4058 u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,(R (R Z5010 u76 76) u124 124),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6164,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4326,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5319 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2633 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z7235,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3464,Z7291,(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R (R Z4400 u90 90) u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1645,(R Z5365 u86 86),Z1645,Z1645⟩,⟨(R u49 Z2719 49),Z6420,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3690,(R (R Z7513 u24 24) u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨(R u102 Z1974 102),Z5655,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R Z2908 u88 88),Z6737,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z392,Z3876,(R Z7696 u98 98),Z392⟩,⟨Z1295,(R (R Z4899 u112 112) u124 124),Z1295,Z1295⟩,⟨(R Z2211 u44 44),Z6007,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3140 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4134 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,(R (R Z5082 u86 86) u107 107),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6227,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z7136 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7332,(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4466,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5412 u86 86) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2768,Z6504,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R (R Z7532 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1083,(R Z4743 u76 76),Z1083,Z1083⟩,⟨Z2027,(R Z5827 u107 107),Z2027,Z2027⟩,⟨(R u113 Z2947 113),Z6770,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3974 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1312,(R (R Z4939 u76 76) u86 86),Z1312,Z1312⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨Z3191,Z6985,Z3191,Z3191⟩⟩,⟨⟨Z688,Z4186,Z688,Z688⟩,⟨Z1497,Z5127,Z1497,Z1497⟩,⟨(R u49 Z2545 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),Z7190,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R (R Z7409 u24 24) u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z877 20),(R Z4532 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5521 u90 90),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2806,Z6576,Z2806,Z2806⟩⟩,⟨⟨(R u102 Z282 102),Z3791,(R (R Z7556 u24 24) u88 88),(R u102 Z282 102)⟩,⟨(R Z1151 u24 24),(R Z4788 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u100 Z2063 100),(R (R Z5869 u112 112) u124 124),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2988 u42 42),(R (R Z6805 u24 24) u88 88),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z473,(R Z4028 u107 107),Z473,Z473⟩,⟨Z1388,(R (R Z4976 u76 76) u90 90),Z1388,Z1388⟩,⟨(R u102 Z2382 102),Z6123,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3219,Z7049,Z3219,Z3219⟩⟩,⟨⟨Z712,(R Z4296 u86 86),Z712,Z712⟩,⟨Z1514,(R (R Z5179 u107 107) u112 112),Z1514,Z1514⟩,⟨(R u49 Z2596 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3365,Z7215,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R (R Z7495 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R Z966 u84 84),Z4637,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1906 102),(R (R Z5574 u90 90) u107 107),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2860,Z6668,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z3832,Z7617,(R u79 Z340 79)⟩,⟨Z1261,(R Z4836 u124 124),Z1261,Z1261⟩,⟨(R u106 Z2119 106),Z5959,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6894,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4068 u76 76) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1405 20),(R (R Z5034 u76 76) u124 124),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2477 u44 44),(R (R Z6177 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3239 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4350,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5329 u86 86) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2647,(R (R Z6387 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3432,Z7241,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R Z7308 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R (R Z4408 u90 90) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1656 u88 88),(R (R Z5371 u86 86) u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2733 113),Z6443,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3701,(R (R Z7518 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1045,(R (R Z4716 u112 112) u124 124),Z1045,Z1045⟩,⟨Z1978,(R Z5704 u112 112),Z1978,Z1978⟩,⟨Z2912,(R (R Z6750 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z402 u88 88),Z3880,Z7714,(R Z402 u88 88)⟩,⟨Z1299,(R Z4903 u124 124),Z1299,Z1299⟩,⟨Z2300,Z6024,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4146,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,(R (R Z5086 u86 86) u124 124),Z1470,Z1470⟩,⟨(R u113 Z2532 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),Z7157,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,Z7349,(R u1 Z38 1)⟩,⟨Z811,(R Z4490 u107 107),Z811,Z811⟩,⟨Z1783,(R Z5416 u86 86),Z1783,Z1783⟩,⟨(R Z2776 u38 38),Z6528,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z249,Z3758,(R (R Z7538 u24 24) u88 88),Z249⟩,⟨Z1093,(R Z4750 u76 76),Z1093,Z1093⟩,⟨Z2038,(R Z5834 u112 112),Z2038,Z2038⟩,⟨(R u113 Z2956 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3986 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R (R (R Z4948 u76 76) u86 86) u112 112),Z1356,Z1356⟩,⟨Z2347,Z6095,Z2347,Z2347⟩,⟨Z3197,Z7018,Z3197,Z3197⟩⟩,⟨⟨Z692,(R (R Z4258 u86 86) u90 90),Z692,Z692⟩,⟨Z1502,Z5137,Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z6316,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R (R Z7202 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3594,Z7432,(R u1 Z89 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4540 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1871,(R Z5534 u90 90),Z1871,Z1871⟩,⟨Z2829,Z6588,Z2829,Z2829⟩⟩,⟨⟨(R u102 Z291 102),Z3810,(R (R Z7564 u24 24) u88 88),(R u102 Z291 102)⟩,⟨Z1168,(R Z4796 u86 86),Z1168,Z1168⟩,⟨(R u102 Z2072 102),Z5874,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u106 Z2997 106),Z6826,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4036 u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1393,(R (R Z4987 u76 76) u112 112),Z1393,Z1393⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6135,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3223,Z7055,Z3223,Z3223⟩⟩,⟨⟨Z716,(R Z4304 u86 86),Z716,Z716⟩,⟨Z1518,(R Z5185 u124 124),Z1518,Z1518⟩,⟨(R u49 Z2608 49),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3392,Z7220,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R (R Z7500 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u20 Z973 20),Z4646,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u102 Z1953 102),(R (R Z5579 u90 90) u124 124),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2873,Z6712,Z2873,Z2873⟩⟩,⟨⟨(R u79 Z346 79),Z3849,(R Z7633 u98 98),(R u79 Z346 79)⟩,⟨Z1280,(R Z4855 u112 112),Z1280,Z1280⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5968,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3082,Z6905,Z3082,Z3082⟩⟩,⟨⟨Z576,(R (R Z4098 u76 76) u107 107),Z576,Z576⟩,⟨(R u20 Z1409 20),(R (R Z5049 u76 76) u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2510 49),Z6184,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4364 u124 124),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5336 u86 86) u90 90) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u20 Z2665 20),(R (R Z6391 u24 24) u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3437,Z7247,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R (R Z7312 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R (R Z4414 u90 90) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5393 u86 86) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6456 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3716,(R (R (R Z7522 u24 24) u88 88) u98 98),(R u1 Z213 1)⟩,⟨Z1064,Z4726,Z1064,Z1064⟩,⟨Z1990,Z5729,Z1990,Z1990⟩,⟨(R u49 Z2921 49),Z6756,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,Z3885,Z7727,Z406⟩,⟨Z1303,(R Z4913 u76 76),Z1303,Z1303⟩,⟨Z2312,Z6036,Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4168 u107 107),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1480,(R Z5104 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2536 113),(R Z6256 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R (R Z7399 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4502,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5430 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2781,(R Z6544 u98 98),Z2781,Z2781⟩⟩,⟨⟨Z268,Z3762,(R (R Z7545 u24 24) u88 88),Z268⟩,⟨(R Z1097 u24 24),(R Z4762 u107 107),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5858 u107 107) u112 112) u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2966,(R (R (R Z6796 u24 24) u88 88) u98 98),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),(R Z3996 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z4952 u76 76) u90 90),Z1370,Z1370⟩,⟨Z2358,Z6107,Z2358,Z2358⟩,⟨Z3202,Z7040,Z3202,Z3202⟩⟩,⟨⟨Z702,(R Z4268 u86 86),Z702,Z702⟩,⟨Z1506,(R Z5146 u124 124),Z1506,Z1506⟩,⟨(R u113 Z2569 113),Z6336,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3323,(R (R Z7206 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7472,(R u1 Z100 1)⟩,⟨(R u20 Z923 20),(R Z4548 u124 124),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R Z1893 u38 38),(R (R Z5540 u90 90) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2841 127),Z6619,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3820,(R Z7568 u98 98),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R Z4814 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2096,(R (R Z5898 u24 24) u88 88),Z2096,Z2096⟩,⟨(R u63 Z3019 63),Z6838,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4044 u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1397,(R Z5001 u76 76),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6148,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3227,Z7078,Z3227,Z3227⟩⟩,⟨⟨Z720,(R Z4312 u86 86),Z720,Z720⟩,⟨Z1530,(R Z5190 u124 124),Z1530,Z1530⟩,⟨(R u113 Z2622 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,Z7227,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3663,(R (R Z7504 u24 24) u88 88),(R u20 Z147 20)⟩,⟨(R u20 Z980 20),(R Z4684 u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1960 102),(R (R Z5584 u90 90) u124 124),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2884 u24 24),(R (R Z6717 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z366,Z3861,Z7641,Z366⟩,⟨(R Z1286 u90 90),(R Z4879 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5976 u24 24) u88 88),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3095 u44 44),Z6914,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4108 u76 76) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1413,(R (R Z5053 u76 76) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2516 49),Z6200,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3251 127),Z7098,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4376 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5341 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6396 u24 24) u88 88),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3452,Z7264,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7288,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z4392 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),(R (R Z5359 u86 86) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2707 49),Z6408,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3683,(R (R Z7510 u24 24) u88 88),(R Z163 u36 36)⟩,⟨(R (R u20 Z991 20) u24 24),Z4700,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R u102 (R Z1971 u98 98) 102),(R Z5606 u124 124),(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨Z2902,Z6731,Z2902,Z2902⟩⟩,⟨⟨Z380,Z3873,Z7684,Z380⟩,⟨Z1292,(R Z4894 u112 112),Z1292,Z1292⟩,⟨Z2203,Z5996,Z2203,Z2203⟩,⟨(R u63 Z3126 63),Z6934,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4128 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5076 u86 86),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u113 Z2525 113),Z6212,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z7126,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R (R Z7318 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4422,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5408 u86 86) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2757,Z6488,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R (R (R Z7528 u24 24) u88 88) u98 98),(R u65 Z227 65)⟩,⟨Z1075,(R (R Z4737 u76 76) u90 90),Z1075,Z1075⟩,⟨Z2016,(R Z5752 u124 124),Z2016,Z2016⟩,⟨(R u113 Z2940 113),Z6767,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3919 u90 90),(R Z7767 u98 98),(R u1 Z423 1)⟩,⟨Z1308,(R Z4920 u76 76),Z1308,Z1308⟩,⟨Z2326,Z6052,Z2326,Z2326⟩,⟨Z3185,Z6965,Z3185,Z3185⟩⟩,⟨⟨Z676,Z4178,Z676,Z676⟩,⟨Z1494,(R Z5112 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2542 49),Z6288,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z7185,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R (R Z7405 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z864,Z4522,Z864,Z864⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5517 u90 90) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u102 Z2793 102),(R Z6564 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3773,(R (R Z7551 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1141,(R Z4784 u86 86),Z1141,Z1141⟩,⟨(R u102 Z2059 102),(R Z5865 u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2980,(R (R Z6802 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨Z465,Z4018,Z465,Z465⟩,⟨Z1381,(R (R Z4968 u76 76) u90 90),Z1381,Z1381⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6116 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3214,Z7045,Z3214,Z3214⟩⟩,⟨⟨Z708,(R (R Z4290 u86 86) u107 107),Z708,Z708⟩,⟨Z1511,Z5169,Z1511,Z1511⟩,⟨(R Z2593 u98 98),(R (R Z6349 u24 24) u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3352,(R (R Z7212 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R (R Z7492 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z961,Z4632,Z961,Z961⟩,⟨(R u102 Z1900 102),(R (R Z5564 u90 90) u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2852 127),Z6660,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,Z7587,(R u79 Z331 79)⟩,⟨Z1257,(R Z4823 u90 90),Z1257,Z1257⟩,⟨(R Z2108 u42 42),Z5926,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3037 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4060 u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u20 Z1402 20),(R Z5011 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6168,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4328,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1549 u90 90),(R (R Z5323 u86 86) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2634 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z7236,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z7292,(R u1 Z18 1)⟩,⟨(R u79 Z753 79),(R Z4402 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1653 u88 88),(R (R Z5367 u86 86) u107 107),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2727 113),Z6424,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3691,(R (R Z7514 u24 24) u88 88),Z194⟩,⟨Z1025,(R Z4710 u112 112),Z1025,Z1025⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5659 u112 112),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R Z2909 u88 88),(R Z6738 u98 98),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z394,Z3877,Z7704,Z394⟩,⟨Z1296,(R Z4900 u112 112),Z1296,Z1296⟩,⟨(R Z2212 u44 44),Z6008,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z643,(R Z4136 u90 90),Z643,Z643⟩,⟨Z1452,(R Z5083 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6228,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),Z7144,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3538,Z7340,Z35⟩,⟨(R u79 Z787 79),Z4470,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5413 u86 86) u112 112) u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2771,Z6512,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z238 65),Z3745,(R (R Z7535 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1084,(R (R Z4747 u76 76) u112 112),Z1084,Z1084⟩,⟨Z2028,(R Z5828 u112 112),Z2028,Z2028⟩,⟨(R u113 Z2952 113),Z6771,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3976 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1314,(R (R Z4941 u76 76) u86 86),Z1314,Z1314⟩,⟨Z2343,Z6079,Z2343,Z2343⟩,⟨Z3194,Z6988,Z3194,Z3194⟩⟩,⟨⟨Z689,Z4188,Z689,Z689⟩,⟨Z1499,Z5130,Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),Z7191,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R (R Z7410 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z889,Z4534,Z889,Z889⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5529 u90 90),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u63 Z2814 63),Z6579,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z284,Z3792,(R (R Z7561 u24 24) u88 88),Z284⟩,⟨(R Z1153 u24 24),(R Z4791 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2066,(R Z5870 u112 112),Z2066,Z2066⟩,⟨(R Z2989 u42 42),Z6817,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z476,Z4030,Z476,Z476⟩,⟨Z1389,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1389,Z1389⟩,⟨(R u102 Z2383 102),Z6124,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3220,Z7050,Z3220,Z3220⟩⟩,⟨⟨Z713,(R (R Z4298 u86 86) u112 112),Z713,Z713⟩,⟨Z1515,(R Z5180 u107 107),Z1515,Z1515⟩,⟨(R u49 Z2597 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,Z7216,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R (R Z7497 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R Z967 u84 84),Z4638,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R (R (R Z5575 u90 90) u107 107) u124 124),Z1911,Z1911⟩,⟨Z2862,Z6672,Z2862,Z2862⟩⟩,⟨⟨(R u79 Z341 79),Z3842,Z7621,(R u79 Z341 79)⟩,⟨Z1273,Z4846,Z1273,Z1273⟩,⟨(R Z2135 u107 107),Z5960,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3073,Z6901,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),(R Z4080 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1406,(R Z5035 u76 76),Z1406,Z1406⟩,⟨Z2478,(R (R Z6178 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u63 Z3241 63),(R (R Z7091 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4354 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5332 u86 86) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,(R (R Z6388 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3433,Z7244,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R (R Z7309 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z758,(R Z4410 u90 90),Z758,Z758⟩,⟨(R Z1657 u88 88),(R Z5372 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2738 113),Z6444,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3703,(R (R Z7519 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1046,(R Z4718 u112 112),Z1046,Z1046⟩,⟨Z1983,Z5706,Z1983,Z1983⟩,⟨(R u49 Z2914 49),Z6752,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3881,Z7717,(R Z403 u88 88)⟩,⟨Z1300,(R (R Z4905 u76 76) u86 86),Z1300,Z1300⟩,⟨Z2301,Z6025,Z2301,Z2301⟩,⟨(R u127 Z3162 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4148,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,(R Z5087 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z7171,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3543,Z7351,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4494,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),(R (R Z5417 u86 86) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2777 u38 38),Z6532,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z250,Z3759,(R (R Z7539 u24 24) u88 88),Z250⟩,⟨Z1094,(R Z4752 u86 86),Z1094,Z1094⟩,⟨Z2039,(R Z5835 u124 124),Z2039,Z2039⟩,⟨(R u113 Z2958 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3988 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R (R Z4949 u76 76) u86 86),Z1364,Z1364⟩,⟨Z2348,Z6096,Z2348,Z2348⟩,⟨Z3199,Z7020,Z3199,Z3199⟩⟩,⟨⟨Z694,(R (R Z4260 u86 86) u90 90),Z694,Z694⟩,⟨Z1503,Z5140,Z1503,Z1503⟩,⟨(R u49 Z2550 49),Z6319,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,(R (R Z7203 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,Z7440,(R u1 Z90 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4542,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1885,(R Z5537 u90 90),Z1885,Z1885⟩,⟨(R u127 Z2834 127),Z6595,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3813,(R (R Z7565 u24 24) u88 88),(R Z294 u86 86)⟩,⟨Z1171,(R (R Z4797 u86 86) u124 124),Z1171,Z1171⟩,⟨(R u100 Z2075 100),Z5882,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u106 Z3008 106),Z6832,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z484 u42 42),Z4038,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1394,(R Z4988 u76 76),Z1394,Z1394⟩,⟨(R u106 Z2393 106),Z6136,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3224,Z7057,Z3224,Z3224⟩⟩,⟨⟨Z717,(R (R Z4306 u86 86) u124 124),Z717,Z717⟩,⟨Z1519,(R Z5187 u112 112),Z1519,Z1519⟩,⟨(R u49 Z2610 49),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,Z7223,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,Z3642,(R (R Z7501 u24 24) u88 88),Z139⟩,⟨(R u20 Z974 20),Z4648,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 Z1954 102),(R (R Z5581 u90 90) u112 112),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2880,Z6713,Z2880,Z2880⟩⟩,⟨⟨Z349,Z3854,Z7635,Z349⟩,⟨(R Z1282 u90 90),Z4856,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2168 106),Z5972,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3084,Z6906,Z3084,Z3084⟩⟩,⟨⟨Z577,(R (R Z4100 u76 76) u107 107),Z577,Z577⟩,⟨Z1410,(R Z5050 u76 76),Z1410,Z1410⟩,⟨(R u49 Z2511 49),Z6188,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),Z7095,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4366,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5337 u86 86) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2668 u36 36),(R (R Z6392 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3439,(R Z7254 u98 98),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R (R Z7313 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z762 15),(R (R Z4415 u90 90) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5394 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z6460,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z218,Z3719,(R (R (R Z7523 u24 24) u88 88) u98 98),Z218⟩,⟨(R Z1070 u86 86),Z4728,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2001,(R Z5730 u124 124),Z2001,Z2001⟩,⟨(R u49 Z2926 49),Z6757,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3886,Z7728,(R u1 Z408 1)⟩,⟨Z1304,(R Z4916 u76 76),Z1304,Z1304⟩,⟨Z2313,Z6044,Z2313,Z2313⟩,⟨(R u127 Z3166 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4170,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1481,(R Z5107 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2537 113),Z6260,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),Z7175,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R (R Z7400 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4506 u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1797 100),(R Z5441 u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 Z2782 102),(R Z6548 u98 98),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3763,(R (R Z7546 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R Z1098 u24 24),(R Z4764 u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5859 u107 107) u112 112),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2969,(R (R Z6797 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨Z455,Z4002,Z455,Z455⟩,⟨Z1371,(R Z4953 u76 76),Z1371,Z1371⟩,⟨Z2364,Z6108,Z2364,Z2364⟩,⟨Z3203,Z7041,Z3203,Z3203⟩⟩,⟨⟨Z703,(R Z4270 u86 86),Z703,Z703⟩,⟨Z1507,Z5147,Z1507,Z1507⟩,⟨(R u113 Z2571 113),Z6339,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3324,(R (R Z7207 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,Z7484,(R u1 Z101 1)⟩,⟨(R u20 Z924 20),Z4550,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1894 u38 38),(R Z5541 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2846 127),Z6623,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3823,Z7577,(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),(R Z4815 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2099,Z5906,Z2099,Z2099⟩,⟨(R u63 Z3023 63),Z6855,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4046,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1398,(R Z5004 u76 76),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6156,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3228,(R (R Z7082 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z721,(R Z4314 u90 90),Z721,Z721⟩,⟨Z1536,Z5191,Z1536,Z1536⟩,⟨(R u113 Z2623 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,(R Z7228 u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3666,(R (R Z7505 u24 24) u88 88),(R u20 Z149 20)⟩,⟨(R u20 Z984 20),(R (R Z4688 u107 107) u124 124),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u102 Z1964 102),(R Z5585 u90 90),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2886,Z6720,Z2886,Z2886⟩⟩,⟨⟨(R Z374 u24 24),Z3863,Z7642,(R Z374 u24 24)⟩,⟨Z1287,(R Z4881 u124 124),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5980,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3096 u44 44),Z6917,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4112 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u20 Z1414 20),(R (R Z5054 u76 76) u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2517 49),Z6203,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3252 127),Z7100,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4378 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1606,(R (R Z5350 u86 86) u124 124),Z1606,Z1606⟩,⟨Z2700,(R (R Z6397 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3454,Z7275,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34749 ok34749)
